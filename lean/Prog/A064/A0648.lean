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
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C014
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C007
import Seq.B002.C008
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
import Seq.B005.C003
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
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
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
# A064800: n plus the number of its prime factors: a(n) = n + A001222(n).

The programs for A064800, the canonical program `A064800.P9178262813478475092` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064800 has offset 1).

The definition of A064800 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n+1+A001222(n+1)` (program `A064800.P9178262813478475092`, by `A064800.P9178262813478475092.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A064800.P9178262813478475092

`n+1+A001222(n+1)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A064800

/-- `n+1+A001222(n+1)` -/
def P9178262813478475092.Spec : Prop :=
  ∀ n, P9178262813478475092.a n = A064800 (n + 1)

theorem P9178262813478475092.correct : P9178262813478475092.Spec := by
  intro n
  simp only [A064800, Nat.add_sub_cancel]

end A064800

/-! ## A064800.P3381907025921777284

`∑[1+Δ[∑{e}[n, #]]]`
-/

namespace A064800.P3381907025921777284
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064800.P3381907025921777284

namespace A064800

/-- `∑[1+Δ[∑{e}[n, #]]]` -/
def P3381907025921777284.Spec : Prop :=
  ∀ n, P3381907025921777284.a n = A064800 (n + 1)

end A064800

/-! ## A064800.P7849844086390411667

`1+∑{e}[1+n, #]+n`
-/

namespace A064800.P7849844086390411667
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p + n)

end

end A064800.P7849844086390411667

namespace A064800

/-- `1+∑{e}[1+n, #]+n` -/
def P7849844086390411667.Spec : Prop :=
  ∀ n, (P7849844086390411667.a n : ℤ) = A064800 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7849844086390411667.correct : P7849844086390411667.Spec := by
  intro n
  simp only [A064800, Nat.add_sub_cancel, A064800.P7849844086390411667.f1, A064800.P7849844086390411667.a, A064800.P9178262813478475092.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A064800

/-! ## A064800.P18378375324249240280

`log(∏{e}[1+n, exp(#)])+1+n`
-/

namespace A064800.P18378375324249240280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (∏ p ∈ Nat.primeFactors (f1 n), Real.exp (Nat.factorization (f1 n) p : ℝ)) + (1 + n : ℝ)

end

end A064800.P18378375324249240280

namespace A064800

/-- `log(∏{e}[1+n, exp(#)])+1+n` -/
def P18378375324249240280.Spec : Prop :=
  ∀ n, P18378375324249240280.a n = (A064800 (n + 1) : ℝ)

end A064800

/-! ## A064800.P11306926710321542598

`1+log2(∏{e}[1+n, 2^#])+n`
-/

namespace A064800.P11306926710321542598
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  1 + Real.logb 2 ((∏ p ∈ Nat.primeFactors (f1 n), 2 ^ Nat.factorization (f1 n) p : ℕ) : ℝ) + (n : ℝ)

end

end A064800.P11306926710321542598

namespace A064800

/-- `1+log2(∏{e}[1+n, 2^#])+n` -/
def P11306926710321542598.Spec : Prop :=
  ∀ n, P11306926710321542598.a n = (A064800 (n + 1) : ℝ)

end A064800

/-! ## A064800.P15578688024155337560

`val(∏{e}[n+1, 2^#], 2)+1+n`
-/

namespace A064800.P15578688024155337560
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (∏ p ∈ Nat.primeFactors (f1 n), 2 ^ Nat.factorization (f1 n) p) 2 + 1 + n

end

end A064800.P15578688024155337560

namespace A064800

/-- `val(∏{e}[n+1, 2^#], 2)+1+n` -/
def P15578688024155337560.Spec : Prop :=
  ∀ n, (P15578688024155337560.a n : ℤ) = A064800 (n + 1)

end A064800

/-! ## A064800.P694042573473397446

`∑{p}[n+1, val(n+1, #)]+n+1`
-/

namespace A064800.P694042573473397446
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation (n + 1) p + (n + 1)

end

end A064800.P694042573473397446

namespace A064800

/-- `∑{p}[n+1, val(n+1, #)]+n+1` -/
def P694042573473397446.Spec : Prop :=
  ∀ n, (P694042573473397446.a n : ℤ) = A064800 (n + 1)

end A064800

/-! ## A064800.P7800564261883529307

`A222312(n+1)+1`
-/

namespace A064800.P7800564261883529307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222312 (n + 1) + 1

end

end A064800.P7800564261883529307

namespace A064800

/-- `A222312(n+1)+1` -/
def P7800564261883529307.Spec : Prop :=
  ∀ n, P7800564261883529307.a n = A064800 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7800564261883529307.correct : P7800564261883529307.Spec := by
  intro n
  simp only [A064800, Nat.add_sub_cancel, A064800.P7800564261883529307.a, A064800.P9178262813478475092.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A222312, A222312.P5225546657519994950.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A064800

/-! ## A064800.P15738395513724532907

`A073093(n+1)+n`
-/

namespace A064800.P15738395513724532907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073093 (n + 1) + (n : ℤ)

end

end A064800.P15738395513724532907

namespace A064800

/-- `A073093(n+1)+n` -/
def P15738395513724532907.Spec : Prop :=
  ∀ n, P15738395513724532907.a n = A064800 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15738395513724532907.correct : P15738395513724532907.Spec := by
  intro n
  simp only [A064800, Nat.add_sub_cancel, A064800.P15738395513724532907.a, A064800.P9178262813478475092.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A073093, A073093.P258081957281391684.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A064800

/-! ## A064800.P8152278837382088719

`Δ[A022559(n)]+n+1`
-/

namespace A064800.P8152278837382088719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n + 1 : ℤ)

end

end A064800.P8152278837382088719

namespace A064800

/-- `Δ[A022559(n)]+n+1` -/
def P8152278837382088719.Spec : Prop :=
  ∀ n, P8152278837382088719.a n = A064800 (n + 1)

end A064800

/-! ## A064800.P2037674215536120427

`Δ[n²]-A075795(n+1)`
-/

namespace A064800.P2037674215536120427
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A075795 (n + 1)

end

end A064800.P2037674215536120427

namespace A064800

/-- `Δ[n²]-A075795(n+1)` -/
def P2037674215536120427.Spec : Prop :=
  ∀ n, P2037674215536120427.a n = A064800 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2037674215536120427.correct : P2037674215536120427.Spec := by
  intro n
  simp only [A064800, Nat.add_sub_cancel, A064800.P2037674215536120427.f1, A064800.P2037674215536120427.a, A064800.P9178262813478475092.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A075795, A075795.P380277726918487259.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A064800

/-! ## A064800.P4602228027832893175

`2*(n+1)-A069345(n+1)`
-/

namespace A064800.P4602228027832893175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - A069345 (n + 1)

end

end A064800.P4602228027832893175

namespace A064800

/-- `2*(n+1)-A069345(n+1)` -/
def P4602228027832893175.Spec : Prop :=
  ∀ n, P4602228027832893175.a n = A064800 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4602228027832893175.correct : P4602228027832893175.Spec := by
  intro n
  simp only [A064800, Nat.add_sub_cancel, A064800.P4602228027832893175.a, A064800.P9178262813478475092.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A069345, A069345.P4010349656515474516.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A064800

/-! ## A064800.P16258672718525551621

`A255201(n+1)/2+n+1`
-/

namespace A064800.P16258672718525551621
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255201 (n + 1) : ℚ) / 2 + (n + 1 : ℚ)

end

end A064800.P16258672718525551621

namespace A064800

/-- `A255201(n+1)/2+n+1` -/
def P16258672718525551621.Spec : Prop :=
  ∀ n, P16258672718525551621.a n = (A064800 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16258672718525551621.correct : P16258672718525551621.Spec := by
  intro n
  simp only [A064800, Nat.add_sub_cancel, A064800.P16258672718525551621.a, A064800.P9178262813478475092.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A255201, A255201.P10260826747868353202.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A064800

/-! ## A064800.P17738485183710380524

`A000005(∏{e}[n+1, 2^#])+n`
-/

namespace A064800.P17738485183710380524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (∏ p ∈ Nat.primeFactors (f1 n), 2 ^ Nat.factorization (f1 n) p) + (n : ℤ)

end

end A064800.P17738485183710380524

namespace A064800

/-- `A000005(∏{e}[n+1, 2^#])+n` -/
def P17738485183710380524.Spec : Prop :=
  ∀ n, P17738485183710380524.a n = A064800 (n + 1)

end A064800

/-! ## A064800.P2680495151221218116

`A066959(n+1)/(n+1)+n+1`
-/

namespace A064800.P2680495151221218116
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066959 (n + 1) : ℚ) / (n + 1 : ℚ) + (n + 1 : ℚ)

end

end A064800.P2680495151221218116

namespace A064800

/-- `A066959(n+1)/(n+1)+n+1` -/
def P2680495151221218116.Spec : Prop :=
  ∀ n, P2680495151221218116.a n = (A064800 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2680495151221218116.correct : P2680495151221218116.Spec := by
  intro n
  simp only [A064800, Nat.add_sub_cancel, A064800.P2680495151221218116.a, A064800.P9178262813478475092.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A066959, A066959.P15004998191062164825.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A064800

/-! ## A064800.P5876916300088743536

`n-Δ[a(n-1)-A001222(2*n)]` with `a(0)=0`
-/

namespace A064800.P5876916300088743536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - A001222 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (f1 (n + 1) - f1 n)

end

end A064800.P5876916300088743536

namespace A064800

/-- `n-Δ[a(n-1)-A001222(2*n)]` -/
def P5876916300088743536.Spec : Prop :=
  ∀ n, P5876916300088743536.a n = A064800 (n + 1)

end A064800

/-! ## A064800.P1546945429362598214

`A001222(A004277(n+1))+n`
-/

namespace A064800.P1546945429362598214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A004277 (n + 1)).toNat + (n : ℤ)

end

end A064800.P1546945429362598214

namespace A064800

/-- `A001222(A004277(n+1))+n` -/
def P1546945429362598214.Spec : Prop :=
  ∀ n, P1546945429362598214.a n = A064800 (n + 1)

end A064800

/-! ## A064800.P10347550469397237163

`A005555(A001222(n+1))+n`
-/

namespace A064800.P10347550469397237163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005555 (A001222 (n + 1)).toNat + (n : ℤ)

end

end A064800.P10347550469397237163

namespace A064800

/-- `A005555(A001222(n+1))+n` -/
def P10347550469397237163.Spec : Prop :=
  ∀ n, P10347550469397237163.a n = A064800 (n + 1)

end A064800

/-! ## A064800.P15904466916052311411

`A001222(A005843(n+1))+n`
-/

namespace A064800.P15904466916052311411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A005843 (n + 1)).toNat + (n : ℤ)

end

end A064800.P15904466916052311411

namespace A064800

/-- `A001222(A005843(n+1))+n` -/
def P15904466916052311411.Spec : Prop :=
  ∀ n, P15904466916052311411.a n = A064800 (n + 1)

end A064800

/-! ## A064800.P5395201012098281562

`A001222(A008486(n+1))+n`
-/

namespace A064800.P5395201012098281562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A008486 (n + 1)).toNat + (n : ℤ)

end

end A064800.P5395201012098281562

namespace A064800

/-- `A001222(A008486(n+1))+n` -/
def P5395201012098281562.Spec : Prop :=
  ∀ n, P5395201012098281562.a n = A064800 (n + 1)

end A064800

/-!
# A064801: Take 1, skip 2, take 2, skip 3, take 3, etc.

The programs for A064801, the canonical program `A064801.P16911737620259658980` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064801 has offset 1).

The definition of A064801 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A064801.P3174314650577017673

`(row(n)+1)²+col(n)`
-/

namespace A064801.P3174314650577017673
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n + 1) ^ 2 + SequenceMachineLib.triCol n

end

end A064801.P3174314650577017673

namespace A064801

/-- `(row(n)+1)²+col(n)` -/
def P3174314650577017673.Spec : Prop :=
  ∀ n, (P3174314650577017673.a n : ℤ) = A064801 (n + 1)

end A064801

/-! ## A064801.P16911737620259658980

`A004202(n+1)-1`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A064801

/-- `A004202(n+1)-1` -/
def P16911737620259658980.Spec : Prop :=
  ∀ n, P16911737620259658980.a n = A064801 (n + 1)

theorem P16911737620259658980.correct : P16911737620259658980.Spec := by
  intro n
  simp only [A064801, Nat.add_sub_cancel]

end A064801

/-! ## A064801.P11080936730644225766

`comp[2*n-col(n)]`
-/

namespace A064801.P11080936730644225766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - (SequenceMachineLib.triCol n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A064801.P11080936730644225766

namespace A064801

/-- `comp[2*n-col(n)]` -/
def P11080936730644225766.Spec : Prop :=
  ∀ n, (P11080936730644225766.a n : ℤ) = A064801 (n + 1)

end A064801

/-! ## A064801.P16770361362866858946

`comp[n+n-col(n)]`
-/

namespace A064801.P16770361362866858946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + ((n : ℤ) - (SequenceMachineLib.triCol n : ℤ))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A064801.P16770361362866858946

namespace A064801

/-- `comp[n+n-col(n)]` -/
def P16770361362866858946.Spec : Prop :=
  ∀ n, (P16770361362866858946.a n : ℤ) = A064801 (n + 1)

end A064801

/-! ## A064801.P12470764753560039617

`C(fp[C(n, 2)], 2)+n`
-/

namespace A064801.P12470764753560039617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun j => n < f1 j) 0) 2 + n

end

end A064801.P12470764753560039617

namespace A064801

/-- `C(fp[C(n, 2)], 2)+n` -/
def P12470764753560039617.Spec : Prop :=
  ∀ n, (P12470764753560039617.a n : ℤ) = A064801 (n + 1)

end A064801

/-! ## A064801.P11294081032411677654

`C(2+row(n), 2)+n`
-/

namespace A064801.P11294081032411677654
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 + SequenceMachineLib.triRow n) 2 + n

end

end A064801.P11294081032411677654

namespace A064801

/-- `C(2+row(n), 2)+n` -/
def P11294081032411677654.Spec : Prop :=
  ∀ n, (P11294081032411677654.a n : ℤ) = A064801 (n + 1)

end A064801

/-! ## A064801.P16012621621912177610

`∑[char[∑[n]]]²+col(n)`
-/

namespace A064801.P16012621621912177610
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 + SequenceMachineLib.triCol n

end

end A064801.P16012621621912177610

namespace A064801

/-- `∑[char[∑[n]]]²+col(n)` -/
def P16012621621912177610.Spec : Prop :=
  ∀ n, (P16012621621912177610.a n : ℤ) = A064801 (n + 1)

end A064801

/-! ## A064801.P3316970447602795480

`C(comp[∑[n]]-n, 2)+n`
-/

namespace A064801.P3316970447602795480
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 + n

end

end A064801.P3316970447602795480

namespace A064801

/-- `C(comp[∑[n]]-n, 2)+n` -/
def P3316970447602795480.Spec : Prop :=
  ∀ n, (P3316970447602795480.a n : ℤ) = A064801 (n + 1)

end A064801

/-! ## A064801.P12692373265931176368

`col(n)+(row(n)+1)^2`
-/

namespace A064801.P12692373265931176368
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n + (SequenceMachineLib.triRow n + 1) ^ 2

end

end A064801.P12692373265931176368

namespace A064801

/-- `col(n)+(row(n)+1)^2` -/
def P12692373265931176368.Spec : Prop :=
  ∀ n, (P12692373265931176368.a n : ℤ) = A064801 (n + 1)

end A064801

/-! ## A064801.P835445458858792318

`lt[0, n-round(sqrt(n))²]-1`
-/

namespace A064801.P835445458858792318
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - SequenceMachineLib.roundAway (Real.sqrt (n : ℝ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) - 1

end

end A064801.P835445458858792318

namespace A064801

/-- `lt[0, n-round(sqrt(n))²]-1` -/
def P835445458858792318.Spec : Prop :=
  ∀ n, P835445458858792318.a n = A064801 (n + 1)

end A064801

/-! ## A064801.P9257166835410809779

`eq[0, floor(sqrt(4*n+1))%2]`
-/

namespace A064801.P9257166835410809779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.sqrt (4 * n + 1) % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A064801.P9257166835410809779

namespace A064801

/-- `eq[0, floor(sqrt(4*n+1))%2]` -/
def P9257166835410809779.Spec : Prop :=
  ∀ n, (P9257166835410809779.a n : ℤ) = A064801 (n + 1)

end A064801

/-! ## A064801.P12179862291016432630

`eq[1, and(1, ceil(2*sqrt(n+1)))]`
-/

namespace A064801.P12179862291016432630
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 ⌈2 * Real.sqrt (n + 1 : ℝ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A064801.P12179862291016432630

namespace A064801

/-- `eq[1, and(1, ceil(2*sqrt(n+1)))]` -/
def P12179862291016432630.Spec : Prop :=
  ∀ n, (P12179862291016432630.a n : ℤ) = A064801 (n + 1)

end A064801

/-! ## A064801.P9110988477866051268

`2*n+row(n)-col(n)+1`
-/

namespace A064801.P9110988477866051268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1)

end

end A064801.P9110988477866051268

namespace A064801

/-- `2*n+row(n)-col(n)+1` -/
def P9110988477866051268.Spec : Prop :=
  ∀ n, P9110988477866051268.a n = A064801 (n + 1)

end A064801

/-! ## A064801.P18291775327047559377

`col(n)+(row(n)+1)*(row(n)+1)`
-/

namespace A064801.P18291775327047559377
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n + (SequenceMachineLib.triRow n + 1) * (SequenceMachineLib.triRow n + 1)

end

end A064801.P18291775327047559377

namespace A064801

/-- `col(n)+(row(n)+1)*(row(n)+1)` -/
def P18291775327047559377.Spec : Prop :=
  ∀ n, (P18291775327047559377.a n : ℤ) = A064801 (n + 1)

end A064801

/-! ## A064801.P5913664456693017337

`A127739(n+1)+n`
-/

namespace A064801.P5913664456693017337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127739 (n + 1) + (n : ℤ)

end

end A064801.P5913664456693017337

namespace A064801

/-- `A127739(n+1)+n` -/
def P5913664456693017337.Spec : Prop :=
  ∀ n, P5913664456693017337.a n = A064801 (n + 1)

end A064801

/-! ## A064801.P8689716852361121770

`A025581(n)+Δ[n²]`
-/

namespace A064801.P8689716852361121770
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A064801.P8689716852361121770

namespace A064801

/-- `A025581(n)+Δ[n²]` -/
def P8689716852361121770.Spec : Prop :=
  ∀ n, P8689716852361121770.a n = A064801 (n + 1)

end A064801

/-! ## A064801.P5461121837800553243

`∑[2-A167407(n)]-1`
-/

namespace A064801.P5461121837800553243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A167407 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A064801.P5461121837800553243

namespace A064801

/-- `∑[2-A167407(n)]-1` -/
def P5461121837800553243.Spec : Prop :=
  ∀ n, P5461121837800553243.a n = A064801 (n + 1)

end A064801

/-! ## A064801.P4312593582403941826

`A004736(n+1)+2*n`
-/

namespace A064801.P4312593582403941826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1) + (2 * n : ℤ)

end

end A064801.P4312593582403941826

namespace A064801

/-- `A004736(n+1)+2*n` -/
def P4312593582403941826.Spec : Prop :=
  ∀ n, P4312593582403941826.a n = A064801 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4312593582403941826.correct : P4312593582403941826.Spec := by
  intro n
  simp only [A064801, Nat.add_sub_cancel, A064801.P4312593582403941826.a, A064801.P16911737620259658980.a, A004202, A004202.P6327880886669607984.a, A004736, A004736.P10337537277358081527.a, A000217, A000217.P10269402890581615239.a, A002024, A002024.P11700297927830783882.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A064801

/-! ## A064801.P10946278628464405913

`sqrt(A055461(n+1))+2*n`
-/

namespace A064801.P10946278628464405913
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A055461 (n + 1) : ℝ) + (2 * n : ℝ)

end

end A064801.P10946278628464405913

namespace A064801

/-- `sqrt(A055461(n+1))+2*n` -/
def P10946278628464405913.Spec : Prop :=
  ∀ n, P10946278628464405913.a n = (A064801 (n + 1) : ℝ)

end A064801

/-! ## A064801.P2961411580651331254

`n+C(A002024(n+1)+1, 2)`
-/

namespace A064801.P2961411580651331254
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + Nat.choose (A002024 (n + 1) + 1).toNat 2

end

end A064801.P2961411580651331254

namespace A064801

/-- `n+C(A002024(n+1)+1, 2)` -/
def P2961411580651331254.Spec : Prop :=
  ∀ n, (P2961411580651331254.a n : ℤ) = A064801 (n + 1)

end A064801

/-!
# A064803: Number of subgroups of the group C_n X C_n X C_n (where C_n is the cyclic group of order n).

The programs for A064803, there is no canonical definition to state claims against.
-/

/-! ## A064803.P17294749637107297825

`∑{d}[n+1, A002618(#)*A344135((n+1)/#)]`
-/

namespace A064803.P17294749637107297825
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A002618 d * A344135 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A064803.P17294749637107297825

/-!
# A064804: Numbers 2*k such that phi(2*k + 2) < phi(2*k).

The programs for A064804, the canonical program `A064804.P11046241250947440996` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064804 has offset 1).

The definition of A064804 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4875 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A064804.P11758844620540061110

`∩[2*n, A064805(n+1)]`
-/

namespace A064804.P11758844620540061110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064805 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064804.P11758844620540061110

namespace A064804

/-- `∩[2*n, A064805(n+1)]` -/
def P11758844620540061110.Spec : Prop :=
  ∀ n, (P11758844620540061110.a n : ℤ) = A064804 (n + 1)

end A064804

/-! ## A064804.P5096335206484418446

`∩[A064805(n+1), A020739(n)]`
-/

namespace A064804.P5096335206484418446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064805 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020739 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064804.P5096335206484418446

namespace A064804

/-- `∩[A064805(n+1), A020739(n)]` -/
def P5096335206484418446.Spec : Prop :=
  ∀ n, (P5096335206484418446.a n : ℤ) = A064804 (n + 1)

end A064804

/-! ## A064804.P803687604675473784

`∩[A064805(n+1), A020744(n)]`
-/

namespace A064804.P803687604675473784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064805 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020744 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064804.P803687604675473784

namespace A064804

/-- `∩[A064805(n+1), A020744(n)]` -/
def P803687604675473784.Spec : Prop :=
  ∀ n, (P803687604675473784.a n : ℤ) = A064804 (n + 1)

end A064804

/-! ## A064804.P7962576095314492174

`∩[A064805(n+1), A004275(n)]`
-/

namespace A064804.P7962576095314492174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064805 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064804.P7962576095314492174

namespace A064804

/-- `∩[A064805(n+1), A004275(n)]` -/
def P7962576095314492174.Spec : Prop :=
  ∀ n, (P7962576095314492174.a n : ℤ) = A064804 (n + 1)

end A064804

/-! ## A064804.P16397732146876887037

`∩[A064805(n+1), A004277(n)]`
-/

namespace A064804.P16397732146876887037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064805 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064804.P16397732146876887037

namespace A064804

/-- `∩[A064805(n+1), A004277(n)]` -/
def P16397732146876887037.Spec : Prop :=
  ∀ n, (P16397732146876887037.a n : ℤ) = A064804 (n + 1)

end A064804

/-! ## A064804.P1201495114475882933

`∩[A064805(n+1), A005843(n)]`
-/

namespace A064804.P1201495114475882933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064805 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064804.P1201495114475882933

namespace A064804

/-- `∩[A064805(n+1), A005843(n)]` -/
def P1201495114475882933.Spec : Prop :=
  ∀ n, (P1201495114475882933.a n : ℤ) = A064804 (n + 1)

end A064804

/-! ## A064804.P9354184556355690950

`∩[A064805(n+1), A103517(n)]`
-/

namespace A064804.P9354184556355690950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064805 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064804.P9354184556355690950

namespace A064804

/-- `∩[A064805(n+1), A103517(n)]` -/
def P9354184556355690950.Spec : Prop :=
  ∀ n, (P9354184556355690950.a n : ℤ) = A064804 (n + 1)

end A064804

/-! ## A064804.P9802732645539079989

`∩[A064805(n+1), A257637(n+1)]`
-/

namespace A064804.P9802732645539079989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064805 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257637 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064804.P9802732645539079989

namespace A064804

/-- `∩[A064805(n+1), A257637(n+1)]` -/
def P9802732645539079989.Spec : Prop :=
  ∀ n, (P9802732645539079989.a n : ℤ) = A064804 (n + 1)

end A064804

/-! ## A064804.P16190098399716172221

`∩[A064805(n+1), A316571(n+1)]`
-/

namespace A064804.P16190098399716172221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064805 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316571 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064804.P16190098399716172221

namespace A064804

/-- `∩[A064805(n+1), A316571(n+1)]` -/
def P16190098399716172221.Spec : Prop :=
  ∀ n, (P16190098399716172221.a n : ℤ) = A064804 (n + 1)

end A064804

/-! ## A064804.P11046241250947440996

`2*lt[A055034(n+1), A055034(A028310(n))]`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A064804

/-- `2*lt[A055034(n+1), A055034(A028310(n))]` -/
def P11046241250947440996.Spec : Prop :=
  ∀ n, (P11046241250947440996.a n : ℤ) = A064804 (n + 1)

theorem P11046241250947440996.correct : P11046241250947440996.Spec := by
  intro n
  simp only [A064804, Nat.add_sub_cancel]

end A064804

/-! ## A064804.P1995590116253149079

`∩[A064805(n+1), A004271(n)]`
-/

namespace A064804.P1995590116253149079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064805 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004271 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064804.P1995590116253149079

namespace A064804

/-- `∩[A064805(n+1), A004271(n)]` -/
def P1995590116253149079.Spec : Prop :=
  ∀ n, (P1995590116253149079.a n : ℤ) = A064804 (n + 1)

end A064804

/-! ## A064804.P14040996790177074370

`∩[A064805(n+1), A004272(n)]`
-/

namespace A064804.P14040996790177074370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064805 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004272 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064804.P14040996790177074370

namespace A064804

/-- `∩[A064805(n+1), A004272(n)]` -/
def P14040996790177074370.Spec : Prop :=
  ∀ n, (P14040996790177074370.a n : ℤ) = A064804 (n + 1)

end A064804

/-! ## A064804.P12328887213488688027

`∩[A064805(n+1), A004279(n)]`
-/

namespace A064804.P12328887213488688027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064805 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004279 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064804.P12328887213488688027

namespace A064804

/-- `∩[A064805(n+1), A004279(n)]` -/
def P12328887213488688027.Spec : Prop :=
  ∀ n, (P12328887213488688027.a n : ℤ) = A064804 (n + 1)

end A064804

/-! ## A064804.P2373236475124818516

`filter[A064805(n+1), A135528(#)]`
-/

namespace A064804.P2373236475124818516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064805 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135528 (f1 j).toNat = 1) n)

end

end A064804.P2373236475124818516

namespace A064804

/-- `filter[A064805(n+1), A135528(#)]` -/
def P2373236475124818516.Spec : Prop :=
  ∀ n, P2373236475124818516.a n = A064804 (n + 1)

end A064804

/-! ## A064804.P1519152704599290049

`record[A038608(A064805(n+2))]`
-/

namespace A064804.P1519152704599290049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038608 (A064805 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A064804.P1519152704599290049

namespace A064804

/-- `record[A038608(A064805(n+2))]` -/
def P1519152704599290049.Spec : Prop :=
  ∀ n, P1519152704599290049.a n = A064804 (n + 1)

end A064804

/-! ## A064804.P14875041429894185715

`filter[A064805(n+1), A059841(#)]`
-/

namespace A064804.P14875041429894185715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064805 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A064804.P14875041429894185715

namespace A064804

/-- `filter[A064805(n+1), A059841(#)]` -/
def P14875041429894185715.Spec : Prop :=
  ∀ n, P14875041429894185715.a n = A064804 (n + 1)

end A064804

/-! ## A064804.P7842675579824344967

`filter[A064805(n+1), A266591(#)]`
-/

namespace A064804.P7842675579824344967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064805 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266591 (f1 j).toNat = 1) n)

end

end A064804.P7842675579824344967

namespace A064804

/-- `filter[A064805(n+1), A266591(#)]` -/
def P7842675579824344967.Spec : Prop :=
  ∀ n, P7842675579824344967.a n = A064804 (n + 1)

end A064804

/-! ## A064804.P6337074672516390530

`filter[A064805(n+1), A267043(#)]`
-/

namespace A064804.P6337074672516390530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064805 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267043 (f1 j).toNat = 1) n)

end

end A064804.P6337074672516390530

namespace A064804

/-- `filter[A064805(n+1), A267043(#)]` -/
def P6337074672516390530.Spec : Prop :=
  ∀ n, P6337074672516390530.a n = A064804 (n + 1)

end A064804

/-!
# A064805: Numbers k such that phi(k) > phi(k+2).

The programs for A064805, the canonical program `A064805.P2130029085127685637` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064805 has offset 1).

The definition of A064805 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A064805.P2130029085127685637

`lt[A000010(3+n), A000010(n+1)]+1`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A064805

/-- `lt[A000010(3+n), A000010(n+1)]+1` -/
def P2130029085127685637.Spec : Prop :=
  ∀ n, (P2130029085127685637.a n : ℤ) = A064805 (n + 1)

theorem P2130029085127685637.correct : P2130029085127685637.Spec := by
  intro n
  simp only [A064805, Nat.add_sub_cancel]

end A064805

/-! ## A064805.P15883338212585316733

`lt[A062570(n+3), A062570(n+1)]+1`
-/

namespace A064805.P15883338212585316733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062570 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062570 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A064805.P15883338212585316733

namespace A064805

/-- `lt[A062570(n+3), A062570(n+1)]+1` -/
def P15883338212585316733.Spec : Prop :=
  ∀ n, (P15883338212585316733.a n : ℤ) = A064805 (n + 1)

end A064805

/-! ## A064805.P9780049041467317401

`lt[A082023(n)+1, A082023(n+2)]`
-/

namespace A064805.P9780049041467317401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082023 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082023 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A064805.P9780049041467317401

namespace A064805

/-- `lt[A082023(n)+1, A082023(n+2)]` -/
def P9780049041467317401.Spec : Prop :=
  ∀ n, (P9780049041467317401.a n : ℤ) = A064805 (n + 1)

end A064805

/-! ## A064805.P10297581733483288462

`lt[A109607(2+n), A109607(n)]`
-/

namespace A064805.P10297581733483288462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109607 (2 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109607 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A064805.P10297581733483288462

namespace A064805

/-- `lt[A109607(2+n), A109607(n)]` -/
def P10297581733483288462.Spec : Prop :=
  ∀ n, (P10297581733483288462.a n : ℤ) = A064805 (n + 1)

end A064805

/-! ## A064805.P5562493294816562468

`lt[A000010(n+2), A000010(A028310(n))]`
-/

namespace A064805.P5562493294816562468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A064805.P5562493294816562468

namespace A064805

/-- `lt[A000010(n+2), A000010(A028310(n))]` -/
def P5562493294816562468.Spec : Prop :=
  ∀ n, (P5562493294816562468.a n : ℤ) = A064805 (n + 1)

end A064805

/-! ## A064805.P4547774399206871692

`lt[A062570(2*(n+2)), A062570(A004277(n))]`
-/

namespace A064805.P4547774399206871692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062570 (2 * (n + 2))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062570 (A004277 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A064805.P4547774399206871692

namespace A064805

/-- `lt[A062570(2*(n+2)), A062570(A004277(n))]` -/
def P4547774399206871692.Spec : Prop :=
  ∀ n, (P4547774399206871692.a n : ℤ) = A064805 (n + 1)

end A064805

/-! ## A064805.P7216303339259788203

`lt[A023896(n+3), A023896(n+1)]+1`
-/

namespace A064805.P7216303339259788203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023896 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023896 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A064805.P7216303339259788203

namespace A064805

/-- `lt[A023896(n+3), A023896(n+1)]+1` -/
def P7216303339259788203.Spec : Prop :=
  ∀ n, (P7216303339259788203.a n : ℤ) = A064805 (n + 1)

end A064805

/-! ## A064805.P4306949467226821618

`lt[A039649(n+3), A039649(n+1)]+1`
-/

namespace A064805.P4306949467226821618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039649 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039649 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A064805.P4306949467226821618

namespace A064805

/-- `lt[A039649(n+3), A039649(n+1)]+1` -/
def P4306949467226821618.Spec : Prop :=
  ∀ n, (P4306949467226821618.a n : ℤ) = A064805 (n + 1)

end A064805

/-! ## A064805.P3759673843189242162

`lt[A083542(n+1), A083542(A028310(n))]`
-/

namespace A064805.P3759673843189242162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083542 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083542 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A064805.P3759673843189242162

namespace A064805

/-- `lt[A083542(n+1), A083542(A028310(n))]` -/
def P3759673843189242162.Spec : Prop :=
  ∀ n, (P3759673843189242162.a n : ℤ) = A064805 (n + 1)

end A064805

/-! ## A064805.P1913807036518736902

`lt[A092404(n+1), A092404(A028310(n))]`
-/

namespace A064805.P1913807036518736902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092404 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092404 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A064805.P1913807036518736902

namespace A064805

/-- `lt[A092404(n+1), A092404(A028310(n))]` -/
def P1913807036518736902.Spec : Prop :=
  ∀ n, (P1913807036518736902.a n : ℤ) = A064805 (n + 1)

end A064805

/-! ## A064805.P3419435616534070045

`lt[A039649(n+2), A039649(A028310(n))]`
-/

namespace A064805.P3419435616534070045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039649 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039649 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A064805.P3419435616534070045

namespace A064805

/-- `lt[A039649(n+2), A039649(A028310(n))]` -/
def P3419435616534070045.Spec : Prop :=
  ∀ n, (P3419435616534070045.a n : ℤ) = A064805 (n + 1)

end A064805

/-! ## A064805.P5853311436285919763

`lt[A055034(n+2), A055034(A028310(n))]`
-/

namespace A064805.P5853311436285919763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055034 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055034 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A064805.P5853311436285919763

namespace A064805

/-- `lt[A055034(n+2), A055034(A028310(n))]` -/
def P5853311436285919763.Spec : Prop :=
  ∀ n, (P5853311436285919763.a n : ℤ) = A064805 (n + 1)

end A064805

/-! ## A064805.P15138865155289751113

`lt[A109606(n+2), A109606(A028310(n))]`
-/

namespace A064805.P15138865155289751113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109606 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109606 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A064805.P15138865155289751113

namespace A064805

/-- `lt[A109606(n+2), A109606(A028310(n))]` -/
def P15138865155289751113.Spec : Prop :=
  ∀ n, (P15138865155289751113.a n : ℤ) = A064805 (n + 1)

end A064805

/-! ## A064805.P5531507804374234421

`lt[A384710(n+2), A384710(n)]`
-/

namespace A064805.P5531507804374234421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384710 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384710 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A064805.P5531507804374234421

namespace A064805

/-- `lt[A384710(n+2), A384710(n)]` -/
def P5531507804374234421.Spec : Prop :=
  ∀ n, (P5531507804374234421.a n : ℤ) = A064805 (n + 1)

end A064805

/-! ## A064805.P12102100377931099828

`lt[A039649(n+2), A039649(A123108(2*n))]`
-/

namespace A064805.P12102100377931099828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039649 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039649 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A064805.P12102100377931099828

namespace A064805

/-- `lt[A039649(n+2), A039649(A123108(2*n))]` -/
def P12102100377931099828.Spec : Prop :=
  ∀ n, (P12102100377931099828.a n : ℤ) = A064805 (n + 1)

end A064805

/-! ## A064805.P13117125989674711048

`lt[A055034(n+2), A055034(A101279(2*n+1))]`
-/

namespace A064805.P13117125989674711048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055034 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055034 (A101279 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A064805.P13117125989674711048

namespace A064805

/-- `lt[A055034(n+2), A055034(A101279(2*n+1))]` -/
def P13117125989674711048.Spec : Prop :=
  ∀ n, (P13117125989674711048.a n : ℤ) = A064805 (n + 1)

end A064805

/-! ## A064805.P7829959266845373882

`lt[A109606(2*(n+2)), A109606(A004277(n))]`
-/

namespace A064805.P7829959266845373882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109606 (2 * (n + 2))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109606 (A004277 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A064805.P7829959266845373882

namespace A064805

/-- `lt[A109606(2*(n+2)), A109606(A004277(n))]` -/
def P7829959266845373882.Spec : Prop :=
  ∀ n, (P7829959266845373882.a n : ℤ) = A064805 (n + 1)

end A064805

/-! ## A064805.P4367253327009132773

`lt[A023022(n+2), A023022(A233583(n+1))]`
-/

namespace A064805.P4367253327009132773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023022 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023022 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A064805.P4367253327009132773

namespace A064805

/-- `lt[A023022(n+2), A023022(A233583(n+1))]` -/
def P4367253327009132773.Spec : Prop :=
  ∀ n, (P4367253327009132773.a n : ℤ) = A064805 (n + 1)

end A064805

/-! ## A064805.P3952804390912038393

`lt[A000010(n+2), A225530(n)]`
-/

namespace A064805.P3952804390912038393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225530 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A064805.P3952804390912038393

namespace A064805

/-- `lt[A000010(n+2), A225530(n)]` -/
def P3952804390912038393.Spec : Prop :=
  ∀ n, (P3952804390912038393.a n : ℤ) = A064805 (n + 1)

end A064805

/-! ## A064805.P13810659651443161343

`lt[A039649(n+2), A225530(n)]`
-/

namespace A064805.P13810659651443161343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039649 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225530 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A064805.P13810659651443161343

namespace A064805

/-- `lt[A039649(n+2), A225530(n)]` -/
def P13810659651443161343.Spec : Prop :=
  ∀ n, (P13810659651443161343.a n : ℤ) = A064805 (n + 1)

end A064805

/-!
# A064806: a(n) = n + digital root of n.

The programs for A064806, the canonical program `A064806.P4738020535382042154` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064806 has offset 1).

The definition of A064806 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A064806.P4689844862605738426

`n+2+n%9`
-/

namespace A064806.P4689844862605738426
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2 + n % 9

end

end A064806.P4689844862605738426

namespace A064806

/-- `n+2+n%9` -/
def P4689844862605738426.Spec : Prop :=
  ∀ n, (P4689844862605738426.a n : ℤ) = A064806 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4689844862605738426.correct : P4689844862605738426.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A064806] [A064806.P4689844862605738426.a, A064806.P4738020535382042154.a] [A010888, A010888.P12602340911021437531.a]

end A064806

/-! ## A064806.P2651986208744253671

`ogf((2+2x+2x^2+2x^3+2x^4+2x^5+2x^6+2x^7+2x^8-9x^9)/(1-x-x^9+x^10))`
-/

namespace A064806.P2651986208744253671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 2, 2, 2, 2, 2, 2, 2, 2, -9] [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] n

end

end A064806.P2651986208744253671

namespace A064806

/-- `ogf((2+2x+2x^2+2x^3+2x^4+2x^5+2x^6+2x^7+2x^8-9x^9)/(1-x-x^9+x^10))` -/
def P2651986208744253671.Spec : Prop :=
  ∀ n, P2651986208744253671.a n = A064806 (n + 1)

end A064806

/-! ## A064806.P4738020535382042154

`n+1+A010888(n+1)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A064806

/-- `n+1+A010888(n+1)` -/
def P4738020535382042154.Spec : Prop :=
  ∀ n, P4738020535382042154.a n = A064806 (n + 1)

theorem P4738020535382042154.correct : P4738020535382042154.Spec := by
  intro n
  simp only [A064806, Nat.add_sub_cancel]

end A064806

/-! ## A064806.P589924629673867769

`2+n%9+n`
-/

namespace A064806.P589924629673867769
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + (n % 9 + n)

end

end A064806.P589924629673867769

namespace A064806

/-- `2+n%9+n` -/
def P589924629673867769.Spec : Prop :=
  ∀ n, (P589924629673867769.a n : ℤ) = A064806 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P589924629673867769.correct : P589924629673867769.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A064806] [A064806.P589924629673867769.a, A064806.P4738020535382042154.a] [A010888, A010888.P12602340911021437531.a]

end A064806

/-! ## A064806.P17118116794756431798

`Δ[∑[dr(n)]+∑[n]]`
-/

namespace A064806.P17118116794756431798
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (n : ℤ)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A064806.P17118116794756431798

namespace A064806

/-- `Δ[∑[dr(n)]+∑[n]]` -/
def P17118116794756431798.Spec : Prop :=
  ∀ n, P17118116794756431798.a n = A064806 (n + 1)

end A064806

/-! ## A064806.P14069647281566292336

`1+dr(n+1)+n`
-/

namespace A064806.P14069647281566292336
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.digitalRoot (n + 1 : ℤ) + n

end

end A064806.P14069647281566292336

namespace A064806

/-- `1+dr(n+1)+n` -/
def P14069647281566292336.Spec : Prop :=
  ∀ n, (P14069647281566292336.a n : ℤ) = A064806 (n + 1)

end A064806

/-! ## A064806.P16624995686123153731

`∑[2-Δ[n-dr(n)]]`
-/

namespace A064806.P16624995686123153731
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (SequenceMachineLib.digitalRoot (n : ℤ) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064806.P16624995686123153731

namespace A064806

/-- `∑[2-Δ[n-dr(n)]]` -/
def P16624995686123153731.Spec : Prop :=
  ∀ n, P16624995686123153731.a n = A064806 (n + 1)

end A064806

/-! ## A064806.P3864816111553790746

`dr(xor(n, -1))-xor(n, -1)`
-/

namespace A064806.P3864816111553790746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.digitalRoot (Int.xor (n : ℤ) (-1)) : ℤ) - Int.xor (n : ℤ) (-1)

end

end A064806.P3864816111553790746

namespace A064806

/-- `dr(xor(n, -1))-xor(n, -1)` -/
def P3864816111553790746.Spec : Prop :=
  ∀ n, P3864816111553790746.a n = A064806 (n + 1)

end A064806

/-! ## A064806.P3601743983089007111

`fo[n-1-dr(5*n)]`
-/

namespace A064806.P3601743983089007111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1 - (SequenceMachineLib.digitalRoot (5 * n : ℤ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A064806.P3601743983089007111

namespace A064806

/-- `fo[n-1-dr(5*n)]` -/
def P3601743983089007111.Spec : Prop :=
  ∀ n, (P3601743983089007111.a n : ℤ) = A064806 (n + 1)

end A064806

/-! ## A064806.P16170653022308058707

`2*(n+1)-9*floor(n/9)`
-/

namespace A064806.P16170653022308058707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - 9 * ⌊(n : ℚ) / 9⌋

end

end A064806.P16170653022308058707

namespace A064806

/-- `2*(n+1)-9*floor(n/9)` -/
def P16170653022308058707.Spec : Prop :=
  ∀ n, P16170653022308058707.a n = A064806 (n + 1)

end A064806

/-! ## A064806.P10409509925443053145

`A076312(A280658(n+2))`
-/

namespace A064806.P10409509925443053145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076312 (A280658 (n + 2)).toNat

end

end A064806.P10409509925443053145

namespace A064806

/-- `A076312(A280658(n+2))` -/
def P10409509925443053145.Spec : Prop :=
  ∀ n, P10409509925443053145.a n = A064806 (n + 1)

end A064806

/-!
# A064807: Numbers which are divisible by their digital root (A010888).

The programs for A064807, the canonical program `A064807.P15331081347800531989` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064807 has offset 1).

The definition of A064807 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A064807.P15331081347800531989

`lt[lcm(n, dr(n)), 2*n]`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A064807

/-- `lt[lcm(n, dr(n)), 2*n]` -/
def P15331081347800531989.Spec : Prop :=
  ∀ n, (P15331081347800531989.a n : ℤ) = A064807 (n + 1)

theorem P15331081347800531989.correct : P15331081347800531989.Spec := by
  intro n
  simp only [A064807, Nat.add_sub_cancel]

end A064807

/-! ## A064807.P15185321648610004943

`eq[n+1, lcm(n+1, dr(n+1))]+1`
-/

namespace A064807.P15185321648610004943
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (n + 1) (SequenceMachineLib.digitalRoot (n + 1 : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A064807.P15185321648610004943

namespace A064807

/-- `eq[n+1, lcm(n+1, dr(n+1))]+1` -/
def P15185321648610004943.Spec : Prop :=
  ∀ n, (P15185321648610004943.a n : ℤ) = A064807 (n + 1)

end A064807

/-! ## A064807.P10005992523465850689

`record[(n+1)/exp((n+1)%dr(n+1))]`
-/

namespace A064807.P10005992523465850689
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) / Real.exp (((n + 1) % SequenceMachineLib.digitalRoot (n + 1 : ℤ) : ℕ) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A064807.P10005992523465850689

namespace A064807

/-- `record[(n+1)/exp((n+1)%dr(n+1))]` -/
def P10005992523465850689.Spec : Prop :=
  ∀ n, P10005992523465850689.a n = (A064807 (n + 1) : ℝ)

end A064807

/-! ## A064807.P5826930410526286633

`record[or(n+1, -(n+1)%dr(n+1))]`
-/

namespace A064807.P5826930410526286633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n + 1 : ℤ) (Int.tmod (-(n + 1 : ℤ)) (SequenceMachineLib.digitalRoot (n + 1 : ℤ) : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A064807.P5826930410526286633

namespace A064807

/-- `record[or(n+1, -(n+1)%dr(n+1))]` -/
def P5826930410526286633.Spec : Prop :=
  ∀ n, P5826930410526286633.a n = A064807 (n + 1)

end A064807

/-! ## A064807.P10611213532864895172

`eq[0, ∏{d}[n, dr(n)-#]]`
-/

namespace A064807.P10611213532864895172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f3 n), ((SequenceMachineLib.digitalRoot (n : ℤ) : ℤ) - (d : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A064807.P10611213532864895172

namespace A064807

/-- `eq[0, ∏{d}[n, dr(n)-#]]` -/
def P10611213532864895172.Spec : Prop :=
  ∀ n, (P10611213532864895172.a n : ℤ) = A064807 (n + 1)

end A064807

/-!
# A064808: a(n) is the (n+1)st (n+2)-gonal number.

The programs for A064808, the canonical program `A064808.P202906029436536577` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064808 has offset 0).

The definition of A064808 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A064808.P7693573962219848764

`(n+1)*(n²+2)/2`
-/

namespace A064808.P7693573962219848764
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (n ^ 2 + 2) : ℚ) / 2

end

end A064808.P7693573962219848764

namespace A064808

/-- `(n+1)*(n²+2)/2` -/
def P7693573962219848764.Spec : Prop :=
  ∀ n, P7693573962219848764.a n = (A064808 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P7693573962219848764.correct : P7693573962219848764.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A064808, Nat.add_sub_cancel, A064808.P7693573962219848764.a, A064808.P202906029436536577.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A064808, Nat.add_sub_cancel, A064808.P7693573962219848764.a, A064808.P202906029436536577.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A064808

/-! ## A064808.P10178779938502736105

`ogf((1-x+3x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A064808.P10178779938502736105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 3] [1, -4, 6, -4, 1] n

end

end A064808.P10178779938502736105

namespace A064808

/-- `ogf((1-x+3x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P10178779938502736105.Spec : Prop :=
  ∀ n, P10178779938502736105.a n = A064808 n

/-- Found by the tactic `generating_function`. -/
theorem P10178779938502736105.correct : P10178779938502736105.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A064808, Nat.add_sub_cancel, A064808.P10178779938502736105.a, A064808.P202906029436536577.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A064808

/-! ## A064808.P202906029436536577

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=3, a(2)=9, a(3)=22`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A064808

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P202906029436536577.Spec : Prop :=
  ∀ n, P202906029436536577.a n = A064808 n

theorem P202906029436536577.correct : P202906029436536577.Spec := by
  intro n
  simp only [A064808]

end A064808

/-! ## A064808.P11924052400614736667

`A006003(n+1)-A002378(n)`
-/

namespace A064808.P11924052400614736667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006003 (n + 1) - A002378 n

end

end A064808.P11924052400614736667

namespace A064808

/-- `A006003(n+1)-A002378(n)` -/
def P11924052400614736667.Spec : Prop :=
  ∀ n, P11924052400614736667.a n = A064808 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11924052400614736667.correct : P11924052400614736667.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A064808] [A064808.P11924052400614736667.a, A064808.P202906029436536577.a] [A002378, A002378.P6342434596694243671.a, A006003, A006003.P11212673743670392388.a]

end A064808

/-! ## A064808.P6923711378383342256

`∑[C(n, 2)+1+n²]`
-/

namespace A064808.P6923711378383342256
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 + (1 + n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064808.P6923711378383342256

namespace A064808

/-- `∑[C(n, 2)+1+n²]` -/
def P6923711378383342256.Spec : Prop :=
  ∀ n, (P6923711378383342256.a n : ℤ) = A064808 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6923711378383342256.correct : P6923711378383342256.Spec := by
  sequence_tactic Tactics.keepers_merged [A064808] [A064808.P6923711378383342256.f1, A064808.P6923711378383342256.a, A064808.P202906029436536577.a] []

end A064808

/-! ## A064808.P10042472298982734602

`∑[∑[a(n-1)+3]]` with `a(0)=1, a(1)=1`
-/

namespace A064808.P10042472298982734602
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f2 =>
  f2 (n - 1) + 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064808.P10042472298982734602

namespace A064808

/-- `∑[∑[a(n-1)+3]]` -/
def P10042472298982734602.Spec : Prop :=
  ∀ n, (P10042472298982734602.a n : ℤ) = A064808 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10042472298982734602.correct : P10042472298982734602.Spec := by
  sequence_tactic Tactics.keepers_merged [A064808] [A064808.P10042472298982734602.f2, A064808.P10042472298982734602.f1, A064808.P10042472298982734602.a, A064808.P202906029436536577.a] []

end A064808

/-! ## A064808.P13631424500150379105

`∑[∑[n-1]+or(2, n²)]`
-/

namespace A064808.P13631424500150379105
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (Nat.lor 2 (n ^ 2) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064808.P13631424500150379105

namespace A064808

/-- `∑[∑[n-1]+or(2, n²)]` -/
def P13631424500150379105.Spec : Prop :=
  ∀ n, P13631424500150379105.a n = A064808 n

end A064808

/-! ## A064808.P2163947707558235669

`∑[∑[n-1]+xor(2, n²)]`
-/

namespace A064808.P2163947707558235669
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (Nat.xor 2 (n ^ 2) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064808.P2163947707558235669

namespace A064808

/-- `∑[∑[n-1]+xor(2, n²)]` -/
def P2163947707558235669.Spec : Prop :=
  ∀ n, P2163947707558235669.a n = A064808 n

end A064808

/-! ## A064808.P6935253726940869097

`floor(n/acot(∑[n])+n+1)`
-/

namespace A064808.P6935253726940869097
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / SequenceMachineLib.acot ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) + (n + 1 : ℝ)⌋

end

end A064808.P6935253726940869097

namespace A064808

/-- `floor(n/acot(∑[n])+n+1)` -/
def P6935253726940869097.Spec : Prop :=
  ∀ n, P6935253726940869097.a n = A064808 n

end A064808

/-! ## A064808.P6745538489024127088

`round(n/acot(∑[n])+n+1)`
-/

namespace A064808.P6745538489024127088
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℝ) / SequenceMachineLib.acot ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) + (n + 1 : ℝ))

end

end A064808.P6745538489024127088

namespace A064808

/-- `round(n/acot(∑[n])+n+1)` -/
def P6745538489024127088.Spec : Prop :=
  ∀ n, P6745538489024127088.a n = A064808 n

end A064808

/-! ## A064808.P10622701658784155021

`∑[∑[ogf((1-x+3x^2)/(1-2x+x^2))]]`
-/

namespace A064808.P10622701658784155021
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 3] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064808.P10622701658784155021

namespace A064808

/-- `∑[∑[ogf((1-x+3x^2)/(1-2x+x^2))]]` -/
def P10622701658784155021.Spec : Prop :=
  ∀ n, P10622701658784155021.a n = A064808 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10622701658784155021.correct : P10622701658784155021.Spec := by
  sequence_tactic Tactics.keepers_merged [A064808] [A064808.P10622701658784155021.f2, A064808.P10622701658784155021.f1, A064808.P10622701658784155021.a, A064808.P202906029436536577.a] []

end A064808

/-! ## A064808.P3660066355526694259

`∑[3-∑[a(n-1)-3]]` with `a(0)=2`
-/

namespace A064808.P3660066355526694259
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  f2 (n - 1) - 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064808.P3660066355526694259

namespace A064808

/-- `∑[3-∑[a(n-1)-3]]` -/
def P3660066355526694259.Spec : Prop :=
  ∀ n, P3660066355526694259.a n = A064808 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3660066355526694259.correct : P3660066355526694259.Spec := by
  sequence_tactic Tactics.keepers_merged [A064808] [A064808.P3660066355526694259.f2, A064808.P3660066355526694259.f1, A064808.P3660066355526694259.a, A064808.P202906029436536577.a] []

end A064808

/-! ## A064808.P6580915043633743350

`1+n+n*C(n+1, 2)`
-/

namespace A064808.P6580915043633743350
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n + n * Nat.choose (n + 1) 2

end

end A064808.P6580915043633743350

namespace A064808

/-- `1+n+n*C(n+1, 2)` -/
def P6580915043633743350.Spec : Prop :=
  ∀ n, (P6580915043633743350.a n : ℤ) = A064808 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6580915043633743350.correct : P6580915043633743350.Spec := by
  sequence_tactic Tactics.keepers_merged [A064808] [A064808.P6580915043633743350.a, A064808.P202906029436536577.a] []

end A064808

/-! ## A064808.P13515851806979437901

`∑[lcm(n, n-1)+∑[n]+1]`
-/

namespace A064808.P13515851806979437901
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) ((n : ℤ) - 1) + (∑ j ∈ Finset.range (n + 1), f2 j + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064808.P13515851806979437901

namespace A064808

/-- `∑[lcm(n, n-1)+∑[n]+1]` -/
def P13515851806979437901.Spec : Prop :=
  ∀ n, (P13515851806979437901.a n : ℤ) = A064808 n

end A064808

/-! ## A064808.P130775279156443736

`∑[Δ[n*C(n, 2)]-(n-1)]`
-/

namespace A064808.P130775279156443736
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.choose n 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064808.P130775279156443736

namespace A064808

/-- `∑[Δ[n*C(n, 2)]-(n-1)]` -/
def P130775279156443736.Spec : Prop :=
  ∀ n, P130775279156443736.a n = A064808 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P130775279156443736.correct : P130775279156443736.Spec := by
  sequence_tactic Tactics.offset_window_closers [A064808] [A064808.P130775279156443736.f2, A064808.P130775279156443736.f1, A064808.P130775279156443736.a, A064808.P202906029436536577.a] []

end A064808

/-! ## A064808.P3937974445451549940

`lcm(n+1, n²)/2+n+1`
-/

namespace A064808.P3937974445451549940
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (n + 1) (n ^ 2) : ℚ) / 2 + (n + 1 : ℚ)

end

end A064808.P3937974445451549940

namespace A064808

/-- `lcm(n+1, n²)/2+n+1` -/
def P3937974445451549940.Spec : Prop :=
  ∀ n, P3937974445451549940.a n = (A064808 n : ℚ)

end A064808

/-! ## A064808.P17347801290531145586

`∑[∑[2*n]-(n-1-C(n, 2))]`
-/

namespace A064808.P17347801290531145586
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - ((n : ℤ) - 1 - (Nat.choose n 2 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064808.P17347801290531145586

namespace A064808

/-- `∑[∑[2*n]-(n-1-C(n, 2))]` -/
def P17347801290531145586.Spec : Prop :=
  ∀ n, P17347801290531145586.a n = A064808 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17347801290531145586.correct : P17347801290531145586.Spec := by
  sequence_tactic Tactics.keepers_merged [A064808] [A064808.P17347801290531145586.f2, A064808.P17347801290531145586.f1, A064808.P17347801290531145586.a, A064808.P202906029436536577.a] []

end A064808

/-! ## A064808.P2416775254968111066

`∑[A143689(n)]`
-/

namespace A064808.P2416775254968111066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143689 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064808.P2416775254968111066

namespace A064808

/-- `∑[A143689(n)]` -/
def P2416775254968111066.Spec : Prop :=
  ∀ n, P2416775254968111066.a n = A064808 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2416775254968111066.correct : P2416775254968111066.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A064808] [A064808.P2416775254968111066.f1, A064808.P2416775254968111066.a, A064808.P202906029436536577.a] [A143689, A143689.P2779484328448269126.a]

end A064808

/-! ## A064808.P8122241158570590747

`A100119(n)+n`
-/

namespace A064808.P8122241158570590747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100119 n + (n : ℤ)

end

end A064808.P8122241158570590747

namespace A064808

/-- `A100119(n)+n` -/
def P8122241158570590747.Spec : Prop :=
  ∀ n, P8122241158570590747.a n = A064808 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8122241158570590747.correct : P8122241158570590747.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A064808] [A064808.P8122241158570590747.a, A064808.P202906029436536577.a] [A100119, A100119.P5032130585363522634.a]

end A064808

/-! ## A064808.P14610220193337668648

`∑[A000326(n)+1]`
-/

namespace A064808.P14610220193337668648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000326 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064808.P14610220193337668648

namespace A064808

/-- `∑[A000326(n)+1]` -/
def P14610220193337668648.Spec : Prop :=
  ∀ n, P14610220193337668648.a n = A064808 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14610220193337668648.correct : P14610220193337668648.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A064808] [A064808.P14610220193337668648.f1, A064808.P14610220193337668648.a, A064808.P202906029436536577.a] [A000326, A000326.P15785277619453972366.a]

end A064808

/-!
# A064811: a(n) = Sum_{k=1..n} binomial(prime(n),k).

The programs for A064811, the canonical program `A064811.P4207676244465697337` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064811 has offset 1).

The definition of A064811 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(A000040(n+1), #+1)]` (program `A064811.P4207676244465697337`, by `A064811.P4207676244465697337.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A064811.P4207676244465697337

`∑{#}[n, C(A000040(n+1), #+1)]`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A064811

/-- `∑{#}[n, C(A000040(n+1), #+1)]` -/
def P4207676244465697337.Spec : Prop :=
  ∀ n, (P4207676244465697337.a n : ℤ) = A064811 (n + 1)

theorem P4207676244465697337.correct : P4207676244465697337.Spec := by
  intro n
  simp only [A064811, Nat.add_sub_cancel]

end A064811

/-!
# A064812: Smallest prime p such that the infinite sequence {p, p'=2p-1, p''=2p'-1, ...} begins with a string of exactly n primes.

The programs for A064812, there is no canonical definition to state claims against.
-/

/-! ## A064812.P14927950215418709467

`A039649(A163811(n)+A005603(n+1))`
-/

namespace A064812.P14927950215418709467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039649 (A163811 n + A005603 (n + 1)).toNat

end

end A064812.P14927950215418709467

/-!
# A064813: a(n) = binomial(composite(n), n), where composite = A002808, composite numbers.

The programs for A064813, the canonical program `A064813.P8078473473580934433` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064813 has offset 1).

The definition of A064813 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(A002808(n+1), n+1)` (program `A064813.P8078473473580934433`, by `A064813.P8078473473580934433.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A064813.P8078473473580934433

`C(A002808(n+1), n+1)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A064813

/-- `C(A002808(n+1), n+1)` -/
def P8078473473580934433.Spec : Prop :=
  ∀ n, (P8078473473580934433.a n : ℤ) = A064813 (n + 1)

theorem P8078473473580934433.correct : P8078473473580934433.Spec := by
  intro n
  simp only [A064813, Nat.add_sub_cancel]

end A064813

/-! ## A064813.P15677726219188099939

`C(A018252(n+2), n+1)`
-/

namespace A064813.P15677726219188099939
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A018252 (n + 2)).toNat (n + 1)

end

end A064813.P15677726219188099939

namespace A064813

/-- `C(A018252(n+2), n+1)` -/
def P15677726219188099939.Spec : Prop :=
  ∀ n, (P15677726219188099939.a n : ℤ) = A064813 (n + 1)

end A064813

/-! ## A064813.P8790008269654054668

`C(A065090(n+3), n+1)`
-/

namespace A064813.P8790008269654054668
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A065090 (n + 3)).toNat (n + 1)

end

end A064813.P8790008269654054668

namespace A064813

/-- `C(A065090(n+3), n+1)` -/
def P8790008269654054668.Spec : Prop :=
  ∀ n, (P8790008269654054668.a n : ℤ) = A064813 (n + 1)

end A064813

/-! ## A064813.P14657110624563041098

`C(A141468(n+3), n+1)`
-/

namespace A064813.P14657110624563041098
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A141468 (n + 3)).toNat (n + 1)

end

end A064813.P14657110624563041098

namespace A064813

/-- `C(A141468(n+3), n+1)` -/
def P14657110624563041098.Spec : Prop :=
  ∀ n, (P14657110624563041098.a n : ℤ) = A064813 (n + 1)

end A064813

/-! ## A064813.P5723300815796029273

`C(comp[A158611(n+1)], n+1)`
-/

namespace A064813.P5723300815796029273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n) (n + 1)

end

end A064813.P5723300815796029273

namespace A064813

/-- `C(comp[A158611(n+1)], n+1)` -/
def P5723300815796029273.Spec : Prop :=
  ∀ n, (P5723300815796029273.a n : ℤ) = A064813 (n + 1)

end A064813

/-! ## A064813.P4161482728650018480

`C(A067747(2*(n+1)), n+1)`
-/

namespace A064813.P4161482728650018480
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A067747 (2 * (n + 1))).toNat (n + 1)

end

end A064813.P4161482728650018480

namespace A064813

/-- `C(A067747(2*(n+1)), n+1)` -/
def P4161482728650018480.Spec : Prop :=
  ∀ n, (P4161482728650018480.a n : ℤ) = A064813 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4161482728650018480.correct : P4161482728650018480.Spec := by
  sequence_tactic Tactics.window7_closers_references [A064813] [A064813.P4161482728650018480.a, A064813.P8078473473580934433.a] [A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A067747, A067747.P14118183397394803050.a, A000005, A000005.P16091521709108585461.a, A000035, A000035.P2023072528413494694.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A059841, A059841.P7264174615531153985.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a]

end A064813

/-! ## A064813.P17103985955680853881

`C(A129131(2*n+1), n+1)`
-/

namespace A064813.P17103985955680853881
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A129131 (2 * n + 1)).toNat (n + 1)

end

end A064813.P17103985955680853881

namespace A064813

/-- `C(A129131(2*n+1), n+1)` -/
def P17103985955680853881.Spec : Prop :=
  ∀ n, (P17103985955680853881.a n : ℤ) = A064813 (n + 1)

end A064813

/-! ## A064813.P7512679137438915830

`C(comp[C(A006530(n+1), n)], n+1)`
-/

namespace A064813.P7512679137438915830
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A006530 (n + 1)).toNat n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) (n + 1)

end

end A064813.P7512679137438915830

namespace A064813

/-- `C(comp[C(A006530(n+1), n)], n+1)` -/
def P7512679137438915830.Spec : Prop :=
  ∀ n, (P7512679137438915830.a n : ℤ) = A064813 (n + 1)

end A064813

/-! ## A064813.P15085196418220585625

`C(comp[C(A014963(n+1), n)], n+1)`
-/

namespace A064813.P15085196418220585625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A014963 (n + 1)).toNat n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) (n + 1)

end

end A064813.P15085196418220585625

namespace A064813

/-- `C(comp[C(A014963(n+1), n)], n+1)` -/
def P15085196418220585625.Spec : Prop :=
  ∀ n, (P15085196418220585625.a n : ℤ) = A064813 (n + 1)

end A064813

/-! ## A064813.P14965343773651119005

`C(comp[C(A020639(n+1), n)], n+1)`
-/

namespace A064813.P14965343773651119005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A020639 (n + 1)).toNat n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) (n + 1)

end

end A064813.P14965343773651119005

namespace A064813

/-- `C(comp[C(A020639(n+1), n)], n+1)` -/
def P14965343773651119005.Spec : Prop :=
  ∀ n, (P14965343773651119005.a n : ℤ) = A064813 (n + 1)

end A064813

/-! ## A064813.P17478293909673461832

`C(comp[C(A318884(n+1), n)], n+1)`
-/

namespace A064813.P17478293909673461832
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A318884 (n + 1)).toNat n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) (n + 1)

end

end A064813.P17478293909673461832

namespace A064813

/-- `C(comp[C(A318884(n+1), n)], n+1)` -/
def P17478293909673461832.Spec : Prop :=
  ∀ n, (P17478293909673461832.a n : ℤ) = A064813 (n + 1)

end A064813

/-! ## A064813.P11515588502173479683

`C(lt[1, A001222(n+1)]+1, n+1)`
-/

namespace A064813.P11515588502173479683
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1) (n + 1)

end

end A064813.P11515588502173479683

namespace A064813

/-- `C(lt[1, A001222(n+1)]+1, n+1)` -/
def P11515588502173479683.Spec : Prop :=
  ∀ n, (P11515588502173479683.a n : ℤ) = A064813 (n + 1)

end A064813

/-! ## A064813.P2954086434811181278

`C(lt[2, A000005(n+1)]+1, n+1)`
-/

namespace A064813.P2954086434811181278
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1) (n + 1)

end

end A064813.P2954086434811181278

namespace A064813

/-- `C(lt[2, A000005(n+1)]+1, n+1)` -/
def P2954086434811181278.Spec : Prop :=
  ∀ n, (P2954086434811181278.a n : ℤ) = A064813 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2954086434811181278.correct : P2954086434811181278.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A064813] [A064813.P2954086434811181278.f1, A064813.P2954086434811181278.f2, A064813.P2954086434811181278.a, A064813.P8078473473580934433.a] [A000005, A000005.P16091521709108585461.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a]

end A064813

/-! ## A064813.P10958536175686556806

`C(lt[A000010(n+1), n]+1, n+1)`
-/

namespace A064813.P10958536175686556806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1) (n + 1)

end

end A064813.P10958536175686556806

namespace A064813

/-- `C(lt[A000010(n+1), n]+1, n+1)` -/
def P10958536175686556806.Spec : Prop :=
  ∀ n, (P10958536175686556806.a n : ℤ) = A064813 (n + 1)

end A064813

/-! ## A064813.P7962314610019524814

`C(comp[A000040(n+1)-4]+4, n+1)`
-/

namespace A064813.P7962314610019524814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - 4

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 4) (n + 1)

end

end A064813.P7962314610019524814

namespace A064813

/-- `C(comp[A000040(n+1)-4]+4, n+1)` -/
def P7962314610019524814.Spec : Prop :=
  ∀ n, (P7962314610019524814.a n : ℤ) = A064813 (n + 1)

end A064813

/-! ## A064813.P15513450716252650713

`C(lt[A006530(abs(1-n)+1), n], n+1)`
-/

namespace A064813.P15513450716252650713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (|1 - (n : ℤ)| + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n) (n + 1)

end

end A064813.P15513450716252650713

namespace A064813

/-- `C(lt[A006530(abs(1-n)+1), n], n+1)` -/
def P15513450716252650713.Spec : Prop :=
  ∀ n, (P15513450716252650713.a n : ℤ) = A064813 (n + 1)

end A064813

/-!
# A064814: Greatest common divisor of n and the n-th composite number.

The programs for A064814, the canonical program `A064814.P8119879285267834608` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064814 has offset 1).

The definition of A064814 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A064814.P8119879285267834608

`gcd(n+1, A002808(n+1))`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A064814

/-- `gcd(n+1, A002808(n+1))` -/
def P8119879285267834608.Spec : Prop :=
  ∀ n, (P8119879285267834608.a n : ℤ) = A064814 (n + 1)

theorem P8119879285267834608.correct : P8119879285267834608.Spec := by
  intro n
  simp only [A064814, Nat.add_sub_cancel]

end A064814

/-! ## A064814.P15309216374364095183

`gcd(1+n, Δ[A053767(n)])`
-/

namespace A064814.P15309216374364095183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053767 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 + n : ℤ) (f1 (n + 1) - f1 n)

end

end A064814.P15309216374364095183

namespace A064814

/-- `gcd(1+n, Δ[A053767(n)])` -/
def P15309216374364095183.Spec : Prop :=
  ∀ n, (P15309216374364095183.a n : ℤ) = A064814 (n + 1)

end A064814

/-! ## A064814.P17942790673478026540

`gcd(n+1, comp[A351078(n)])`
-/

namespace A064814.P17942790673478026540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351078 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n + 1) (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A064814.P17942790673478026540

namespace A064814

/-- `gcd(n+1, comp[A351078(n)])` -/
def P17942790673478026540.Spec : Prop :=
  ∀ n, (P17942790673478026540.a n : ℤ) = A064814 (n + 1)

end A064814

/-! ## A064814.P9631899061929933843

`(1+n)/A171528(n+1)`
-/

namespace A064814.P9631899061929933843
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / (A171528 (n + 1) : ℚ)

end

end A064814.P9631899061929933843

namespace A064814

/-- `(1+n)/A171528(n+1)` -/
def P9631899061929933843.Spec : Prop :=
  ∀ n, P9631899061929933843.a n = (A064814 (n + 1) : ℚ)

end A064814

/-! ## A064814.P7032780233881885291

`gcd(abs(1-n)+2, lt[0, A082023(n)])`
-/

namespace A064814.P7032780233881885291
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082023 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (|1 - (n : ℤ)| + 2) (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ)

end

end A064814.P7032780233881885291

namespace A064814

/-- `gcd(abs(1-n)+2, lt[0, A082023(n)])` -/
def P7032780233881885291.Spec : Prop :=
  ∀ n, (P7032780233881885291.a n : ℤ) = A064814 (n + 1)

end A064814

/-! ## A064814.P2894959790082578496

`gcd(C(n+1, n), comp[A158611(n+1)])`
-/

namespace A064814.P2894959790082578496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (Nat.choose (n + 1) n) (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A064814.P2894959790082578496

namespace A064814

/-- `gcd(C(n+1, n), comp[A158611(n+1)])` -/
def P2894959790082578496.Spec : Prop :=
  ∀ n, (P2894959790082578496.a n : ℤ) = A064814 (n + 1)

end A064814

/-! ## A064814.P393538162787886184

`gcd(∑[xor(2*n, (-1)^n)], A191992(n+1))`
-/

namespace A064814.P393538162787886184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (2 * n : ℤ) ((-1) ^ n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (∑ j ∈ Finset.range (n + 1), f1 j) (A191992 (n + 1))

end

end A064814.P393538162787886184

namespace A064814

/-- `gcd(∑[xor(2*n, (-1)^n)], A191992(n+1))` -/
def P393538162787886184.Spec : Prop :=
  ∀ n, (P393538162787886184.a n : ℤ) = A064814 (n + 1)

end A064814

/-! ## A064814.P12021164609810806115

`gcd(A056653(n+1), A131738(n))`
-/

namespace A064814.P12021164609810806115
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A056653 (n + 1)) (A131738 n)

end

end A064814.P12021164609810806115

namespace A064814

/-- `gcd(A056653(n+1), A131738(n))` -/
def P12021164609810806115.Spec : Prop :=
  ∀ n, (P12021164609810806115.a n : ℤ) = A064814 (n + 1)

end A064814

/-! ## A064814.P7829350555740504059

`A071228(n+1)/A071224(n+1)`
-/

namespace A064814.P7829350555740504059
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071228 (n + 1) : ℚ) / (A071224 (n + 1) : ℚ)

end

end A064814.P7829350555740504059

namespace A064814

/-- `A071228(n+1)/A071224(n+1)` -/
def P7829350555740504059.Spec : Prop :=
  ∀ n, P7829350555740504059.a n = (A064814 (n + 1) : ℚ)

end A064814

/-! ## A064814.P13330085352181016609

`A002808(n+1)/A171527(n+1)`
-/

namespace A064814.P13330085352181016609
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002808 (n + 1) : ℚ) / (A171527 (n + 1) : ℚ)

end

end A064814.P13330085352181016609

namespace A064814

/-- `A002808(n+1)/A171527(n+1)` -/
def P13330085352181016609.Spec : Prop :=
  ∀ n, P13330085352181016609.a n = (A064814 (n + 1) : ℚ)

end A064814

/-! ## A064814.P2412520137685722410

`A018252(n+2)/A171527(n+1)`
-/

namespace A064814.P2412520137685722410
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A018252 (n + 2) : ℚ) / (A171527 (n + 1) : ℚ)

end

end A064814.P2412520137685722410

namespace A064814

/-- `A018252(n+2)/A171527(n+1)` -/
def P2412520137685722410.Spec : Prop :=
  ∀ n, P2412520137685722410.a n = (A064814 (n + 1) : ℚ)

end A064814

/-! ## A064814.P15677021906759899406

`gcd(A000027(n+1), A065860(n+1))`
-/

namespace A064814.P15677021906759899406
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000027 (n + 1)) (A065860 (n + 1))

end

end A064814.P15677021906759899406

namespace A064814

/-- `gcd(A000027(n+1), A065860(n+1))` -/
def P15677021906759899406.Spec : Prop :=
  ∀ n, (P15677021906759899406.a n : ℤ) = A064814 (n + 1)

end A064814

/-! ## A064814.P7007673592049119026

`gcd(A061019(n+1), A067563(n+1))`
-/

namespace A064814.P7007673592049119026
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A061019 (n + 1)) (A067563 (n + 1))

end

end A064814.P7007673592049119026

namespace A064814

/-- `gcd(A061019(n+1), A067563(n+1))` -/
def P7007673592049119026.Spec : Prop :=
  ∀ n, (P7007673592049119026.a n : ℤ) = A064814 (n + 1)

end A064814

/-! ## A064814.P6228758079226834026

`gcd(A071224(n+1), A161537(n+1))`
-/

namespace A064814.P6228758079226834026
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A071224 (n + 1)) (A161537 (n + 1))

end

end A064814.P6228758079226834026

namespace A064814

/-- `gcd(A071224(n+1), A161537(n+1))` -/
def P6228758079226834026.Spec : Prop :=
  ∀ n, (P6228758079226834026.a n : ℤ) = A064814 (n + 1)

end A064814

/-! ## A064814.P8530843671213627661

`gcd(A064505(n+1), A191992(n+1))`
-/

namespace A064814.P8530843671213627661
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A064505 (n + 1)) (A191992 (n + 1))

end

end A064814.P8530843671213627661

namespace A064814

/-- `gcd(A064505(n+1), A191992(n+1))` -/
def P8530843671213627661.Spec : Prop :=
  ∀ n, (P8530843671213627661.a n : ℤ) = A064814 (n + 1)

end A064814

/-! ## A064814.P8523079786479169730

`gcd(lt[2, A000005(n+1)]+1, A103164(n+1))`
-/

namespace A064814.P8523079786479169730
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1 : ℤ) (A103164 (n + 1))

end

end A064814.P8523079786479169730

namespace A064814

/-- `gcd(lt[2, A000005(n+1)]+1, A103164(n+1))` -/
def P8523079786479169730.Spec : Prop :=
  ∀ n, (P8523079786479169730.a n : ℤ) = A064814 (n + 1)

end A064814

/-! ## A064814.P17664795298461658346

`(A163871(n+1)-A062825(n+2))/A171527(n+1)`
-/

namespace A064814.P17664795298461658346
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163871 (n + 1) - A062825 (n + 2) : ℚ) / (A171527 (n + 1) : ℚ)

end

end A064814.P17664795298461658346

namespace A064814

/-- `(A163871(n+1)-A062825(n+2))/A171527(n+1)` -/
def P17664795298461658346.Spec : Prop :=
  ∀ n, P17664795298461658346.a n = (A064814 (n + 1) : ℚ)

end A064814

/-! ## A064814.P11451059662530327994

`gcd(lt[1, A078898(n)], A103164(n+1))`
-/

namespace A064814.P11451059662530327994
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) (A103164 (n + 1))

end

end A064814.P11451059662530327994

namespace A064814

/-- `gcd(lt[1, A078898(n)], A103164(n+1))` -/
def P11451059662530327994.Spec : Prop :=
  ∀ n, (P11451059662530327994.a n : ℤ) = A064814 (n + 1)

end A064814

/-! ## A064814.P8457475813243206012

`gcd(A018252(n+2), A160793(2*n+1))`
-/

namespace A064814.P8457475813243206012
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A018252 (n + 2)) (A160793 (2 * n + 1))

end

end A064814.P8457475813243206012

namespace A064814

/-- `gcd(A018252(n+2), A160793(2*n+1))` -/
def P8457475813243206012.Spec : Prop :=
  ∀ n, (P8457475813243206012.a n : ℤ) = A064814 (n + 1)

end A064814

/-!
# A064815: Related to enumeration of finite automata.

The programs for A064815, the canonical program `A064815.P5138657126290158834` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064815 has offset 1).

The definition of A064815 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A064815.P5138657126290158834

`2*(2*(n+1)-3)*a(n-1)+2*(2*(n+1)-5)*(n-3)*a(n-2)` with `a(0)=1, a(1)=1, a(2)=6`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A064815

/-- `2*(2*(n+1)-3)*a(n-1)+2*(2*(n+1)-5)*(n-3)*a(n-2)` -/
def P5138657126290158834.Spec : Prop :=
  ∀ n, P5138657126290158834.a n = A064815 (n + 1)

theorem P5138657126290158834.correct : P5138657126290158834.Spec := by
  intro n
  simp only [A064815, Nat.add_sub_cancel]

end A064815

/-!
# A064816: Numbers which are the sums of two positive triangular numbers (A000217) in exactly two different ways.

The programs for A064816, the canonical program `A064816.P8948604951401718138` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064816 has offset 1).

The definition of A064816 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1648 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A064816.P4282874487714021228

`eq[2, A052344(n)]`
-/

namespace A064816.P4282874487714021228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052344 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A064816.P4282874487714021228

namespace A064816

/-- `eq[2, A052344(n)]` -/
def P4282874487714021228.Spec : Prop :=
  ∀ n, (P4282874487714021228.a n : ℤ) = A064816 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4282874487714021228.correct : P4282874487714021228.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A064816] [A064816.P4282874487714021228.f1, A064816.P4282874487714021228.f2, A064816.P4282874487714021228.a, A064816.P8948604951401718138.f1, A064816.P8948604951401718138.f2, A064816.P8948604951401718138.a] [A052344, A052344.P15195332241825076864.a, A053603, A053603.P8228624408487937013.a, A008441, A008441.P257068461411472066.a, A046698, A046698.P7385547556069971027.a, A198954, A198954.P2690440958221023727.a, A002654, A002654.P11574922253888480122.a, A053187, A053187.P5980113714214141663.a, A001826, A001826.P1518250824516108745.a, A001842, A001842.P7159875081872045936.f1, A001842.P7159875081872045936.a]

end A064816

/-! ## A064816.P8948604951401718138

`eq[2, ceil(A053603(n)/2)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A064816

/-- `eq[2, ceil(A053603(n)/2)]` -/
def P8948604951401718138.Spec : Prop :=
  ∀ n, (P8948604951401718138.a n : ℤ) = A064816 (n + 1)

theorem P8948604951401718138.correct : P8948604951401718138.Spec := by
  intro n
  simp only [A064816, Nat.add_sub_cancel]

end A064816

/-! ## A064816.P13089046589614459145

`eq[2, A110654(A053603(n))]`
-/

namespace A064816.P13089046589614459145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A053603 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A064816.P13089046589614459145

namespace A064816

/-- `eq[2, A110654(A053603(n))]` -/
def P13089046589614459145.Spec : Prop :=
  ∀ n, (P13089046589614459145.a n : ℤ) = A064816 (n + 1)

end A064816

/-! ## A064816.P6448122105584500336

`eq[1, A011864(A053603(n)+1)]`
-/

namespace A064816.P6448122105584500336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011864 (A053603 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A064816.P6448122105584500336

namespace A064816

/-- `eq[1, A011864(A053603(n)+1)]` -/
def P6448122105584500336.Spec : Prop :=
  ∀ n, (P6448122105584500336.a n : ℤ) = A064816 (n + 1)

end A064816

/-! ## A064816.P6451946049964902757

`eq[A010054(n)+2, A052343(n)]`
-/

namespace A064816.P6451946049964902757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052343 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A064816.P6451946049964902757

namespace A064816

/-- `eq[A010054(n)+2, A052343(n)]` -/
def P6451946049964902757.Spec : Prop :=
  ∀ n, (P6451946049964902757.a n : ℤ) = A064816 (n + 1)

end A064816

/-! ## A064816.P8694106319079997109

`eq[A073423(n)+2, A052343(n)]`
-/

namespace A064816.P8694106319079997109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073423 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052343 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A064816.P8694106319079997109

namespace A064816

/-- `eq[A073423(n)+2, A052343(n)]` -/
def P8694106319079997109.Spec : Prop :=
  ∀ n, (P8694106319079997109.a n : ℤ) = A064816 (n + 1)

end A064816

/-! ## A064816.P14249012485975770991

`eq[A073424(n)+2, A052343(n)]`
-/

namespace A064816.P14249012485975770991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073424 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052343 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A064816.P14249012485975770991

namespace A064816

/-- `eq[A073424(n)+2, A052343(n)]` -/
def P14249012485975770991.Spec : Prop :=
  ∀ n, (P14249012485975770991.a n : ℤ) = A064816 (n + 1)

end A064816

/-! ## A064816.P16128801711988703159

`eq[A307597(n)+2, A053603(n)]`
-/

namespace A064816.P16128801711988703159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307597 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053603 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A064816.P16128801711988703159

namespace A064816

/-- `eq[A307597(n)+2, A053603(n)]` -/
def P16128801711988703159.Spec : Prop :=
  ∀ n, (P16128801711988703159.a n : ℤ) = A064816 (n + 1)

end A064816

/-! ## A064816.P979537011296055081

`eq[2, A007318(A007294(2*A053603(n)))]`
-/

namespace A064816.P979537011296055081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A007294 (2 * A053603 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A064816.P979537011296055081

namespace A064816

/-- `eq[2, A007318(A007294(2*A053603(n)))]` -/
def P979537011296055081.Spec : Prop :=
  ∀ n, (P979537011296055081.a n : ℤ) = A064816 (n + 1)

end A064816

/-! ## A064816.P7208668442593351070

`eq[A052343(n)+1, A010702(A113407(n))]`
-/

namespace A064816.P7208668442593351070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052343 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010702 (A113407 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A064816.P7208668442593351070

namespace A064816

/-- `eq[A052343(n)+1, A010702(A113407(n))]` -/
def P7208668442593351070.Spec : Prop :=
  ∀ n, (P7208668442593351070.a n : ℤ) = A064816 (n + 1)

end A064816

/-! ## A064816.P715635362957560962

`eq[3, A000217(A053603(n)-A307597(n))]`
-/

namespace A064816.P715635362957560962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A053603 n - A307597 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A064816.P715635362957560962

namespace A064816

/-- `eq[3, A000217(A053603(n)-A307597(n))]` -/
def P715635362957560962.Spec : Prop :=
  ∀ n, (P715635362957560962.a n : ℤ) = A064816 (n + 1)

end A064816

/-! ## A064816.P17621336220106966180

`eq[6, A053603(A053603(n)²²)]`
-/

namespace A064816.P17621336220106966180
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053603 ((A053603 n ^ 2) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A064816.P17621336220106966180

namespace A064816

/-- `eq[6, A053603(A053603(n)²²)]` -/
def P17621336220106966180.Spec : Prop :=
  ∀ n, (P17621336220106966180.a n : ℤ) = A064816 (n + 1)

end A064816

/-!
# A064819: a(n) = p(1)*p(2)*...*p(n) - p(n+1)^2, where p(i) = i-th prime.

The programs for A064819, the canonical program `A064819.P1917028633672750584` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064819 has offset 1).

The definition of A064819 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A064819.P1917028633672750584

`a(n-1)*A000040(n+1)+A000040(n+1)^3-A000040(n+2)²` with `a(0)=-7`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A064819

/-- `a(n-1)*A000040(n+1)+A000040(n+1)^3-A000040(n+2)²` -/
def P1917028633672750584.Spec : Prop :=
  ∀ n, P1917028633672750584.a n = A064819 (n + 1)

theorem P1917028633672750584.correct : P1917028633672750584.Spec := by
  intro n
  simp only [A064819, Nat.add_sub_cancel]

end A064819

/-! ## A064819.P16880456040779004473

`∏[Δ[A007504(n)]]-p?[2*n+1]²`
-/

namespace A064819.P16880456040779004473
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j - (f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n) ^ 2 : ℤ)

end

end A064819.P16880456040779004473

namespace A064819

/-- `∏[Δ[A007504(n)]]-p?[2*n+1]²` -/
def P16880456040779004473.Spec : Prop :=
  ∀ n, P16880456040779004473.a n = A064819 (n + 1)

end A064819

/-! ## A064819.P21112710997208745

`∏[p?[A014681(n)]]-p?[2*n+1]²`
-/

namespace A064819.P21112710997208745
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j - (f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n) ^ 2 : ℤ)

end

end A064819.P21112710997208745

namespace A064819

/-- `∏[p?[A014681(n)]]-p?[2*n+1]²` -/
def P21112710997208745.Spec : Prop :=
  ∀ n, P21112710997208745.a n = A064819 (n + 1)

end A064819

/-! ## A064819.P1837512873749924889

`∏[A000040(n+1)]-p?[2*n+1]²`
-/

namespace A064819.P1837512873749924889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j - (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) ^ 2 : ℤ)

end

end A064819.P1837512873749924889

namespace A064819

/-- `∏[A000040(n+1)]-p?[2*n+1]²` -/
def P1837512873749924889.Spec : Prop :=
  ∀ n, P1837512873749924889.a n = A064819 (n + 1)

end A064819

/-! ## A064819.P16185176107371125034

`Δ[A143293(n)-A024450(n+1)]`
-/

namespace A064819.P16185176107371125034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143293 n - A024450 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A064819.P16185176107371125034

namespace A064819

/-- `Δ[A143293(n)-A024450(n+1)]` -/
def P16185176107371125034.Spec : Prop :=
  ∀ n, P16185176107371125034.a n = A064819 (n + 1)

end A064819

/-! ## A064819.P401749540029414195

`A002110(n+1)-A001248(n+2)`
-/

namespace A064819.P401749540029414195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (n + 1) - A001248 (n + 2)

end

end A064819.P401749540029414195

namespace A064819

/-- `A002110(n+1)-A001248(n+2)` -/
def P401749540029414195.Spec : Prop :=
  ∀ n, P401749540029414195.a n = A064819 (n + 1)

end A064819

/-! ## A064819.P15724728568426123223

`A002110(n+1)-A000040(n+2)²`
-/

namespace A064819.P15724728568426123223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (n + 1) - A000040 (n + 2) ^ 2

end

end A064819.P15724728568426123223

namespace A064819

/-- `A002110(n+1)-A000040(n+2)²` -/
def P15724728568426123223.Spec : Prop :=
  ∀ n, P15724728568426123223.a n = A064819 (n + 1)

end A064819

/-! ## A064819.P4315604310664425188

`A002110(n+1)-A006005(n+2)²`
-/

namespace A064819.P4315604310664425188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (n + 1) - A006005 (n + 2) ^ 2

end

end A064819.P4315604310664425188

namespace A064819

/-- `A002110(n+1)-A006005(n+2)²` -/
def P4315604310664425188.Spec : Prop :=
  ∀ n, P4315604310664425188.a n = A064819 (n + 1)

end A064819

/-! ## A064819.P10195572209140385161

`A002110(n+1)-A216886(n+2)²`
-/

namespace A064819.P10195572209140385161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (n + 1) - A216886 (n + 2) ^ 2

end

end A064819.P10195572209140385161

namespace A064819

/-- `A002110(n+1)-A216886(n+2)²` -/
def P10195572209140385161.Spec : Prop :=
  ∀ n, P10195572209140385161.a n = A064819 (n + 1)

end A064819

/-! ## A064819.P5260543386876172934

`∏[A000040(n+1)]-A065091(n+1)²`
-/

namespace A064819.P5260543386876172934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j - A065091 (n + 1) ^ 2

end

end A064819.P5260543386876172934

namespace A064819

/-- `∏[A000040(n+1)]-A065091(n+1)²` -/
def P5260543386876172934.Spec : Prop :=
  ∀ n, P5260543386876172934.a n = A064819 (n + 1)

end A064819

/-!
# A064821: Number of ways of writing the numbers 1 .. n in a sequence so that the sum of any two adjacent numbers is a prime; reversing the sequence does not count as different.

The programs for A064821, there is no canonical definition to state claims against.
-/

/-! ## A064821.P10303762693396184459

`floor(A103839(1+n)/2)`
-/

namespace A064821.P10303762693396184459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A103839 (1 + n) : ℚ) / 2⌋

end

end A064821.P10303762693396184459

/-! ## A064821.P10905025482880056553

`A051239(n+1)%(4^n)`
-/

namespace A064821.P10905025482880056553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A051239 (n + 1)) (4 ^ n : ℤ)

end

end A064821.P10905025482880056553

/-! ## A064821.P10740972133478930155

`A051239(a(2%n)+n)` with `a(0)=0`
-/

namespace A064821.P10740972133478930155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A051239 (a (2 % n) + (n : ℤ)).toNat

end

end A064821.P10740972133478930155

/-! ## A064821.P14862535385824321913

`A051239(n+1)-A000007(n)`
-/

namespace A064821.P14862535385824321913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051239 (n + 1) - A000007 n

end

end A064821.P14862535385824321913

/-! ## A064821.P4617853897743535360

`A051239(n+1)-A088157(n)`
-/

namespace A064821.P4617853897743535360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051239 (n + 1) - A088157 n

end

end A064821.P4617853897743535360

/-!
# A064823: Number of indices 1 <= i <= n with A000796(i)=A000796(n).

The programs for A064823, there is no canonical definition to state claims against.
-/

/-! ## A064823.P2187009732980441474

`A059995(A065253(1+n))+1`
-/

namespace A064823.P2187009732980441474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059995 (A065253 (1 + n)).toNat + 1

end

end A064823.P2187009732980441474

/-! ## A064823.P17743080900052677572

`A008616(A065253(n+1)+A030644(n))`
-/

namespace A064823.P17743080900052677572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008616 (A065253 (n + 1) + A030644 (n + 1)).toNat

end

end A064823.P17743080900052677572

/-! ## A064823.P1022077004143532462

`A008676(3*A004526(A065253(n+1)))`
-/

namespace A064823.P1022077004143532462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008676 (3 * A004526 (A065253 (n + 1)).toNat).toNat

end

end A064823.P1022077004143532462

/-! ## A064823.P14649428038544909935

`A128117(A351192(A324736(n+2)))`
-/

namespace A064823.P14649428038544909935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128117 (A351192 (A324736 (n + 2)).toNat).toNat

end

end A064823.P14649428038544909935

/-!
# A064824: Same as A065191 but with B_[1]=( i mod 10, i=0,1,2,3..).

The programs for A064824, there is no canonical definition to state claims against.
-/

/-! ## A064824.P13303926771392393628

`(A065191(1+n)-1)%10`
-/

namespace A064824.P13303926771392393628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065191 (1 + n) - 1) 10

end

end A064824.P13303926771392393628

/-! ## A064824.P11566958384931929461

`A010879(A065191(n+1)-1)`
-/

namespace A064824.P11566958384931929461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 (A065191 (n + 1) - 1).toNat

end

end A064824.P11566958384931929461

/-! ## A064824.P16292183685964228266

`A102493(A065191(1+n))%A040870(n)`
-/

namespace A064824.P16292183685964228266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A102493 (A065191 (1 + n)).toNat) (A040870 n)

end

end A064824.P16292183685964228266

/-!
# A064825: Numbers which are the sums of three positive triangular numbers in exactly two different ways.

The programs for A064825, there is no canonical definition to state claims against.
-/

/-! ## A064825.P1210324731935263658

`eq[2, A063993(n)]`
-/

namespace A064825.P1210324731935263658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063993 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A064825.P1210324731935263658

/-! ## A064825.P5131783475674799456

`eq[A052343(n)+2, A002636(n)]`
-/

namespace A064825.P5131783475674799456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052343 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002636 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A064825.P5131783475674799456

/-! ## A064825.P17877834734204025669

`eq[A002636(n)-A040000(n), A052343(n)]`
-/

namespace A064825.P17877834734204025669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002636 n - A040000 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052343 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A064825.P17877834734204025669

/-! ## A064825.P17509833805777926231

`eq[A002636(n)-A000161(4*n+1), A040000(n)]`
-/

namespace A064825.P17509833805777926231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002636 n - A000161 (4 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A064825.P17509833805777926231

/-! ## A064825.P10143437454108268298

`eq[A002636(n)-A025435(4*n+1), A040000(n)]`
-/

namespace A064825.P10143437454108268298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002636 n - A025435 (4 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A064825.P10143437454108268298

/-! ## A064825.P5883592308035395102

`eq[A002636(n)-A052344(9*n+2), A040000(n)]`
-/

namespace A064825.P5883592308035395102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002636 n - A052344 (9 * n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A064825.P5883592308035395102

/-! ## A064825.P5032009098041626124

`eq[A002636(n)-A000925(4*n+1)/2, A040000(n)]`
-/

namespace A064825.P5032009098041626124
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002636 n : ℚ) - (A000925 (4 * n + 1) : ℚ) / 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℚ)) n

end

end A064825.P5032009098041626124

/-!
# A064827: Numbers k such that each digit of k occurs among the digits of k^2.

The programs for A064827, there is no canonical definition to state claims against.
-/

/-! ## A064827.P5699043783831067092

`A046827(2+n)`
-/

namespace A064827.P5699043783831067092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046827 (2 + n)

end

end A064827.P5699043783831067092

/-! ## A064827.P17036991080250282038

`record[A046827(A001281(A004277(n)))]`
-/

namespace A064827.P17036991080250282038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046827 (A001281 (A004277 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A064827.P17036991080250282038

/-! ## A064827.P15841966740906950503

`record[A046827(A001281(A007843(n)))]`
-/

namespace A064827.P15841966740906950503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046827 (A001281 (A007843 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A064827.P15841966740906950503

/-! ## A064827.P8080796876484889347

`record[A046827(A133310(A008619(n)))]`
-/

namespace A064827.P8080796876484889347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046827 (A133310 (A008619 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A064827.P8080796876484889347

/-! ## A064827.P7409046565399267219

`record[A046827(A133310(A028242(n)))]`
-/

namespace A064827.P7409046565399267219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046827 (A133310 (A028242 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A064827.P7409046565399267219

/-! ## A064827.P17243966004352070960

`record[A046827(A000267(A004442(n)))]`
-/

namespace A064827.P17243966004352070960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046827 (A000267 (A004442 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A064827.P17243966004352070960

/-! ## A064827.P4631507017154041278

`record[A046827(A002024(A020484(n)))]`
-/

namespace A064827.P4631507017154041278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046827 (A002024 (A020484 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A064827.P4631507017154041278

/-! ## A064827.P383935556465165029

`record[A046827(A132749(A000124(n)))]`
-/

namespace A064827.P383935556465165029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046827 (A132749 (A000124 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A064827.P383935556465165029

/-!
# A064828: Numbers which are the sum of two positive triangular numbers in exactly three different ways.

The programs for A064828, the canonical program `A064828.P10612756008420980911` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064828 has offset 1).

The definition of A064828 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 215 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A064828.P6604362733454659447

`eq[3, A052344(n)]`
-/

namespace A064828.P6604362733454659447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052344 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A064828.P6604362733454659447

namespace A064828

/-- `eq[3, A052344(n)]` -/
def P6604362733454659447.Spec : Prop :=
  ∀ n, (P6604362733454659447.a n : ℤ) = A064828 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6604362733454659447.correct : P6604362733454659447.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A064828] [A064828.P6604362733454659447.f1, A064828.P6604362733454659447.f2, A064828.P6604362733454659447.a, A064828.P10612756008420980911.f1, A064828.P10612756008420980911.f2, A064828.P10612756008420980911.a] [A052344, A052344.P15195332241825076864.a, A053603, A053603.P8228624408487937013.a, A008441, A008441.P257068461411472066.a, A046698, A046698.P7385547556069971027.a, A198954, A198954.P2690440958221023727.a, A002654, A002654.P11574922253888480122.a, A053187, A053187.P5980113714214141663.a, A001826, A001826.P1518250824516108745.a, A001842, A001842.P7159875081872045936.f1, A001842.P7159875081872045936.a]

end A064828

/-! ## A064828.P10612756008420980911

`eq[3, ceil(A053603(n)/2)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A064828

/-- `eq[3, ceil(A053603(n)/2)]` -/
def P10612756008420980911.Spec : Prop :=
  ∀ n, (P10612756008420980911.a n : ℤ) = A064828 (n + 1)

theorem P10612756008420980911.correct : P10612756008420980911.Spec := by
  intro n
  simp only [A064828, Nat.add_sub_cancel]

end A064828

/-! ## A064828.P6300465814390965926

`eq[2, A102563(A053603(n))]`
-/

namespace A064828.P6300465814390965926
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102563 (A053603 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A064828.P6300465814390965926

namespace A064828

/-- `eq[2, A102563(A053603(n))]` -/
def P6300465814390965926.Spec : Prop :=
  ∀ n, (P6300465814390965926.a n : ℤ) = A064828 (n + 1)

end A064828

/-! ## A064828.P2157442821296276824

`eq[A010054(n)+3, A052343(n)]`
-/

namespace A064828.P2157442821296276824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n + 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052343 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A064828.P2157442821296276824

namespace A064828

/-- `eq[A010054(n)+3, A052343(n)]` -/
def P2157442821296276824.Spec : Prop :=
  ∀ n, (P2157442821296276824.a n : ℤ) = A064828 (n + 1)

end A064828

/-! ## A064828.P11857547577326077309

`eq[3, A053603(n)-A307597(n)]`
-/

namespace A064828.P11857547577326077309
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053603 n - A307597 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A064828.P11857547577326077309

namespace A064828

/-- `eq[3, A053603(n)-A307597(n)]` -/
def P11857547577326077309.Spec : Prop :=
  ∀ n, (P11857547577326077309.a n : ℤ) = A064828 (n + 1)

end A064828

/-! ## A064828.P16096135316904129074

`eq[2, A000045(round(A053603(n)/2))]`
-/

namespace A064828.P16096135316904129074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.roundAway ((A053603 n : ℚ) / 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A064828.P16096135316904129074

namespace A064828

/-- `eq[2, A000045(round(A053603(n)/2))]` -/
def P16096135316904129074.Spec : Prop :=
  ∀ n, (P16096135316904129074.a n : ℤ) = A064828 (n + 1)

end A064828

/-! ## A064828.P3694298364676037993

`eq[3, A000041(round(A053603(n)/2))]`
-/

namespace A064828.P3694298364676037993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (SequenceMachineLib.roundAway ((A053603 n : ℚ) / 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A064828.P3694298364676037993

namespace A064828

/-- `eq[3, A000041(round(A053603(n)/2))]` -/
def P3694298364676037993.Spec : Prop :=
  ∀ n, (P3694298364676037993.a n : ℤ) = A064828 (n + 1)

end A064828

/-! ## A064828.P16836733652710925653

`eq[A010702(A113407(n)), A052343(n)]`
-/

namespace A064828.P16836733652710925653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010702 (A113407 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052343 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A064828.P16836733652710925653

namespace A064828

/-- `eq[A010702(A113407(n)), A052343(n)]` -/
def P16836733652710925653.Spec : Prop :=
  ∀ n, (P16836733652710925653.a n : ℤ) = A064828 (n + 1)

end A064828

/-!
# A064829: Smallest number greater than 1 which ends in an odd digit in bases 2 through n.

The programs for A064829, there is no canonical definition to state claims against.
-/

/-! ## A064829.P6675363216618589852

`p?[A367505(n)]`
-/

namespace A064829.P6675363216618589852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367505 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A064829.P6675363216618589852

/-! ## A064829.P911151077420176968

`filter[A367505(n), A010051(#)]`
-/

namespace A064829.P911151077420176968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367505 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A064829.P911151077420176968

/-! ## A064829.P6249519139436488690

`filter[A367505(n), A135461(#)]`
-/

namespace A064829.P6249519139436488690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367505 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135461 (f1 j).toNat = 1) n)

end

end A064829.P6249519139436488690

/-! ## A064829.P9602266488293027354

`filter[A151800(n), A368816(#)]`
-/

namespace A064829.P9602266488293027354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368816 (f1 j).toNat = 1) n)

end

end A064829.P9602266488293027354

/-! ## A064829.P5279417253212791973

`filter[A367505(n), A252233(#)]`
-/

namespace A064829.P5279417253212791973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367505 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A252233 (f1 j).toNat = 1) n)

end

end A064829.P5279417253212791973

/-!
# A064830: a(n) = gcd(n, prime(n)^2 - 1).

The programs for A064830, the canonical program `A064830.P8635885439124146919` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064830 has offset 1).

The definition of A064830 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(n+1, A000040(n+1)²-1)` (program `A064830.P8635885439124146919`, by `A064830.P8635885439124146919.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A064830.P8635885439124146919

`gcd(n+1, A000040(n+1)²-1)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A064830

/-- `gcd(n+1, A000040(n+1)²-1)` -/
def P8635885439124146919.Spec : Prop :=
  ∀ n, (P8635885439124146919.a n : ℤ) = A064830 (n + 1)

theorem P8635885439124146919.correct : P8635885439124146919.Spec := by
  intro n
  simp only [A064830, Nat.add_sub_cancel]

end A064830

/-! ## A064830.P11422424698311653150

`gcd(1+n, A084920(n+1))`
-/

namespace A064830.P11422424698311653150
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 + n : ℤ) (A084920 (n + 1))

end

end A064830.P11422424698311653150

namespace A064830

/-- `gcd(1+n, A084920(n+1))` -/
def P11422424698311653150.Spec : Prop :=
  ∀ n, (P11422424698311653150.a n : ℤ) = A064830 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11422424698311653150.correct : P11422424698311653150.Spec := by
  intro n
  simp only [A064830, Nat.add_sub_cancel, A064830.P11422424698311653150.a, A064830.P8635885439124146919.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A084920, A084920.P13392903182497119137.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A064830

/-! ## A064830.P15177591001237938134

`gcd(n+1, A127917(n+1))`
-/

namespace A064830.P15177591001237938134
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A127917 (n + 1))

end

end A064830.P15177591001237938134

namespace A064830

/-- `gcd(n+1, A127917(n+1))` -/
def P15177591001237938134.Spec : Prop :=
  ∀ n, (P15177591001237938134.a n : ℤ) = A064830 (n + 1)

end A064830

/-! ## A064830.P10662193496842764225

`gcd(1-A106588(n+1), 2*n+1-n)`
-/

namespace A064830.P10662193496842764225
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 - A106588 (n + 1)) ((2 * n + 1 : ℤ) - (n : ℤ))

end

end A064830.P10662193496842764225

namespace A064830

/-- `gcd(1-A106588(n+1), 2*n+1-n)` -/
def P10662193496842764225.Spec : Prop :=
  ∀ n, (P10662193496842764225.a n : ℤ) = A064830 (n + 1)

end A064830

/-! ## A064830.P5417891855192574354

`gcd(A061019(n+1), A138402(n+1))`
-/

namespace A064830.P5417891855192574354
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A061019 (n + 1)) (A138402 (n + 1))

end

end A064830.P5417891855192574354

namespace A064830

/-- `gcd(A061019(n+1), A138402(n+1))` -/
def P5417891855192574354.Spec : Prop :=
  ∀ n, (P5417891855192574354.a n : ℤ) = A064830 (n + 1)

end A064830

/-! ## A064830.P5539804965858209801

`gcd(A119972(n+1), A138406(n+1))`
-/

namespace A064830.P5539804965858209801
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A119972 (n + 1)) (A138406 (n + 1))

end

end A064830.P5539804965858209801

namespace A064830

/-- `gcd(A119972(n+1), A138406(n+1))` -/
def P5539804965858209801.Spec : Prop :=
  ∀ n, (P5539804965858209801.a n : ℤ) = A064830 (n + 1)

end A064830

/-! ## A064830.P16456135852166702492

`gcd(A001248(n+1)-1, A008619(2*n))`
-/

namespace A064830.P16456135852166702492
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001248 (n + 1) - 1) (A008619 (2 * n))

end

end A064830.P16456135852166702492

namespace A064830

/-- `gcd(A001248(n+1)-1, A008619(2*n))` -/
def P16456135852166702492.Spec : Prop :=
  ∀ n, (P16456135852166702492.a n : ℤ) = A064830 (n + 1)

end A064830

/-! ## A064830.P1260357462179854316

`gcd(A001057(2*n+1), A062354(A000040(n+1)))`
-/

namespace A064830.P1260357462179854316
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001057 (2 * n + 1)) (A062354 (A000040 (n + 1)).toNat)

end

end A064830.P1260357462179854316

namespace A064830

/-- `gcd(A001057(2*n+1), A062354(A000040(n+1)))` -/
def P1260357462179854316.Spec : Prop :=
  ∀ n, (P1260357462179854316.a n : ℤ) = A064830 (n + 1)

end A064830

/-! ## A064830.P9995108341479777516

`gcd(A029578(2*(n+1)), A065430(A000040(n+1)))`
-/

namespace A064830.P9995108341479777516
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A029578 (2 * (n + 1))) (A065430 (A000040 (n + 1)).toNat)

end

end A064830.P9995108341479777516

namespace A064830

/-- `gcd(A029578(2*(n+1)), A065430(A000040(n+1)))` -/
def P9995108341479777516.Spec : Prop :=
  ∀ n, (P9995108341479777516.a n : ℤ) = A064830 (n + 1)

end A064830

/-!
# A064831: Partial sums of A001654, or sum of the areas of the first n Fibonacci rectangles.

The programs for A064831, the canonical program `A064831.P15565744250995574709` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064831 has offset 0).

The definition of A064831 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A064831.P17864927068562806807

`ogf(x/(1-3x+3x^3-x^4))`
-/

namespace A064831.P17864927068562806807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -3, 0, 3, -1] n

end

end A064831.P17864927068562806807

namespace A064831

/-- `ogf(x/(1-3x+3x^3-x^4))` -/
def P17864927068562806807.Spec : Prop :=
  ∀ n, P17864927068562806807.a n = A064831 n

/-- Found by the tactic `generating_function`. -/
theorem P17864927068562806807.correct : P17864927068562806807.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A064831, Nat.add_sub_cancel, A064831.P17864927068562806807.a, A064831.P15565744250995574709.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A064831

/-! ## A064831.P15565744250995574709

`3*a(n-1)-3*a(n-3)+a(n-4)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=9`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A064831

/-- `3*a(n-1)-3*a(n-3)+a(n-4)` -/
def P15565744250995574709.Spec : Prop :=
  ∀ n, P15565744250995574709.a n = A064831 n

theorem P15565744250995574709.correct : P15565744250995574709.Spec := by
  intro n
  simp only [A064831]

end A064831

/-! ## A064831.P5049589565444081129

`a(n-1)+A001654(n)` with `a(0)=0`
-/

namespace A064831.P5049589565444081129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + A001654 n

end

end A064831.P5049589565444081129

namespace A064831

/-- `a(n-1)+A001654(n)` -/
def P5049589565444081129.Spec : Prop :=
  ∀ n, P5049589565444081129.a n = A064831 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5049589565444081129.correct : P5049589565444081129.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A064831] [A064831.P5049589565444081129.a, A064831.P15565744250995574709.a] [A001654, A001654.P2587154079132953885.a]

end A064831

/-! ## A064831.P2461954479671996382

`A000045(n+1)²-1+n%2`
-/

namespace A064831.P2461954479671996382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) ^ 2 - 1 + ((n % 2 : ℕ) : ℤ)

end

end A064831.P2461954479671996382

namespace A064831

/-- `A000045(n+1)²-1+n%2` -/
def P2461954479671996382.Spec : Prop :=
  ∀ n, P2461954479671996382.a n = A064831 n

end A064831

/-! ## A064831.P10332171752930714170

`∑{#}[n, (n+1-#)*A000045(#)²]`
-/

namespace A064831.P10332171752930714170
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((n + 1 : ℤ) - (k : ℤ)) * A000045 k ^ 2

end

end A064831.P10332171752930714170

namespace A064831

/-- `∑{#}[n, (n+1-#)*A000045(#)²]` -/
def P10332171752930714170.Spec : Prop :=
  ∀ n, P10332171752930714170.a n = A064831 n

end A064831

/-! ## A064831.P16072812930057741182

`(A027941(n)+A001654(n))/2`
-/

namespace A064831.P16072812930057741182
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027941 n + A001654 n : ℚ) / 2

end

end A064831.P16072812930057741182

namespace A064831

/-- `(A027941(n)+A001654(n))/2` -/
def P16072812930057741182.Spec : Prop :=
  ∀ n, P16072812930057741182.a n = (A064831 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16072812930057741182.correct : P16072812930057741182.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A064831] [A064831.P16072812930057741182.a, A064831.P15565744250995574709.a] [A001654, A001654.P2587154079132953885.a, A027941, A027941.P8226647174057246379.a, A000045, A000045.P11838749114346432762.a]

end A064831

/-! ## A064831.P8765741302045424503

`A005248(n+1)/5-1/2-(-1)^n/10`
-/

namespace A064831.P8765741302045424503
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005248 (n + 1) : ℚ) / 5 - (1 : ℚ) / 2 - ((-1) ^ n : ℚ) / 10

end

end A064831.P8765741302045424503

namespace A064831

/-- `A005248(n+1)/5-1/2-(-1)^n/10` -/
def P8765741302045424503.Spec : Prop :=
  ∀ n, P8765741302045424503.a n = (A064831 n : ℚ)

end A064831

/-! ## A064831.P17378807214512481417

`∑[∑[round(ϕ^n/sqrt(5))²]]`
-/

namespace A064831.P17378807214512481417
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.goldenRatio ^ n / Real.sqrt (5 : ℝ)) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064831.P17378807214512481417

namespace A064831

/-- `∑[∑[round(ϕ^n/sqrt(5))²]]` -/
def P17378807214512481417.Spec : Prop :=
  ∀ n, P17378807214512481417.a n = A064831 n

end A064831

/-! ## A064831.P8270002657653853804

`∑[∑[∑[a(n-2)+a(n-1)]²]]` with `a(0)=0, a(1)=1, a(2)=0`
-/

namespace A064831.P8270002657653853804
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 0] fun n f3 =>
  f3 (n - 2) + f3 (n - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f3 j) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064831.P8270002657653853804

namespace A064831

/-- `∑[∑[∑[a(n-2)+a(n-1)]²]]` -/
def P8270002657653853804.Spec : Prop :=
  ∀ n, (P8270002657653853804.a n : ℤ) = A064831 n

end A064831

/-! ## A064831.P15093942003317850076

`n%2+3*a(n-1)-a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A064831.P15093942003317850076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  ((n % 2 : ℕ) : ℤ) + 3 * a (n - 1) - a (n - 2)

end

end A064831.P15093942003317850076

namespace A064831

/-- `n%2+3*a(n-1)-a(n-2)` -/
def P15093942003317850076.Spec : Prop :=
  ∀ n, P15093942003317850076.a n = A064831 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15093942003317850076.correct : P15093942003317850076.Spec := by
  sequence_tactic Tactics.keepers_merged [A064831] [A064831.P15093942003317850076.a, A064831.P15565744250995574709.a] []

end A064831

/-! ## A064831.P8687895097052565969

`round(ϕ*a(n-1))+round(ϕ^n/sqrt(5))²` with `a(0)=0`
-/

namespace A064831.P8687895097052565969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (a (n - 1) : ℝ)) + SequenceMachineLib.roundAway (Real.goldenRatio ^ n / Real.sqrt (5 : ℝ)) ^ 2

end

end A064831.P8687895097052565969

namespace A064831

/-- `round(ϕ*a(n-1))+round(ϕ^n/sqrt(5))²` -/
def P8687895097052565969.Spec : Prop :=
  ∀ n, P8687895097052565969.a n = A064831 n

end A064831

/-! ## A064831.P14679175399899535875

`(3-a(n-3)/a(n-2))*a(n-1)` with `a(0)=0, a(1)=1, a(2)=3`
-/

namespace A064831.P14679175399899535875
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1, 3] fun n a =>
  (3 - a (n - 3) / a (n - 2)) * a (n - 1)

end

end A064831.P14679175399899535875

namespace A064831

/-- `(3-a(n-3)/a(n-2))*a(n-1)` -/
def P14679175399899535875.Spec : Prop :=
  ∀ n, P14679175399899535875.a n = (A064831 n : ℚ)

end A064831

/-! ## A064831.P13273455496920395986

`∑[3*a(n-1)-a(n-2)]-a(n-1)` with `a(0)=0, a(1)=1`
-/

namespace A064831.P13273455496920395986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  3 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 1)

end

end A064831.P13273455496920395986

namespace A064831

/-- `∑[3*a(n-1)-a(n-2)]-a(n-1)` -/
def P13273455496920395986.Spec : Prop :=
  ∀ n, P13273455496920395986.a n = A064831 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13273455496920395986.correct : P13273455496920395986.Spec := by
  sequence_tactic Tactics.keepers_merged [A064831] [A064831.P13273455496920395986.f1, A064831.P13273455496920395986.a, A064831.P15565744250995574709.a] []

end A064831

/-! ## A064831.P13521600240451712610

`A166516(n+1)-1`
-/

namespace A064831.P13521600240451712610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166516 (n + 1) - 1

end

end A064831.P13521600240451712610

namespace A064831

/-- `A166516(n+1)-1` -/
def P13521600240451712610.Spec : Prop :=
  ∀ n, P13521600240451712610.a n = A064831 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13521600240451712610.correct : P13521600240451712610.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A064831] [A064831.P13521600240451712610.a, A064831.P15565744250995574709.a] [A166516, A166516.P17722900836852842197.a]

end A064831

/-! ## A064831.P12053557138879348768

`floor(A192873(n+1)/2)`
-/

namespace A064831.P12053557138879348768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A192873 (n + 1) : ℚ) / 2⌋

end

end A064831.P12053557138879348768

namespace A064831

/-- `floor(A192873(n+1)/2)` -/
def P12053557138879348768.Spec : Prop :=
  ∀ n, P12053557138879348768.a n = A064831 n

end A064831

/-! ## A064831.P8202853458756465573

`floor(A293411(2*n)/2)`
-/

namespace A064831.P8202853458756465573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A293411 (2 * n) : ℚ) / 2⌋

end

end A064831.P8202853458756465573

namespace A064831

/-- `floor(A293411(2*n)/2)` -/
def P8202853458756465573.Spec : Prop :=
  ∀ n, P8202853458756465573.a n = A064831 n

end A064831

/-! ## A064831.P17578711470239920057

`∑[A079472(n+1)]/2`
-/

namespace A064831.P17578711470239920057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079472 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A064831.P17578711470239920057

namespace A064831

/-- `∑[A079472(n+1)]/2` -/
def P17578711470239920057.Spec : Prop :=
  ∀ n, P17578711470239920057.a n = (A064831 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17578711470239920057.correct : P17578711470239920057.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A064831] [A064831.P17578711470239920057.f1, A064831.P17578711470239920057.a, A064831.P15565744250995574709.a] [A079472, A079472.P15749559243718195313.a, A001654, A001654.P2587154079132953885.a]

end A064831

/-! ## A064831.P14831203919789694388

`A005313(n+1)-(n+1)`
-/

namespace A064831.P14831203919789694388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005313 (n + 1) - (n + 1 : ℤ)

end

end A064831.P14831203919789694388

namespace A064831

/-- `A005313(n+1)-(n+1)` -/
def P14831203919789694388.Spec : Prop :=
  ∀ n, P14831203919789694388.a n = A064831 n

/-- Found by the tactic `unfold_references`. -/
theorem P14831203919789694388.correct : P14831203919789694388.Spec := by
  intro n
  simp only [A064831, Nat.add_sub_cancel, A064831.P14831203919789694388.a, A064831.P15565744250995574709.a, A005313, A005313.P16755224305230439102.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A064831

/-! ## A064831.P8867134313126182651

`floor((A000045(n+2)/ϕ)²)`
-/

namespace A064831.P8867134313126182651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((A000045 (n + 2) : ℝ) / Real.goldenRatio) ^ 2⌋

end

end A064831.P8867134313126182651

namespace A064831

/-- `floor((A000045(n+2)/ϕ)²)` -/
def P8867134313126182651.Spec : Prop :=
  ∀ n, P8867134313126182651.a n = A064831 n

end A064831

/-!
# A064832: Record numbers in A064791.

The programs for A064832, there is no canonical definition to state claims against.
-/

/-! ## A064832.P17644772903732888878

`record[A064791(1+n)]`
-/

namespace A064832.P17644772903732888878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064791 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A064832.P17644772903732888878

/-! ## A064832.P14236824649873930039

`A064791(A064833(n+1))`
-/

namespace A064832.P14236824649873930039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064791 (A064833 (n + 1)).toNat

end

end A064832.P14236824649873930039

/-! ## A064832.P5831845798932100242

`record[ratio[A064791(A152271(n))]]`
-/

namespace A064832.P5831845798932100242
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064791 (A152271 n).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A064832.P5831845798932100242

/-!
# A064834: If n (in base 10) is d_1 d_2 ... d_k then a(n) = Sum_{i = 1..[k/2] } |d_i - d_{k-i+1}|.

The programs for A064834, there is no canonical definition to state claims against.
-/

/-! ## A064834.P7490060677875120768

`∑{digits}[A338827(n), #/2]`
-/

namespace A064834.P7490060677875120768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338827 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => (x : ℚ) / 2).sum

end

end A064834.P7490060677875120768

/-! ## A064834.P12629800110969078836

`∑{digits}[n-A265558(n), #]`
-/

namespace A064834.P12629800110969078836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A265558 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A064834.P12629800110969078836

/-! ## A064834.P13485916723972470186

`A007953(A265558(n)-n)`
-/

namespace A064834.P13485916723972470186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (A265558 n - (n : ℤ)).toNat

end

end A064834.P13485916723972470186

/-! ## A064834.P9175497594884836202

`A142150(∑{digits}[A338827(n), #])`
-/

namespace A064834.P9175497594884836202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338827 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A064834.P9175497594884836202

/-! ## A064834.P17958625364573922526

`A004526(A007953(A338827(n)))`
-/

namespace A064834.P17958625364573922526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A007953 (A338827 n).toNat).toNat

end

end A064834.P17958625364573922526

/-! ## A064834.P3409956374916150027

`abs(A076313(A073729(A233583(n+1))))`
-/

namespace A064834.P3409956374916150027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A076313 (A073729 (A233583 (n + 1)).toNat).toNat|

end

end A064834.P3409956374916150027

/-! ## A064834.P3289887858014167804

`A040163(A258851(p?[A060681(n+1)]))`
-/

namespace A064834.P3289887858014167804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060681 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040163 (A258851 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat).toNat

end

end A064834.P3289887858014167804

/-! ## A064834.P669768721863843355

`A040163(A002260((n²+n)%∑[n+1]+1)+1)`
-/

namespace A064834.P669768721863843355
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040163 (A002260 ((n ^ 2 + n) % (∑ j ∈ Finset.range (n + 1), f1 j) + 1) + 1).toNat

end

end A064834.P669768721863843355

/-! ## A064834.P11778464827141685564

`A040163(A002024(∑[n-2]+6)+1)`
-/

namespace A064834.P11778464827141685564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040163 (A002024 (∑ j ∈ Finset.range (n + 1), f1 j + 6).toNat + 1).toNat

end

end A064834.P11778464827141685564

/-! ## A064834.P13920088070939490147

`A241494(n*A377191(n))`
-/

namespace A064834.P13920088070939490147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241494 ((n : ℤ) * A377191 n).toNat

end

end A064834.P13920088070939490147

/-!
# A064835: If n mod 2 = 0 then a(n) = n^4/4 - 2*n^2 + 3*n; otherwise, a(n) = n^4/4 - 2*n^2 + 3*n - 5/4.

The programs for A064835, the canonical program `A064835.P551224385011782999` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064835 has offset 0).

The definition of A064835 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A064835.P15347044172232542423

`ogf((2x^2+2x^3+14x^4-6x^5)/(1-4x+5x^2-5x^4+4x^5-x^6))`
-/

namespace A064835.P15347044172232542423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, 2, 14, -6] [1, -4, 5, 0, -5, 4, -1] n

end

end A064835.P15347044172232542423

namespace A064835

/-- `ogf((2x^2+2x^3+14x^4-6x^5)/(1-4x+5x^2-5x^4+4x^5-x^6))` -/
def P15347044172232542423.Spec : Prop :=
  ∀ n, P15347044172232542423.a n = A064835 n

/-- Found by the tactic `generating_function`. -/
theorem P15347044172232542423.correct : P15347044172232542423.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A064835, Nat.add_sub_cancel, A064835.P15347044172232542423.a, A064835.P551224385011782999.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A064835

/-! ## A064835.P551224385011782999

`4*a(n-1)-5*a(n-2)+5*a(n-4)-4*a(n-5)+a(n-6)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=10, a(4)=44, a(5)=120`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A064835

/-- `4*a(n-1)-5*a(n-2)+5*a(n-4)-4*a(n-5)+a(n-6)` -/
def P551224385011782999.Spec : Prop :=
  ∀ n, P551224385011782999.a n = A064835 n

theorem P551224385011782999.correct : P551224385011782999.Spec := by
  intro n
  simp only [A064835]

end A064835

/-! ## A064835.P2918611528171318267

`2*A064836(n)`
-/

namespace A064835.P2918611528171318267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A064836 n

end

end A064835.P2918611528171318267

namespace A064835

/-- `2*A064836(n)` -/
def P2918611528171318267.Spec : Prop :=
  ∀ n, P2918611528171318267.a n = A064835 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2918611528171318267.correct : P2918611528171318267.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A064835] [A064835.P2918611528171318267.a, A064835.P551224385011782999.a] [A064836, A064836.P2088680589926010089.a]

end A064835

/-! ## A064835.P14729223459669920743

`A064836(n-char[1])+A064836(n)`
-/

namespace A064835.P14729223459669920743
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064836 (n - (if ∃ j, f1 j = n then 1 else 0)) + A064836 n

end

end A064835.P14729223459669920743

namespace A064835

/-- `A064836(n-char[1])+A064836(n)` -/
def P14729223459669920743.Spec : Prop :=
  ∀ n, P14729223459669920743.a n = A064835 n

end A064835

/-! ## A064835.P17346838825774693365

`A064836(n)+A064836(n)%A056114(n)`
-/

namespace A064835.P17346838825774693365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064836 n + Int.tmod (A064836 n) (A056114 n)

end

end A064835.P17346838825774693365

namespace A064835

/-- `A064836(n)+A064836(n)%A056114(n)` -/
def P17346838825774693365.Spec : Prop :=
  ∀ n, P17346838825774693365.a n = A064835 n

end A064835

/-! ## A064835.P12623575849071510602

`2*(A212714(n)-A011848(A004273(n)))`
-/

namespace A064835.P12623575849071510602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A212714 n - A011848 (A004273 n).toNat)

end

end A064835.P12623575849071510602

namespace A064835

/-- `2*(A212714(n)-A011848(A004273(n)))` -/
def P12623575849071510602.Spec : Prop :=
  ∀ n, P12623575849071510602.a n = A064835 n

end A064835

/-!
# A064836: a(n) = A064835(n)/2.

The programs for A064836, the canonical program `A064836.P2088680589926010089` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064836 has offset 0).

The definition of A064836 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A064836.P2088680589926010089

`ogf((x^2+x^3+7x^4-3x^5)/(1-4x+5x^2-5x^4+4x^5-x^6))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A064836

/-- `ogf((x^2+x^3+7x^4-3x^5)/(1-4x+5x^2-5x^4+4x^5-x^6))` -/
def P2088680589926010089.Spec : Prop :=
  ∀ n, P2088680589926010089.a n = A064836 n

theorem P2088680589926010089.correct : P2088680589926010089.Spec := by
  intro n
  simp only [A064836]

end A064836

/-! ## A064836.P12935499272681872198

`A064835(n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A064836.P12935499272681872198
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064835 n : ℚ) / 2

end

end A064836.P12935499272681872198

namespace A064836

/-- `A064835(n)/2` -/
def P12935499272681872198.Spec : Prop :=
  ∀ n, P12935499272681872198.a n = (A064836 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P12935499272681872198.correct : P12935499272681872198.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A064836, Nat.add_sub_cancel, A064836.P12935499272681872198.a, A064836.P2088680589926010089.a, A064835, A064835.P551224385011782999.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 1, 1, 7, -3] [1, -4, 5, 0, -5, 4, -1] [1] [1, -4, 5, 0, -5, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A064836

/-! ## A064836.P14987371332853302438

`a(n-2)+A177058(n)+2` with `a(0)=0, a(1)=0`
-/

namespace A064836.P14987371332853302438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  a (n - 2) + (A177058 n + 2)

end

end A064836.P14987371332853302438

namespace A064836

/-- `a(n-2)+A177058(n)+2` -/
def P14987371332853302438.Spec : Prop :=
  ∀ n, P14987371332853302438.a n = A064836 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14987371332853302438.correct : P14987371332853302438.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A064836] [A064836.P14987371332853302438.a, A064836.P2088680589926010089.a] [A177058, A177058.P1386879316244507660.a]

end A064836

/-! ## A064836.P16505834499195738437

`A032766(n)+A212714(n)-n²`
-/

namespace A064836.P16505834499195738437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n + (A212714 n - (n ^ 2 : ℤ))

end

end A064836.P16505834499195738437

namespace A064836

/-- `A032766(n)+A212714(n)-n²` -/
def P16505834499195738437.Spec : Prop :=
  ∀ n, P16505834499195738437.a n = A064836 n

end A064836

/-! ## A064836.P3020259829142954772

`A008619(n)+A212714(n)-A002061(n)`
-/

namespace A064836.P3020259829142954772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n + (A212714 n - A002061 n)

end

end A064836.P3020259829142954772

namespace A064836

/-- `A008619(n)+A212714(n)-A002061(n)` -/
def P3020259829142954772.Spec : Prop :=
  ∀ n, P3020259829142954772.a n = A064836 n

end A064836

/-! ## A064836.P18123766688122082200

`A212714(n)-A011848(A004273(n))`
-/

namespace A064836.P18123766688122082200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212714 n - A011848 (A004273 n).toNat

end

end A064836.P18123766688122082200

namespace A064836

/-- `A212714(n)-A011848(A004273(n))` -/
def P18123766688122082200.Spec : Prop :=
  ∀ n, P18123766688122082200.a n = A064836 n

end A064836

/-!
# A064837: a(n) = (6*n^4 + 30*n^3 - 20*n^2 + 14)*n/30 + (n mod 2).

The programs for A064837, the canonical program `A064837.P15958587566474408411` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064837 has offset 0).

The definition of A064837 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A064837.P4829238700684814457

`ogf((2x+8x^2+42x^3+2x^4-4x^5-2x^6)/(1-5x+9x^2-5x^3-5x^4+9x^5-5x^6+x^7))`
-/

namespace A064837.P4829238700684814457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 8, 42, 2, -4, -2] [1, -5, 9, -5, -5, 9, -5, 1] n

end

end A064837.P4829238700684814457

namespace A064837

/-- `ogf((2x+8x^2+42x^3+2x^4-4x^5-2x^6)/(1-5x+9x^2-5x^3-5x^4+9x^5-5x^6+x^7))` -/
def P4829238700684814457.Spec : Prop :=
  ∀ n, P4829238700684814457.a n = A064837 n

end A064837

/-! ## A064837.P15958587566474408411

`(6*n^4+30*n^3-20*n²+14)*n/30+n%2`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A064837

/-- `(6*n^4+30*n^3-20*n²+14)*n/30+n%2` -/
def P15958587566474408411.Spec : Prop :=
  ∀ n, P15958587566474408411.a n = (A064837 n : ℚ)

end A064837

/-! ## A064837.P15026940491350859406

`2*A064838(n)`
-/

namespace A064837.P15026940491350859406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A064838 n

end

end A064837.P15026940491350859406

namespace A064837

/-- `2*A064838(n)` -/
def P15026940491350859406.Spec : Prop :=
  ∀ n, P15026940491350859406.a n = A064837 n

end A064837

/-! ## A064837.P71879107507798357

`A064838(or(n, char[1]))+A064838(n)`
-/

namespace A064837.P71879107507798357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064838 (Nat.lor n (if ∃ j, f1 j = n then 1 else 0)) + A064838 n

end

end A064837.P71879107507798357

namespace A064837

/-- `A064838(or(n, char[1]))+A064838(n)` -/
def P71879107507798357.Spec : Prop :=
  ∀ n, P71879107507798357.a n = A064837 n

end A064837

/-! ## A064837.P9990479690033413394

`A064838(A005843(n)/2)+A064838(n)`
-/

namespace A064837.P9990479690033413394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064838 (SequenceMachineLib.roundAway ((A005843 n : ℚ) / 2)).toNat + A064838 n

end

end A064837.P9990479690033413394

namespace A064837

/-- `A064838(A005843(n)/2)+A064838(n)` -/
def P9990479690033413394.Spec : Prop :=
  ∀ n, P9990479690033413394.a n = A064837 n

end A064837

/-! ## A064837.P7728793092284516072

`A064838(A005843(n)-n)+A064838(n)`
-/

namespace A064837.P7728793092284516072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064838 (A005843 n - (n : ℤ)).toNat + A064838 n

end

end A064837.P7728793092284516072

namespace A064837

/-- `A064838(A005843(n)-n)+A064838(n)` -/
def P7728793092284516072.Spec : Prop :=
  ∀ n, P7728793092284516072.a n = A064837 n

end A064837

/-! ## A064837.P7966502699522735921

`A064838(n)+A064838(n%A010010(n))`
-/

namespace A064837.P7966502699522735921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064838 n + A064838 (Int.tmod (n : ℤ) (A010010 n)).toNat

end

end A064837.P7966502699522735921

namespace A064837

/-- `A064838(n)+A064838(n%A010010(n))` -/
def P7966502699522735921.Spec : Prop :=
  ∀ n, P7966502699522735921.a n = A064837 n

end A064837

/-!
# A064838: a(n) = A064837(n)/2.

The programs for A064838, the canonical program `A064838.P8528437837125848175` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064838 has offset 0).

The definition of A064838 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A064838.P8427609433502070368

`ogf((x+4x^2+21x^3+x^4-2x^5-x^6)/(1-5x+9x^2-5x^3-5x^4+9x^5-5x^6+x^7))`
-/

namespace A064838.P8427609433502070368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 4, 21, 1, -2, -1] [1, -5, 9, -5, -5, 9, -5, 1] n

end

end A064838.P8427609433502070368

namespace A064838

/-- `ogf((x+4x^2+21x^3+x^4-2x^5-x^6)/(1-5x+9x^2-5x^3-5x^4+9x^5-5x^6+x^7))` -/
def P8427609433502070368.Spec : Prop :=
  ∀ n, P8427609433502070368.a n = A064838 n

end A064838

/-! ## A064838.P4873729429302158049

`((6*n^4+30*n^3-20*n²+14)*n/30+n%2)/2`
-/

namespace A064838.P4873729429302158049
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((((6 * n ^ 4 + 30 * n ^ 3 : ℤ) - (20 * n ^ 2 : ℤ) + 14) * (n : ℤ) : ℚ) / 30 + ((n % 2 : ℕ) : ℚ)) / 2

end

end A064838.P4873729429302158049

namespace A064838

/-- `((6*n^4+30*n^3-20*n²+14)*n/30+n%2)/2` -/
def P4873729429302158049.Spec : Prop :=
  ∀ n, P4873729429302158049.a n = (A064838 n : ℚ)

end A064838

/-! ## A064838.P8528437837125848175

`A064837(n)/2`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A064838

/-- `A064837(n)/2` -/
def P8528437837125848175.Spec : Prop :=
  ∀ n, P8528437837125848175.a n = (A064838 n : ℚ)

end A064838

/-! ## A064838.P4541720942911205063

`∑[2*(∑[n]²-n²)+n]-floor(n^3/2)`
-/

namespace A064838.P4541720942911205063
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((((∑ j ∈ Finset.range (n + 1), f2 j) ^ 2 : ℕ) : ℤ) - (n ^ 2 : ℤ)) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ⌊(n ^ 3 : ℚ) / 2⌋

end

end A064838.P4541720942911205063

namespace A064838

/-- `∑[2*(∑[n]²-n²)+n]-floor(n^3/2)` -/
def P4541720942911205063.Spec : Prop :=
  ∀ n, P4541720942911205063.a n = A064838 n

end A064838

/-! ## A064838.P12947605522823570141

`A273943(A064837(n))`
-/

namespace A064838.P12947605522823570141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A064837 n).toNat

end

end A064838.P12947605522823570141

namespace A064838

/-- `A273943(A064837(n))` -/
def P12947605522823570141.Spec : Prop :=
  ∀ n, P12947605522823570141.a n = A064838 n

end A064838

/-!
# A064839: List the natural numbers starting a new row only with each new least prime signature (A025487). a(n) is the column position associated with n.

The programs for A064839, there is no canonical definition to state claims against.
-/

/-! ## A064839.P11054238610364135146

`A326439(n+1)/A325365(n+1)`
-/

namespace A064839.P11054238610364135146
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A326439 (n + 1) : ℚ) / (A325365 (n + 1) : ℚ)

end

end A064839.P11054238610364135146

/-! ## A064839.P6189706965376632574

`floor(∑[A325263(n+1)]/A325263(n+1))`
-/

namespace A064839.P6189706965376632574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325263 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A325263 (n + 1) : ℚ)⌋

end

end A064839.P6189706965376632574

/-! ## A064839.P387673781029079129

`A001511(gcd(A069281(n+1), A372134(n+1)))`
-/

namespace A064839.P387673781029079129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (Int.gcd (A069281 (n + 1)) (A372134 (n + 1)))

end

end A064839.P387673781029079129

/-! ## A064839.P8090305777229483761

`A326438(n)/A325263(n+1)`
-/

namespace A064839.P8090305777229483761
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A326438 n : ℚ) / (A325263 (n + 1) : ℚ)

end

end A064839.P8090305777229483761

/-! ## A064839.P8778455983015237912

`A326438(n)/Δ[A326438(n)]`
-/

namespace A064839.P8778455983015237912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326438 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A326438 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A064839.P8778455983015237912

/-!
# A064840: a(n) = tau(n)*sigma(n).

The programs for A064840, the canonical program `A064840.P1031066778155785146` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064840 has offset 1).

The definition of A064840 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000005(n+1)*A000203(n+1)` (program `A064840.P1031066778155785146`, by `A064840.P1031066778155785146.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A064840.P1031066778155785146

`A000005(n+1)*A000203(n+1)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A064840

/-- `A000005(n+1)*A000203(n+1)` -/
def P1031066778155785146.Spec : Prop :=
  ∀ n, P1031066778155785146.a n = A064840 (n + 1)

theorem P1031066778155785146.correct : P1031066778155785146.Spec := by
  intro n
  simp only [A064840, Nat.add_sub_cancel]

end A064840

/-! ## A064840.P9951464707142976250

`∑{d}[n+1, #]*∏{e}[n+1, #+1]`
-/

namespace A064840.P9951464707142976250
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), d) * (∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1))

end

end A064840.P9951464707142976250

namespace A064840

/-- `∑{d}[n+1, #]*∏{e}[n+1, #+1]` -/
def P9951464707142976250.Spec : Prop :=
  ∀ n, (P9951464707142976250.a n : ℤ) = A064840 (n + 1)

end A064840

/-! ## A064840.P9641121528093676563

`∑{d}[n+1, #]*∑{d}[n+1, gcd(n, #)]`
-/

namespace A064840.P9641121528093676563
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), d) * (∑ d ∈ Nat.divisors (f2 n), Nat.gcd n d)

end

end A064840.P9641121528093676563

namespace A064840

/-- `∑{d}[n+1, #]*∑{d}[n+1, gcd(n, #)]` -/
def P9641121528093676563.Spec : Prop :=
  ∀ n, (P9641121528093676563.a n : ℤ) = A064840 (n + 1)

end A064840

/-! ## A064840.P1895839707043077074

`Δ[A006218(n)]*∑{d}[n+1, #]`
-/

namespace A064840.P1895839707043077074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * ((∑ d ∈ Nat.divisors (f2 n), d : ℕ) : ℤ)

end

end A064840.P1895839707043077074

namespace A064840

/-- `Δ[A006218(n)]*∑{d}[n+1, #]` -/
def P1895839707043077074.Spec : Prop :=
  ∀ n, P1895839707043077074.a n = A064840 (n + 1)

end A064840

/-! ## A064840.P17023556418856434047

`∑{d}[1+n, #*A000005(n+1)]`
-/

namespace A064840.P17023556418856434047
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A000005 (n + 1)

end

end A064840.P17023556418856434047

namespace A064840

/-- `∑{d}[1+n, #*A000005(n+1)]` -/
def P17023556418856434047.Spec : Prop :=
  ∀ n, P17023556418856434047.a n = A064840 (n + 1)

end A064840

/-! ## A064840.P1203806949011274601

`∑{d}[n+1, A000203(lcm(#, n+1))]`
-/

namespace A064840.P1203806949011274601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000203 (Nat.lcm d (n + 1))

end

end A064840.P1203806949011274601

namespace A064840

/-- `∑{d}[n+1, A000203(lcm(#, n+1))]` -/
def P1203806949011274601.Spec : Prop :=
  ∀ n, P1203806949011274601.a n = A064840 (n + 1)

end A064840

/-! ## A064840.P6613760685553347823

`∑{d}[n+1, #*A328485((n+1)/#)]`
-/

namespace A064840.P6613760685553347823
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A328485 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A064840.P6613760685553347823

namespace A064840

/-- `∑{d}[n+1, #*A328485((n+1)/#)]` -/
def P6613760685553347823.Spec : Prop :=
  ∀ n, P6613760685553347823.a n = A064840 (n + 1)

end A064840

/-! ## A064840.P6044687431492046307

`Δ[A006218(n)]*Δ[A160664(n)]`
-/

namespace A064840.P6044687431492046307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * (f2 (n + 1) - f2 n)

end

end A064840.P6044687431492046307

namespace A064840

/-- `Δ[A006218(n)]*Δ[A160664(n)]` -/
def P6044687431492046307.Spec : Prop :=
  ∀ n, P6044687431492046307.a n = A064840 (n + 1)

end A064840

/-! ## A064840.P2771455419030554933

`A000203(n+1)*Δ[A006218(n)]`
-/

namespace A064840.P2771455419030554933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) * (f1 (n + 1) - f1 n)

end

end A064840.P2771455419030554933

namespace A064840

/-- `A000203(n+1)*Δ[A006218(n)]` -/
def P2771455419030554933.Spec : Prop :=
  ∀ n, P2771455419030554933.a n = A064840 (n + 1)

end A064840

/-! ## A064840.P3313759572191584611

`A000203(n+1)*Δ[A054519(n)]`
-/

namespace A064840.P3313759572191584611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) * (f1 (n + 1) - f1 n)

end

end A064840.P3313759572191584611

namespace A064840

/-- `A000203(n+1)*Δ[A054519(n)]` -/
def P3313759572191584611.Spec : Prop :=
  ∀ n, P3313759572191584611.a n = A064840 (n + 1)

end A064840

/-! ## A064840.P5915433129032530450

`A000005(n+1)*Δ[A160664(n)]`
-/

namespace A064840.P5915433129032530450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) * (f1 (n + 1) - f1 n)

end

end A064840.P5915433129032530450

namespace A064840

/-- `A000005(n+1)*Δ[A160664(n)]` -/
def P5915433129032530450.Spec : Prop :=
  ∀ n, P5915433129032530450.a n = A064840 (n + 1)

end A064840

/-! ## A064840.P16237526303760046921

`A064946(n+1)+A064945(n+1)`
-/

namespace A064840.P16237526303760046921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064946 (n + 1) + A064945 (n + 1)

end

end A064840.P16237526303760046921

namespace A064840

/-- `A064946(n+1)+A064945(n+1)` -/
def P16237526303760046921.Spec : Prop :=
  ∀ n, P16237526303760046921.a n = A064840 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16237526303760046921.correct : P16237526303760046921.Spec := by
  intro n
  simp only [A064840, Nat.add_sub_cancel, A064840.P16237526303760046921.a, A064840.P1031066778155785146.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A064945, A064945.P3931464389855015179.a, A064946, A064946.P6730609456285070881.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A064944, A064944.P11551017780443205889.a, A337360, A337360.P11696731240538320852.a, A051731, A051731.P11318043630102858095.a, A064948, A064948.P5908302656310067070.f1, A064948.P5908302656310067070.a, A000007, A000007.P6599383543502402472.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A048158, A048158.P1757030368331788429.a, A117003, A117003.P17752190121858811071.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A064840

/-! ## A064840.P6808138110943987091

`A064947(n+1)+A064944(n+1)`
-/

namespace A064840.P6808138110943987091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064947 (n + 1) + A064944 (n + 1)

end

end A064840.P6808138110943987091

namespace A064840

/-- `A064947(n+1)+A064944(n+1)` -/
def P6808138110943987091.Spec : Prop :=
  ∀ n, P6808138110943987091.a n = A064840 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6808138110943987091.correct : P6808138110943987091.Spec := by
  intro n
  simp only [A064840, Nat.add_sub_cancel, A064840.P6808138110943987091.a, A064840.P1031066778155785146.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A064944, A064944.P11551017780443205889.a, A064947, A064947.P10567240674612465485.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A064945, A064945.P3931464389855015179.a, A064948, A064948.P5908302656310067070.f1, A064948.P5908302656310067070.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A051731, A051731.P11318043630102858095.a, A117003, A117003.P17752190121858811071.a, A337360, A337360.P11696731240538320852.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, A079667, A079667.P14511190976572101937.a, A254503, A254503.P16877197465467938331.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A064840

/-! ## A064840.P16783360370915551610

`A337297(n+1)+A000203(n+1)`
-/

namespace A064840.P16783360370915551610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337297 (n + 1) + A000203 (n + 1)

end

end A064840.P16783360370915551610

namespace A064840

/-- `A337297(n+1)+A000203(n+1)` -/
def P16783360370915551610.Spec : Prop :=
  ∀ n, P16783360370915551610.a n = A064840 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16783360370915551610.correct : P16783360370915551610.Spec := by
  intro n
  simp only [A064840, Nat.add_sub_cancel, A064840.P16783360370915551610.a, A064840.P1031066778155785146.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A337297, A337297.P1022103926684106451.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A064840

/-! ## A064840.P16193460937596505215

`A343824(n+1)+A038040(n+1)`
-/

namespace A064840.P16193460937596505215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343824 (n + 1) + A038040 (n + 1)

end

end A064840.P16193460937596505215

namespace A064840

/-- `A343824(n+1)+A038040(n+1)` -/
def P16193460937596505215.Spec : Prop :=
  ∀ n, P16193460937596505215.a n = A064840 (n + 1)

end A064840

/-! ## A064840.P955409712614428567

`A337360(n+1)-A000203(n+1)`
-/

namespace A064840.P955409712614428567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337360 (n + 1) - A000203 (n + 1)

end

end A064840.P955409712614428567

namespace A064840

/-- `A337360(n+1)-A000203(n+1)` -/
def P955409712614428567.Spec : Prop :=
  ∀ n, P955409712614428567.a n = A064840 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P955409712614428567.correct : P955409712614428567.Spec := by
  intro n
  simp only [A064840, Nat.add_sub_cancel, A064840.P955409712614428567.a, A064840.P1031066778155785146.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A337360, A337360.P11696731240538320852.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A064840

/-! ## A064840.P14293710810766037472

`A009205(n+1)*A009278(n+1)`
-/

namespace A064840.P14293710810766037472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009205 (n + 1) * A009278 (n + 1)

end

end A064840.P14293710810766037472

namespace A064840

/-- `A009205(n+1)*A009278(n+1)` -/
def P14293710810766037472.Spec : Prop :=
  ∀ n, P14293710810766037472.a n = A064840 (n + 1)

end A064840

/-! ## A064840.P7807375853180658754

`A001511(n+1)*A309153(n+1)`
-/

namespace A064840.P7807375853180658754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (n + 1) * A309153 (n + 1)

end

end A064840.P7807375853180658754

namespace A064840

/-- `A001511(n+1)*A309153(n+1)` -/
def P7807375853180658754.Spec : Prop :=
  ∀ n, P7807375853180658754.a n = A064840 (n + 1)

end A064840

/-! ## A064840.P8705571202841681714

`A001227(n+1)*A394790(n+1)`
-/

namespace A064840.P8705571202841681714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (n + 1) * A394790 (n + 1)

end

end A064840.P8705571202841681714

namespace A064840

/-- `A001227(n+1)*A394790(n+1)` -/
def P8705571202841681714.Spec : Prop :=
  ∀ n, P8705571202841681714.a n = A064840 (n + 1)

end A064840

/-! ## A064840.P12971975124837093335

`A017665(n+1)*A388270(n+1)`
-/

namespace A064840.P12971975124837093335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017665 (n + 1) * A388270 (n + 1)

end

end A064840.P12971975124837093335

namespace A064840

/-- `A017665(n+1)*A388270(n+1)` -/
def P12971975124837093335.Spec : Prop :=
  ∀ n, P12971975124837093335.a n = A064840 (n + 1)

end A064840

/-!
# A064841: Working in base 2, replace n with the concatenation of its prime divisors in increasing order.

The programs for A064841, there is no canonical definition to state claims against.
-/

/-! ## A064841.P16879374048770426003

`A007088(A048985(1+n))`
-/

namespace A064841.P16879374048770426003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A048985 (1 + n)).toNat

end

end A064841.P16879374048770426003

/-! ## A064841.P5695473120840505429

`A185544(2*A048985(1+n))`
-/

namespace A064841.P5695473120840505429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A048985 (1 + n)).toNat

end

end A064841.P5695473120840505429

/-!
# A064842: Maximal value of Sum_{i=1..n} (p(i) - p(i+1))^2, where p(n+1) = p(1), as p ranges over all permutations of {1, 2, ..., n}.

The programs for A064842, the canonical program `A064842.P2116390271037652079` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064842 has offset 1).

The definition of A064842 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A064842.P2116390271037652079

`ogf((2x+4x^3-2x^4)/(1-3x+2x^2+2x^3-3x^4+x^5))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A064842

/-- `ogf((2x+4x^3-2x^4)/(1-3x+2x^2+2x^3-3x^4+x^5))` -/
def P2116390271037652079.Spec : Prop :=
  ∀ n, P2116390271037652079.a n = A064842 (n + 1)

theorem P2116390271037652079.correct : P2116390271037652079.Spec := by
  intro n
  simp only [A064842, Nat.add_sub_cancel]

end A064842

/-! ## A064842.P6641733526798544504

`(2*(n+1)^3-8*(n+1)+3*(-1)^(n+1)+9)/6`
-/

namespace A064842.P6641733526798544504
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * (n + 1) ^ 3 : ℤ) - (8 * (n + 1) : ℤ) + 3 * (-1) ^ (n + 1) + 9 : ℚ) / 6

end

end A064842.P6641733526798544504

namespace A064842

/-- `(2*(n+1)^3-8*(n+1)+3*(-1)^(n+1)+9)/6` -/
def P6641733526798544504.Spec : Prop :=
  ∀ n, P6641733526798544504.a n = (A064842 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6641733526798544504.correct : P6641733526798544504.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A064842, Nat.add_sub_cancel, A064842.P6641733526798544504.a, A064842.P2116390271037652079.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A064842

/-! ## A064842.P14482282685353711943

`2*A064843(n+1)`
-/

namespace A064842.P14482282685353711943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A064843 (n + 1)

end

end A064842.P14482282685353711943

namespace A064842

/-- `2*A064843(n+1)` -/
def P14482282685353711943.Spec : Prop :=
  ∀ n, P14482282685353711943.a n = A064842 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P14482282685353711943.correct : P14482282685353711943.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A064842, Nat.add_sub_cancel, A064842.P14482282685353711943.a, A064842.P2116390271037652079.a, A064843, A064843.P1542976873437180701.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 2, 0, 4, -2] [1, -3, 2, 2, -3, 1] [1] [1, -3, 2, 2, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 0, 2, -1] [1, -3, 2, 2, -3, 1] [1] [1, -3, 2, 2, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A064842

/-! ## A064842.P15426215918532976831

`2*(1-∑[∑[xor(1, -n)]])`
-/

namespace A064842.P15426215918532976831
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (-(n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (1 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A064842.P15426215918532976831

namespace A064842

/-- `2*(1-∑[∑[xor(1, -n)]])` -/
def P15426215918532976831.Spec : Prop :=
  ∀ n, P15426215918532976831.a n = A064842 (n + 1)

end A064842

/-! ## A064842.P10668363951061688555

`∑[xor(1, abs(1-n))+n²]`
-/

namespace A064842.P10668363951061688555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 |1 - (n : ℤ)| + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064842.P10668363951061688555

namespace A064842

/-- `∑[xor(1, abs(1-n))+n²]` -/
def P10668363951061688555.Spec : Prop :=
  ∀ n, P10668363951061688555.a n = A064842 (n + 1)

end A064842

/-! ## A064842.P10590893095795747691

`∑[∑[2*n]]-and(n, -2)`
-/

namespace A064842.P10590893095795747691
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - Int.land (n : ℤ) (-2)

end

end A064842.P10590893095795747691

namespace A064842

/-- `∑[∑[2*n]]-and(n, -2)` -/
def P10590893095795747691.Spec : Prop :=
  ∀ n, P10590893095795747691.a n = A064842 (n + 1)

end A064842

/-! ## A064842.P3528554649377598815

`∑[record[xor(1, n²)-(n+1)]]`
-/

namespace A064842.P3528554649377598815
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 (n ^ 2) : ℤ) - (n + 1 : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064842.P3528554649377598815

namespace A064842

/-- `∑[record[xor(1, n²)-(n+1)]]` -/
def P3528554649377598815.Spec : Prop :=
  ∀ n, P3528554649377598815.a n = A064842 (n + 1)

end A064842

/-! ## A064842.P9886815359140234050

`∑[∑[2*n]]-or(1, n)+1`
-/

namespace A064842.P9886815359140234050
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (Nat.lor 1 n : ℤ) + 1

end

end A064842.P9886815359140234050

namespace A064842

/-- `∑[∑[2*n]]-or(1, n)+1` -/
def P9886815359140234050.Spec : Prop :=
  ∀ n, P9886815359140234050.a n = A064842 (n + 1)

end A064842

/-! ## A064842.P16904487590806044961

`and(1, n)+∑[∑[2*n]]-n`
-/

namespace A064842.P16904487590806044961
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.land 1 n : ℤ) + (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ))

end

end A064842.P16904487590806044961

namespace A064842

/-- `and(1, n)+∑[∑[2*n]]-n` -/
def P16904487590806044961.Spec : Prop :=
  ∀ n, P16904487590806044961.a n = A064842 (n + 1)

end A064842

/-! ## A064842.P13111990316684640911

`∑[∑[2*n]]-(n-and(1, n))`
-/

namespace A064842.P13111990316684640911
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((n : ℤ) - (Nat.land 1 n : ℤ))

end

end A064842.P13111990316684640911

namespace A064842

/-- `∑[∑[2*n]]-(n-and(1, n))` -/
def P13111990316684640911.Spec : Prop :=
  ∀ n, P13111990316684640911.a n = A064842 (n + 1)

end A064842

/-! ## A064842.P8483747018822827019

`∑[∑[a(n-2)+4]]` with `a(0)=0, a(1)=2, a(2)=2, a(3)=8`
-/

namespace A064842.P8483747018822827019
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 2, 8] fun n f2 =>
  f2 (n - 2) + 4

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064842.P8483747018822827019

namespace A064842

/-- `∑[∑[a(n-2)+4]]` -/
def P8483747018822827019.Spec : Prop :=
  ∀ n, (P8483747018822827019.a n : ℤ) = A064842 (n + 1)

end A064842

/-! ## A064842.P7396874914691020997

`2-∑[∑[a(n-2)-4]]` with `a(0)=2, a(1)=-4`
-/

namespace A064842.P7396874914691020997
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, -4] fun n f2 =>
  f2 (n - 2) - 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064842.P7396874914691020997

namespace A064842

/-- `2-∑[∑[a(n-2)-4]]` -/
def P7396874914691020997.Spec : Prop :=
  ∀ n, P7396874914691020997.a n = A064842 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7396874914691020997.correct : P7396874914691020997.Spec := by
  sequence_tactic Tactics.keepers_merged [A064842] [A064842.P7396874914691020997.f2, A064842.P7396874914691020997.f1, A064842.P7396874914691020997.a, A064842.P2116390271037652079.a] []

end A064842

/-! ## A064842.P7245662990028799667

`a(n-2)+2*(n²-1)` with `a(0)=0, a(1)=2`
-/

namespace A064842.P7245662990028799667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  a (n - 2) + 2 * ((n ^ 2 : ℤ) - 1)

end

end A064842.P7245662990028799667

namespace A064842

/-- `a(n-2)+2*(n²-1)` -/
def P7245662990028799667.Spec : Prop :=
  ∀ n, P7245662990028799667.a n = A064842 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7245662990028799667.correct : P7245662990028799667.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A064842, Nat.add_sub_cancel, A064842.P7245662990028799667.a, A064842.P2116390271037652079.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A064842

/-! ## A064842.P6663176624786790498

`2*n²-(2-a(n-2))` with `a(0)=0, a(1)=2`
-/

namespace A064842.P6663176624786790498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  (2 * n ^ 2 : ℤ) - (2 - a (n - 2))

end

end A064842.P6663176624786790498

namespace A064842

/-- `2*n²-(2-a(n-2))` -/
def P6663176624786790498.Spec : Prop :=
  ∀ n, P6663176624786790498.a n = A064842 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6663176624786790498.correct : P6663176624786790498.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A064842, Nat.add_sub_cancel, A064842.P6663176624786790498.a, A064842.P2116390271037652079.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A064842

/-! ## A064842.P3282420115773443577

`∑[∑[2*n]-1]+gcd(2, n+1)`
-/

namespace A064842.P3282420115773443577
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (Nat.gcd 2 (n + 1) : ℤ)

end

end A064842.P3282420115773443577

namespace A064842

/-- `∑[∑[2*n]-1]+gcd(2, n+1)` -/
def P3282420115773443577.Spec : Prop :=
  ∀ n, P3282420115773443577.a n = A064842 (n + 1)

end A064842

/-! ## A064842.P15514535849026337147

`2*n*n+a(n-2)-2` with `a(0)=0, a(1)=2`
-/

namespace A064842.P15514535849026337147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  (2 * (n * n) : ℤ) + (a (n - 2) - 2)

end

end A064842.P15514535849026337147

namespace A064842

/-- `2*n*n+a(n-2)-2` -/
def P15514535849026337147.Spec : Prop :=
  ∀ n, P15514535849026337147.a n = A064842 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15514535849026337147.correct : P15514535849026337147.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A064842, Nat.add_sub_cancel, A064842.P15514535849026337147.a, A064842.P2116390271037652079.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A064842

/-! ## A064842.P4101638181947880884

`gcd(n-1, 2*n)-∑[1-∑[2*n]]`
-/

namespace A064842.P4101638181947880884
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd ((n : ℤ) - 1) (2 * n : ℤ) : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064842.P4101638181947880884

namespace A064842

/-- `gcd(n-1, 2*n)-∑[1-∑[2*n]]` -/
def P4101638181947880884.Spec : Prop :=
  ∀ n, P4101638181947880884.a n = A064842 (n + 1)

end A064842

/-! ## A064842.P15546987457637478043

`A167238(n+1)-Δ[n²]`
-/

namespace A064842.P15546987457637478043
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167238 (n + 1) - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A064842.P15546987457637478043

namespace A064842

/-- `A167238(n+1)-Δ[n²]` -/
def P15546987457637478043.Spec : Prop :=
  ∀ n, P15546987457637478043.a n = A064842 (n + 1)

end A064842

/-! ## A064842.P17522187800239765736

`∑[∑[2*n]]-A109613(n)+1`
-/

namespace A064842.P17522187800239765736
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A109613 n + 1

end

end A064842.P17522187800239765736

namespace A064842

/-- `∑[∑[2*n]]-A109613(n)+1` -/
def P17522187800239765736.Spec : Prop :=
  ∀ n, P17522187800239765736.a n = A064842 (n + 1)

end A064842

/-! ## A064842.P7048627695213815253

`A084990(n)+A000035(n)`
-/

namespace A064842.P7048627695213815253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084990 n + A000035 n

end

end A064842.P7048627695213815253

namespace A064842

/-- `A084990(n)+A000035(n)` -/
def P7048627695213815253.Spec : Prop :=
  ∀ n, P7048627695213815253.a n = A064842 (n + 1)

end A064842

/-!
# A064843: a(n) = A064842(n)/2.

The programs for A064843, the canonical program `A064843.P1542976873437180701` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064843 has offset 1).

The definition of A064843 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A064843.P1542976873437180701

`ogf((x+2x^3-x^4)/(1-3x+2x^2+2x^3-3x^4+x^5))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A064843

/-- `ogf((x+2x^3-x^4)/(1-3x+2x^2+2x^3-3x^4+x^5))` -/
def P1542976873437180701.Spec : Prop :=
  ∀ n, P1542976873437180701.a n = A064843 (n + 1)

theorem P1542976873437180701.correct : P1542976873437180701.Spec := by
  intro n
  simp only [A064843, Nat.add_sub_cancel]

end A064843

/-! ## A064843.P4509885471937543371

`A064842(n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A064843.P4509885471937543371
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064842 (n + 1) : ℚ) / 2

end

end A064843.P4509885471937543371

namespace A064843

/-- `A064842(n+1)/2` -/
def P4509885471937543371.Spec : Prop :=
  ∀ n, P4509885471937543371.a n = (A064843 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P4509885471937543371.correct : P4509885471937543371.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A064843, Nat.add_sub_cancel, A064843.P4509885471937543371.a, A064843.P1542976873437180701.a, A064842, A064842.P2116390271037652079.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 0, 2, -1] [1, -3, 2, 2, -3, 1] [1] [1, -3, 2, 2, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 2, 0, 4, -2] [1, -3, 2, 2, -3, 1] [1] [1, -3, 2, 2, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A064843

/-! ## A064843.P11535894612389662838

`1-∑[∑[xor(1, -n)]]`
-/

namespace A064843.P11535894612389662838
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (-(n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064843.P11535894612389662838

namespace A064843

/-- `1-∑[∑[xor(1, -n)]]` -/
def P11535894612389662838.Spec : Prop :=
  ∀ n, P11535894612389662838.a n = A064843 (n + 1)

end A064843

/-! ## A064843.P16610532510057401342

`∑[∑[n]]-floor(n/2)`
-/

namespace A064843.P16610532510057401342
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ⌊(n : ℚ) / 2⌋

end

end A064843.P16610532510057401342

namespace A064843

/-- `∑[∑[n]]-floor(n/2)` -/
def P16610532510057401342.Spec : Prop :=
  ∀ n, P16610532510057401342.a n = A064843 (n + 1)

end A064843

/-! ## A064843.P11413416755269217860

`∑[record[C(n, 2)-n%2]]`
-/

namespace A064843.P11413416755269217860
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℤ) - ((n % 2 : ℕ) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064843.P11413416755269217860

namespace A064843

/-- `∑[record[C(n, 2)-n%2]]` -/
def P11413416755269217860.Spec : Prop :=
  ∀ n, P11413416755269217860.a n = A064843 (n + 1)

end A064843

/-! ## A064843.P8627717840161815023

`ceil(C(n+2, 3)-n/2)`
-/

namespace A064843.P8627717840161815023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.choose (n + 2) 3 : ℚ) - (n : ℚ) / 2⌉

end

end A064843.P8627717840161815023

namespace A064843

/-- `ceil(C(n+2, 3)-n/2)` -/
def P8627717840161815023.Spec : Prop :=
  ∀ n, P8627717840161815023.a n = A064843 (n + 1)

end A064843

/-! ## A064843.P9442699998104246776

`round(C(n+2, 3)-n/2)`
-/

namespace A064843.P9442699998104246776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.choose (n + 2) 3 : ℚ) - (n : ℚ) / 2)

end

end A064843.P9442699998104246776

namespace A064843

/-- `round(C(n+2, 3)-n/2)` -/
def P9442699998104246776.Spec : Prop :=
  ∀ n, P9442699998104246776.a n = A064843 (n + 1)

end A064843

/-! ## A064843.P3949301492664506652

`∑[∑[n]-char[lcm(2, n+1)]]`
-/

namespace A064843.P3949301492664506652
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064843.P3949301492664506652

namespace A064843

/-- `∑[∑[n]-char[lcm(2, n+1)]]` -/
def P3949301492664506652.Spec : Prop :=
  ∀ n, P3949301492664506652.a n = A064843 (n + 1)

end A064843

/-! ## A064843.P9219172245420071840

`abs(∑[∑[n]+and(1, n)]-n)`
-/

namespace A064843.P9219172245420071840
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)|

end

end A064843.P9219172245420071840

namespace A064843

/-- `abs(∑[∑[n]+and(1, n)]-n)` -/
def P9219172245420071840.Spec : Prop :=
  ∀ n, P9219172245420071840.a n = A064843 (n + 1)

end A064843

/-! ## A064843.P13370917529055627291

`∑[∑[n]-a(∑[(-1)^n])]` with `a(0)=0`
-/

namespace A064843.P13370917529055627291
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - f1 (∑ j ∈ Finset.range (n + 1), f3 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064843.P13370917529055627291

namespace A064843

/-- `∑[∑[n]-a(∑[(-1)^n])]` -/
def P13370917529055627291.Spec : Prop :=
  ∀ n, P13370917529055627291.a n = A064843 (n + 1)

end A064843

/-! ## A064843.P5245890991967108671

`a(n-2)+n²-1` with `a(0)=0, a(1)=1`
-/

namespace A064843.P5245890991967108671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 2) + (n ^ 2 : ℤ) - 1

end

end A064843.P5245890991967108671

namespace A064843

/-- `a(n-2)+n²-1` -/
def P5245890991967108671.Spec : Prop :=
  ∀ n, P5245890991967108671.a n = A064843 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5245890991967108671.correct : P5245890991967108671.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A064843, Nat.add_sub_cancel, A064843.P5245890991967108671.a, A064843.P1542976873437180701.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A064843

/-! ## A064843.P13334322945484061117

`∑[∑[a(n-2)+2]]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=4`
-/

namespace A064843.P13334322945484061117
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1, 4] fun n f2 =>
  f2 (n - 2) + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064843.P13334322945484061117

namespace A064843

/-- `∑[∑[a(n-2)+2]]` -/
def P13334322945484061117.Spec : Prop :=
  ∀ n, (P13334322945484061117.a n : ℤ) = A064843 (n + 1)

end A064843

/-! ## A064843.P4875943694430254596

`floor(n²-(1-a(n-2)))` with `a(0)=0, a(1)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A064843.P4875943694430254596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (n ^ 2 : ℤ) - (1 - a (n - 2))

end

end A064843.P4875943694430254596

namespace A064843

/-- `floor(n²-(1-a(n-2)))` -/
def P4875943694430254596.Spec : Prop :=
  ∀ n, P4875943694430254596.a n = A064843 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4875943694430254596.correct : P4875943694430254596.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A064843, Nat.add_sub_cancel, A064843.P4875943694430254596.a, A064843.P1542976873437180701.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A064843

/-! ## A064843.P13461089106480172963

`∑[∑[∑[2-a(n-1)]]]` with `a(0)=0, a(1)=1, a(2)=0, a(3)=3`
-/

namespace A064843.P13461089106480172963
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 0, 3] fun n f3 =>
  2 - f3 (n - 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064843.P13461089106480172963

namespace A064843

/-- `∑[∑[∑[2-a(n-1)]]]` -/
def P13461089106480172963.Spec : Prop :=
  ∀ n, P13461089106480172963.a n = A064843 (n + 1)

end A064843

/-! ## A064843.P12236134061813345034

`floor(a(n-2)+n*n)-1` with `a(0)=0, a(1)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A064843.P12236134061813345034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 2) + (n * n : ℤ) - 1

end

end A064843.P12236134061813345034

namespace A064843

/-- `floor(a(n-2)+n*n)-1` -/
def P12236134061813345034.Spec : Prop :=
  ∀ n, P12236134061813345034.a n = A064843 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12236134061813345034.correct : P12236134061813345034.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A064843, Nat.add_sub_cancel, A064843.P12236134061813345034.a, A064843.P1542976873437180701.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A064843

/-! ## A064843.P9308065662669870852

`a(n-2)+(n+1)*(n-1)` with `a(0)=0, a(1)=1`
-/

namespace A064843.P9308065662669870852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 2) + (n + 1 : ℤ) * ((n : ℤ) - 1)

end

end A064843.P9308065662669870852

namespace A064843

/-- `a(n-2)+(n+1)*(n-1)` -/
def P9308065662669870852.Spec : Prop :=
  ∀ n, P9308065662669870852.a n = A064843 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9308065662669870852.correct : P9308065662669870852.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A064843, Nat.add_sub_cancel, A064843.P9308065662669870852.a, A064843.P1542976873437180701.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A064843

/-! ## A064843.P4895788229362751742

`n*(n-(1-a(n-2))/n)` with `a(0)=0, a(1)=1`
-/

namespace A064843.P4895788229362751742
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1] fun n a =>
  (n : ℚ) * ((n : ℚ) - (1 - a (n - 2)) / (n : ℚ))

end

end A064843.P4895788229362751742

namespace A064843

/-- `n*(n-(1-a(n-2))/n)` -/
def P4895788229362751742.Spec : Prop :=
  ∀ n, P4895788229362751742.a n = (A064843 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4895788229362751742.correct : P4895788229362751742.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A064843, Nat.add_sub_cancel, A064843.P4895788229362751742.a, A064843.P1542976873437180701.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A064843

/-! ## A064843.P8696829840595365328

`∑[A162761(n+1)-n]`
-/

namespace A064843.P8696829840595365328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162761 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064843.P8696829840595365328

namespace A064843

/-- `∑[A162761(n+1)-n]` -/
def P8696829840595365328.Spec : Prop :=
  ∀ n, P8696829840595365328.a n = A064843 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P8696829840595365328.correct : P8696829840595365328.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A064843, Nat.add_sub_cancel, A064843.P8696829840595365328.f1, A064843.P8696829840595365328.a, A064843.P1542976873437180701.a, A162761, A162761.P3262496220506170179.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 0, 2, -1] [1, -3, 2, 2, -3, 1] [1] [1, -3, 2, 2, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A064843

/-! ## A064843.P10879158692733463317

`∑[(n+1)²-A114113(n+1)]`
-/

namespace A064843.P10879158692733463317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A114113 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064843.P10879158692733463317

namespace A064843

/-- `∑[(n+1)²-A114113(n+1)]` -/
def P10879158692733463317.Spec : Prop :=
  ∀ n, P10879158692733463317.a n = A064843 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P10879158692733463317.correct : P10879158692733463317.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A064843, Nat.add_sub_cancel, A064843.P10879158692733463317.f1, A064843.P10879158692733463317.a, A064843.P1542976873437180701.a, A114113, A114113.P17370459495528090053.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 0, 2, -1] [1, -3, 2, 2, -3, 1] [1] [1, -3, 2, 2, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A064843

/-! ## A064843.P13993235853760636604

`A064999(n)%A084570(n)`
-/

namespace A064843.P13993235853760636604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A064999 n) (A084570 n)

end

end A064843.P13993235853760636604

namespace A064843

/-- `A064999(n)%A084570(n)` -/
def P13993235853760636604.Spec : Prop :=
  ∀ n, P13993235853760636604.a n = A064843 (n + 1)

end A064843

/-!
# A064845: Let r_1 = 1; r_{n+1} = [r_1; r_2, r_3,..., r_n]; n-th term is numerator of r_n.

The programs for A064845, there is no canonical definition to state claims against.
-/

/-! ## A064845.P10145622931587201098

`A183884(a(n-1))` with `a(0)=1, a(1)=1, a(2)=2, a(3)=5`
-/

namespace A064845.P10145622931587201098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 5] fun n a =>
  A183884 (a (n - 1)).toNat

end

end A064845.P10145622931587201098

/-! ## A064845.P8951341337903322728

`A045671(a(n-1)²)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A064845.P8951341337903322728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  A045671 (a (n - 1) ^ 2).toNat

end

end A064845.P8951341337903322728

/-!
# A064846: Let r_1 = 1; r_{n+1} = [r_1; r_2, r_3,..., r_n]; n-th term is denominator of r_n.

The programs for A064846, there is no canonical definition to state claims against.
-/

/-! ## A064846.P18057491939269640921

`∏[A205848(n^n)]`
-/

namespace A064846.P18057491939269640921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205848 (n ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A064846.P18057491939269640921

/-! ## A064846.P14253592695870980311

`A260109(a(n-1)²)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A064846.P14253592695870980311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  A260109 (a (n - 1) ^ 2).toNat

end

end A064846.P14253592695870980311

/-!
# A064847: Sequence a(n) such that there is a sequence b(n) with a(1) = b(1) = 1, a(n+1) = a(n) * b(n) and b(n+1) = a(n) + b(n) for n >= 1.

The programs for A064847, the canonical program `A064847.P969182412453794672` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064847 has offset 1).

The definition of A064847 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A064847.P969182412453794672

`a(n-1)*(a(n-1)/a(n-2)+a(n-2))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A064847

/-- `a(n-1)*(a(n-1)/a(n-2)+a(n-2))` -/
def P969182412453794672.Spec : Prop :=
  ∀ n, P969182412453794672.a n = (A064847 (n + 1) : ℚ)

end A064847

/-! ## A064847.P8561144730900609209

`lcm(a(n-1)+a(n-2)², a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A064847.P8561144730900609209
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  Nat.lcm (a (n - 1) + a (n - 2) ^ 2) (a (n - 1))

end

end A064847.P8561144730900609209

namespace A064847

/-- `lcm(a(n-1)+a(n-2)², a(n-1))` -/
def P8561144730900609209.Spec : Prop :=
  ∀ n, (P8561144730900609209.a n : ℤ) = A064847 (n + 1)

end A064847

/-! ## A064847.P12622582881168266957

`Δ[A003686(n+1)]`
-/

namespace A064847.P12622582881168266957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003686 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A064847.P12622582881168266957

namespace A064847

/-- `Δ[A003686(n+1)]` -/
def P12622582881168266957.Spec : Prop :=
  ∀ n, P12622582881168266957.a n = A064847 (n + 1)

end A064847

/-! ## A064847.P1558912379286245765

`A094303(n+1)-char[1]`
-/

namespace A064847.P1558912379286245765
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094303 (n + 1) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A064847.P1558912379286245765

namespace A064847

/-- `A094303(n+1)-char[1]` -/
def P1558912379286245765.Spec : Prop :=
  ∀ n, P1558912379286245765.a n = A064847 (n + 1)

end A064847

/-! ## A064847.P3336529274351344156

`a(n-1)*A003686(n)` with `a(0)=1`
-/

namespace A064847.P3336529274351344156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A003686 n

end

end A064847.P3336529274351344156

namespace A064847

/-- `a(n-1)*A003686(n)` -/
def P3336529274351344156.Spec : Prop :=
  ∀ n, P3336529274351344156.a n = A064847 (n + 1)

end A064847

/-!
# A064848: Period of continued fraction for sqrt(2)*n.

The programs for A064848, there is no canonical definition to state claims against.
-/

/-! ## A064848.P7657933164588591578

`A003285(2*(1+n)²)`
-/

namespace A064848.P7657933164588591578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (2 * (1 + n) ^ 2)

end

end A064848.P7657933164588591578

/-! ## A064848.P2754580396780271535

`A097853(2*(1+n)²)`
-/

namespace A064848.P2754580396780271535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097853 (2 * (1 + n) ^ 2)

end

end A064848.P2754580396780271535

/-! ## A064848.P7469717770566041561

`A067280(2*(1+n)²)-1`
-/

namespace A064848.P7469717770566041561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067280 (2 * (1 + n) ^ 2) - 1

end

end A064848.P7469717770566041561

/-!
# A064849: Period of continued fraction for sqrt(3)*n.

The programs for A064849, there is no canonical definition to state claims against.
-/

/-! ## A064849.P3958571270698655760

`A003285(3*(1+n)²)`
-/

namespace A064849.P3958571270698655760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (3 * (1 + n) ^ 2)

end

end A064849.P3958571270698655760

/-! ## A064849.P16587595898965905115

`A097853(3*(1+n)²)`
-/

namespace A064849.P16587595898965905115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097853 (3 * (1 + n) ^ 2)

end

end A064849.P16587595898965905115

/-! ## A064849.P11884393645067984007

`A067280(3*(1+n)²)-1`
-/

namespace A064849.P11884393645067984007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067280 (3 * (1 + n) ^ 2) - 1

end

end A064849.P11884393645067984007

/-!
# A064850: Period of continued fraction for sqrt(5)*n.

The programs for A064850, there is no canonical definition to state claims against.
-/

/-! ## A064850.P11436659239979927102

`A290013(2*(1+n))`
-/

namespace A064850.P11436659239979927102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290013 (2 * (1 + n))

end

end A064850.P11436659239979927102

/-! ## A064850.P2028447018455295515

`A003285(5*(n+1)²)`
-/

namespace A064850.P2028447018455295515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (5 * (n + 1) ^ 2)

end

end A064850.P2028447018455295515

/-! ## A064850.P1424399146028096584

`A097853(5*(n+1)²)`
-/

namespace A064850.P1424399146028096584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097853 (5 * (n + 1) ^ 2)

end

end A064850.P1424399146028096584

/-!
# A064851: Period of continued fraction for sqrt(6)*n.

The programs for A064851, there is no canonical definition to state claims against.
-/

/-! ## A064851.P10264666344946790589

`A003285(6*(n+1)²)`
-/

namespace A064851.P10264666344946790589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (6 * (n + 1) ^ 2)

end

end A064851.P10264666344946790589

/-! ## A064851.P17739752584178765710

`A097853(6*(n+1)²)`
-/

namespace A064851.P17739752584178765710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097853 (6 * (n + 1) ^ 2)

end

end A064851.P17739752584178765710

/-! ## A064851.P16642596614175473445

`A067280(6*(1+n)²)-1`
-/

namespace A064851.P16642596614175473445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067280 (6 * (1 + n) ^ 2) - 1

end

end A064851.P16642596614175473445

/-!
# A064852: Number of orbits in A002619 consisting of n permutations.

The programs for A064852, the canonical program `A064852.P8053238109446004949` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064852 has offset 1).

The definition of A064852 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A064852.P3803548388021359183

`A047918(C(n+1, 2)+n+1)/(n+1)²`
-/

namespace A064852.P3803548388021359183
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047918 (Nat.choose (n + 1) 2 + (n + 1)) : ℚ) / ((n + 1) ^ 2 : ℚ)

end

end A064852.P3803548388021359183

namespace A064852

/-- `A047918(C(n+1, 2)+n+1)/(n+1)²` -/
def P3803548388021359183.Spec : Prop :=
  ∀ n, P3803548388021359183.a n = (A064852 (n + 1) : ℚ)

end A064852

/-! ## A064852.P8053238109446004949

`∑{d}[n+1, A008683((n+1)/#)*A000010((n+1)/#)*((n+1)/#)^#*#!/(n+1)²]`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A064852

/-- `∑{d}[n+1, A008683((n+1)/#)*A000010((n+1)/#)*((n+1)/#)^#*#!/(n+1)²]` -/
def P8053238109446004949.Spec : Prop :=
  ∀ n, P8053238109446004949.a n = (A064852 (n + 1) : ℚ)

end A064852

/-! ## A064852.P3585598153052444757

`A325956(n+1)/(n+1)`
-/

namespace A064852.P3585598153052444757
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A325956 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A064852.P3585598153052444757

namespace A064852

/-- `A325956(n+1)/(n+1)` -/
def P3585598153052444757.Spec : Prop :=
  ∀ n, P3585598153052444757.a n = (A064852 (n + 1) : ℚ)

end A064852

/-! ## A064852.P1225358720480126675

`A047919(∑[n+1])/(n+1)`
-/

namespace A064852.P1225358720480126675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047919 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / (n + 1 : ℚ)

end

end A064852.P1225358720480126675

namespace A064852

/-- `A047919(∑[n+1])/(n+1)` -/
def P1225358720480126675.Spec : Prop :=
  ∀ n, P1225358720480126675.a n = (A064852 (n + 1) : ℚ)

end A064852

/-! ## A064852.P16906011745195380981

`A047918(∑[n+1])/(n+1)²`
-/

namespace A064852.P16906011745195380981
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047918 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / ((n + 1) ^ 2 : ℚ)

end

end A064852.P16906011745195380981

namespace A064852

/-- `A047918(∑[n+1])/(n+1)²` -/
def P16906011745195380981.Spec : Prop :=
  ∀ n, P16906011745195380981.a n = (A064852 (n + 1) : ℚ)

end A064852

/-!
# A064854: a(n) = ((5^n mod 4^n) mod 3^n) mod 2^n.

The programs for A064854, the canonical program `A064854.P2270640745282534819` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064854 has offset 1).

The definition of A064854 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(((5^(n+1))%(4^(n+1)))%(3^(n+1)))%(2^(n+1))` (program `A064854.P2270640745282534819`, by `A064854.P2270640745282534819.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A064854.P2270640745282534819

`(((5^(n+1))%(4^(n+1)))%(3^(n+1)))%(2^(n+1))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A064854

/-- `(((5^(n+1))%(4^(n+1)))%(3^(n+1)))%(2^(n+1))` -/
def P2270640745282534819.Spec : Prop :=
  ∀ n, (P2270640745282534819.a n : ℤ) = A064854 (n + 1)

theorem P2270640745282534819.correct : P2270640745282534819.Spec := by
  intro n
  simp only [A064854, Nat.add_sub_cancel]

end A064854

/-!
# A064855: a(n) = (((6^n mod 5^n) mod 4^n) mod 3^n) mod 2^n.

The programs for A064855, the canonical program `A064855.P14315810281932359240` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064855 has offset 1).

The definition of A064855 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((((6^(n+1))%(5^(n+1)))%(4^(n+1)))%(3^(n+1)))%(2^(n+1))` (program `A064855.P14315810281932359240`, by `A064855.P14315810281932359240.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A064855.P14315810281932359240

`((((6^(n+1))%(5^(n+1)))%(4^(n+1)))%(3^(n+1)))%(2^(n+1))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A064855

/-- `((((6^(n+1))%(5^(n+1)))%(4^(n+1)))%(3^(n+1)))%(2^(n+1))` -/
def P14315810281932359240.Spec : Prop :=
  ∀ n, (P14315810281932359240.a n : ℤ) = A064855 (n + 1)

theorem P14315810281932359240.correct : P14315810281932359240.Spec := by
  intro n
  simp only [A064855, Nat.add_sub_cancel]

end A064855

/-!
# A064856: Stirling transform of Catalan numbers: a(n) = Sum_{k=0..n} Stirling2(n, k)*binomial(2*k, k) / (k+1).

The programs for A064856, there is no canonical definition to state claims against.
-/

/-! ## A064856.P14214170400396501672

`A278057(A323290(n))`
-/

namespace A064856.P14214170400396501672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278057 (A323290 n).toNat

end

end A064856.P14214170400396501672

/-! ## A064856.P144060663388344116

`A132085(A089022(n)+1)`
-/

namespace A064856.P144060663388344116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132085 (A089022 n + 1).toNat

end

end A064856.P144060663388344116

/-!
# A064857: Numerators of partial sums of reciprocals of lcm(1..n) = A003418(n).

The programs for A064857, the canonical program `A064857.P14259746257036142487` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064857 has offset 1).

The definition of A064857 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 232 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A064857.P14259746257036142487

`A120109(n)/gcd(A003418(n), A120109(n))`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A064857

/-- `A120109(n)/gcd(A003418(n), A120109(n))` -/
def P14259746257036142487.Spec : Prop :=
  ∀ n, P14259746257036142487.a n = (A064857 (n + 1) : ℚ)

end A064857

/-! ## A064857.P9969631156478433885

`A006530(A120109(n)²)`
-/

namespace A064857.P9969631156478433885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A120109 n ^ 2).toNat

end

end A064857.P9969631156478433885

namespace A064857

/-- `A006530(A120109(n)²)` -/
def P9969631156478433885.Spec : Prop :=
  ∀ n, P9969631156478433885.a n = A064857 (n + 1)

end A064857

/-!
# A064860: Period of continued fraction for sqrt(7)*n.

The programs for A064860, there is no canonical definition to state claims against.
-/

/-! ## A064860.P1068901302101750858

`A003285(7*(n+1)²)`
-/

namespace A064860.P1068901302101750858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (7 * (n + 1) ^ 2)

end

end A064860.P1068901302101750858

/-! ## A064860.P12143825164883962198

`A097853(7*(n+1)²)`
-/

namespace A064860.P12143825164883962198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097853 (7 * (n + 1) ^ 2)

end

end A064860.P12143825164883962198

/-! ## A064860.P10956953072221197864

`A067280(7*(n+1)²)-1`
-/

namespace A064860.P10956953072221197864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067280 (7 * (n + 1) ^ 2) - 1

end

end A064860.P10956953072221197864

/-!
# A064861: Triangle of Sulanke numbers: T(n,k) = T(n,k-1) + a(n-1,k) for n+k even and a(n,k) = a(n,k-1) + 2*a(n-1,k) for n+k odd.

The programs for A064861, the canonical program `A064861.P3378765877881715848` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064861 has offset 0).

The definition of A064861 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A064861.P3378765877881715848

`(1+row(n)%2)*T(n-1,k-1)+T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A064861

/-- `(1+row(n)%2)*T(n-1,k-1)+T(n-1,k)` -/
def P3378765877881715848.Spec : Prop :=
  ∀ n, (P3378765877881715848.a n : ℤ) = A064861 n

theorem P3378765877881715848.correct : P3378765877881715848.Spec := by
  intro n
  simp only [A064861]

end A064861

/-! ## A064861.P17515901994177334716

`(A163357(n)%2+1)*T(n-1,k-1)+T(n-1,k)` with `a(0)=1`
-/

namespace A064861.P17515901994177334716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Int.tmod (A163357 n) 2 + 1) * SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n

end

end A064861.P17515901994177334716

namespace A064861

/-- `(A163357(n)%2+1)*T(n-1,k-1)+T(n-1,k)` -/
def P17515901994177334716.Spec : Prop :=
  ∀ n, P17515901994177334716.a n = A064861 n

end A064861

/-! ## A064861.P7311268794539523829

`A040001(n+1+comp[∑[n]])*T(n-1,k-1)+T(n-1,k)` with `a(0)=1`
-/

namespace A064861.P7311268794539523829
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A040001 (n + 1 + SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) * SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n

end

end A064861.P7311268794539523829

namespace A064861

/-- `A040001(n+1+comp[∑[n]])*T(n-1,k-1)+T(n-1,k)` -/
def P7311268794539523829.Spec : Prop :=
  ∀ n, P7311268794539523829.a n = A064861 n

end A064861

/-! ## A064861.P373510921483289282

`A285189(A062196(n)-char[5])`
-/

namespace A064861.P373510921483289282
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285189 (A062196 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)).toNat

end

end A064861.P373510921483289282

namespace A064861

/-- `A285189(A062196(n)-char[5])` -/
def P373510921483289282.Spec : Prop :=
  ∀ n, P373510921483289282.a n = A064861 n

end A064861

/-! ## A064861.P15548595826891491920

`A023416(A142963(n+1)²+5)`
-/

namespace A064861.P15548595826891491920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 (A142963 (n + 1) ^ 2 + 5).toNat

end

end A064861.P15548595826891491920

namespace A064861

/-- `A023416(A142963(n+1)²+5)` -/
def P15548595826891491920.Spec : Prop :=
  ∀ n, P15548595826891491920.a n = A064861 n

end A064861

/-!
# A064862: Period of continued fraction for sqrt(10)*n.

The programs for A064862, there is no canonical definition to state claims against.
-/

/-! ## A064862.P13268972748076187488

`A003285(10*(n+1)²)`
-/

namespace A064862.P13268972748076187488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (10 * (n + 1) ^ 2)

end

end A064862.P13268972748076187488

/-! ## A064862.P13427237501250803326

`A097853(10*(n+1)²)`
-/

namespace A064862.P13427237501250803326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097853 (10 * (n + 1) ^ 2)

end

end A064862.P13427237501250803326

/-! ## A064862.P14617991385862808735

`A067280(10*(n+1)²)-1`
-/

namespace A064862.P14617991385862808735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067280 (10 * (n + 1) ^ 2) - 1

end

end A064862.P14617991385862808735

/-!
# A064863: Period of continued fraction for sqrt(11)*n.

The programs for A064863, there is no canonical definition to state claims against.
-/

/-! ## A064863.P4975502574191668493

`A003285(11*(n+1)²)`
-/

namespace A064863.P4975502574191668493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (11 * (n + 1) ^ 2)

end

end A064863.P4975502574191668493

/-! ## A064863.P9677206480630072302

`A097853(11*(n+1)²)`
-/

namespace A064863.P9677206480630072302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097853 (11 * (n + 1) ^ 2)

end

end A064863.P9677206480630072302

/-! ## A064863.P10088173170300108084

`abs(2-A067280(11*(n+1)²))+1`
-/

namespace A064863.P10088173170300108084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A067280 (11 * (n + 1) ^ 2)| + 1

end

end A064863.P10088173170300108084

/-!
# A064864: Period of continued fraction for sqrt(13)*n.

The programs for A064864, there is no canonical definition to state claims against.
-/

/-! ## A064864.P2822077138169704343

`A003285(13*(n+1)²)`
-/

namespace A064864.P2822077138169704343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (13 * (n + 1) ^ 2)

end

end A064864.P2822077138169704343

/-! ## A064864.P6976886516571179231

`A097853(13*(n+1)²)`
-/

namespace A064864.P6976886516571179231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097853 (13 * (n + 1) ^ 2)

end

end A064864.P6976886516571179231

/-!
# A064865: Fill a triangular array by rows by writing numbers 1, then 1 up to 2^2, then 1 up to 3^2, then 1 up to 4^2 and so on. The final elements of the rows form the sequence.

The programs for A064865, the canonical program `A064865.P15881798534845345131` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064865 has offset 1).

The definition of A064865 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 209 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A064865.P15881798534845345131

`A064866(∑[1+n])`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A064865

/-- `A064866(∑[1+n])` -/
def P15881798534845345131.Spec : Prop :=
  ∀ n, P15881798534845345131.a n = A064865 (n + 1)

theorem P15881798534845345131.correct : P15881798534845345131.Spec := by
  intro n
  simp only [A064865, Nat.add_sub_cancel]

end A064865

/-!
# A064866: Write numbers 1, then 1 up to 2^2, then 1 up to 3^2, then 1 up to 4^2 and so on.

The programs for A064866, the canonical program `A064866.P4672307026795007307` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064866 has offset 1).

The definition of A064866 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A064866.P9003634284691910257

`A237451(n+1)+A237452(n+1)*A074279(n+1)+1`
-/

namespace A064866.P9003634284691910257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237451 (n + 1) + A237452 (n + 1) * A074279 (n + 1) + 1

end

end A064866.P9003634284691910257

namespace A064866

/-- `A237451(n+1)+A237452(n+1)*A074279(n+1)+1` -/
def P9003634284691910257.Spec : Prop :=
  ∀ n, P9003634284691910257.a n = A064866 (n + 1)

end A064866

/-! ## A064866.P17597159283161589854

`1-(char[∑[n²]]-1)*a(n-1)` with `a(0)=1`
-/

namespace A064866.P17597159283161589854
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - 1) * a (n - 1)

end

end A064866.P17597159283161589854

namespace A064866

/-- `1-(char[∑[n²]]-1)*a(n-1)` -/
def P17597159283161589854.Spec : Prop :=
  ∀ n, P17597159283161589854.a n = A064866 (n + 1)

end A064866

/-! ## A064866.P16510617701208127686

`1-A000330(∑[char[∑[(n+1)²]]])+n`
-/

namespace A064866.P16510617701208127686
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A000330 (∑ j ∈ Finset.range (n + 1), f1 j) + (n : ℤ)

end

end A064866.P16510617701208127686

namespace A064866

/-- `1-A000330(∑[char[∑[(n+1)²]]])+n` -/
def P16510617701208127686.Spec : Prop :=
  ∀ n, P16510617701208127686.a n = A064866 (n + 1)

end A064866

/-! ## A064866.P4672307026795007307

`A345018(n+1)+1-A074279(n+1)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A064866

/-- `A345018(n+1)+1-A074279(n+1)` -/
def P4672307026795007307.Spec : Prop :=
  ∀ n, P4672307026795007307.a n = A064866 (n + 1)

theorem P4672307026795007307.correct : P4672307026795007307.Spec := by
  intro n
  simp only [A064866, Nat.add_sub_cancel]

end A064866

/-! ## A064866.P4486071377614963908

`n+1-A000330(A074279(n+1)-1)`
-/

namespace A064866.P4486071377614963908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A000330 (A074279 (n + 1) - 1).toNat

end

end A064866.P4486071377614963908

namespace A064866

/-- `n+1-A000330(A074279(n+1)-1)` -/
def P4486071377614963908.Spec : Prop :=
  ∀ n, P4486071377614963908.a n = A064866 (n + 1)

end A064866

/-! ## A064866.P7368471225157073104

`A121997(n+1)+A074279(n+1)*A237452(n+1)`
-/

namespace A064866.P7368471225157073104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121997 (n + 1) + A074279 (n + 1) * A237452 (n + 1)

end

end A064866.P7368471225157073104

namespace A064866

/-- `A121997(n+1)+A074279(n+1)*A237452(n+1)` -/
def P7368471225157073104.Spec : Prop :=
  ∀ n, P7368471225157073104.a n = A064866 (n + 1)

end A064866

/-! ## A064866.P16125187750951948276

`gcd(a(n-1)+1, A332497(A331984(n)))` with `a(0)=1`
-/

namespace A064866.P16125187750951948276
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.gcd (a (n - 1) + 1 : ℤ) (A332497 (A331984 n).toNat)

end

end A064866.P16125187750951948276

namespace A064866

/-- `gcd(a(n-1)+1, A332497(A331984(n)))` -/
def P16125187750951948276.Spec : Prop :=
  ∀ n, (P16125187750951948276.a n : ℤ) = A064866 (n + 1)

end A064866

/-! ## A064866.P12547725408584791920

`A074279(n+1)²+1-A253902(n+1)`
-/

namespace A064866.P12547725408584791920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074279 (n + 1) ^ 2 + (1 - A253902 (n + 1))

end

end A064866.P12547725408584791920

namespace A064866

/-- `A074279(n+1)²+1-A253902(n+1)` -/
def P12547725408584791920.Spec : Prop :=
  ∀ n, P12547725408584791920.a n = A064866 (n + 1)

end A064866

/-!
# A064867: The minimal number which has multiplicative persistence 3 in base n.

The programs for A064867, the canonical program `A064867.P322936720118734139` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064867 has offset 3).

The definition of A064867 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A064867.P13225876399060154596

`ogf((26+37x+5x^2-45x^3+4x^4+4x^5-22x^6-33x^7-x^8+48x^9)/(1-x-x^6+x^7))`
-/

namespace A064867.P13225876399060154596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [26, 37, 5, -45, 4, 4, -22, -33, -1, 48] [1, -1, 0, 0, 0, 0, -1, 1] n

end

end A064867.P13225876399060154596

namespace A064867

/-- `ogf((26+37x+5x^2-45x^3+4x^4+4x^5-22x^6-33x^7-x^8+48x^9)/(1-x-x^6+x^7))` -/
def P13225876399060154596.Spec : Prop :=
  ∀ n, P13225876399060154596.a n = A064867 (n + 3)

/-- Found by the tactic `generating_function`. -/
theorem P13225876399060154596.correct : P13225876399060154596.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A064867, Nat.add_sub_cancel, A064867.P13225876399060154596.a, A064867.P322936720118734139.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 10 - 7 = m + 3 by omega, show m + 3 < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 10 - 7 = m + 3 by omega, show m + 3 < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A064867

/-! ## A064867.P322936720118734139

`a(n-1)+a(n-6)-a(n-7)` with `a(0)=26, a(1)=63, a(2)=68, a(3)=23, a(4)=27, a(5)=31, a(6)=35, a(7)=39, a(8)=43, a(9)=46`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A064867

/-- `a(n-1)+a(n-6)-a(n-7)` -/
def P322936720118734139.Spec : Prop :=
  ∀ n, P322936720118734139.a n = A064867 (n + 3)

theorem P322936720118734139.correct : P322936720118734139.Spec := by
  intro n
  simp only [A064867, Nat.add_sub_cancel]

end A064867

/-!
# A064873: First of four sequences representing the lexicographical minimal decomposition of n in 4 squares: n = a(n)^2 + A064874(n)^2 + A064875(n)^2 + A064876(n)^2.

The programs for A064873, there is no canonical definition to state claims against.
-/

/-! ## A064873.P13673326591393100149

`A064874(n-A064874(n)²)`
-/

namespace A064873.P13673326591393100149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064874 ((n : ℤ) - A064874 n ^ 2).toNat

end

end A064873.P13673326591393100149

/-! ## A064873.P16410391357268703472

`A072401(n)*A380395(A040039(n))`
-/

namespace A064873.P16410391357268703472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072401 n * A380395 (A040039 n).toNat

end

end A064873.P16410391357268703472

/-!
# A064874: Second of four sequences representing the lexicographical minimal decomposition of n in 4 squares: n = A064873(n)^2 + a(n)^2 + A064875(n)^2 + A064876(n)^2.

The programs for A064874, there is no canonical definition to state claims against.
-/

/-! ## A064874.P13739898782761218973

`A064875(n-A064875(n)²)`
-/

namespace A064874.P13739898782761218973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064875 ((n : ℤ) - A064875 n ^ 2).toNat

end

end A064874.P13739898782761218973

/-! ## A064874.P1521497083391968979

`A375202(n-A064873(n)²)`
-/

namespace A064874.P1521497083391968979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375202 ((n : ℤ) - A064873 n ^ 2).toNat

end

end A064874.P1521497083391968979

/-! ## A064874.P9452195651782804776

`val(A054842(A259372(n)%A005994(n²)), 5)`
-/

namespace A064874.P9452195651782804776
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A054842 (Int.tmod (A259372 n) (A005994 (n ^ 2))).toNat).toNat 5

end

end A064874.P9452195651782804776

/-!
# A064875: Third of four sequences representing the lexicographical minimal decomposition of n in four squares: n = A064873(n)^2 + A064874(n)^2 + a(n)^2 + A064876(n)^2.

The programs for A064875, there is no canonical definition to state claims against.
-/

/-! ## A064875.P3495628642767016179

`A064876(n-A064876(n)²)`
-/

namespace A064875.P3495628642767016179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064876 ((n : ℤ) - A064876 n ^ 2).toNat

end

end A064875.P3495628642767016179

/-! ## A064875.P12141605838014903477

`val(A054842(A259372(n)%A005994(n²)), 3)`
-/

namespace A064875.P12141605838014903477
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A054842 (Int.tmod (A259372 n) (A005994 (n ^ 2))).toNat).toNat 3

end

end A064875.P12141605838014903477

/-! ## A064875.P4293990330015105429

`A054055(A055016(n)-(A055016(n)%A102698(n+1))%10)`
-/

namespace A064875.P4293990330015105429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054055 (A055016 n - Int.tmod (Int.tmod (A055016 n) (A102698 (n + 1))) 10).toNat

end

end A064875.P4293990330015105429

/-!
# A064876: Last of four sequences representing the lexicographical minimal decomposition of n in 4 squares: n = A064873(n)^2 + A064874(n)^2 + A064875(n)^2 + a(n)^2.

The programs for A064876, there is no canonical definition to state claims against.
-/

/-! ## A064876.P5167948540036255600

`A262689(n-A064875(n)²)`
-/

namespace A064876.P5167948540036255600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262689 ((n : ℤ) - A064875 n ^ 2).toNat

end

end A064876.P5167948540036255600

/-! ## A064876.P12730259220238402858

`A259372(A000194(n²))%10`
-/

namespace A064876.P12730259220238402858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A259372 (A000194 (n ^ 2)).toNat) 10

end

end A064876.P12730259220238402858

/-! ## A064876.P6976384652285511881

`A259372(A053615(n²))%10`
-/

namespace A064876.P6976384652285511881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A259372 (A053615 (n ^ 2)).toNat) 10

end

end A064876.P6976384652285511881

/-! ## A064876.P18324485635681723825

`A259372(A279211(∑[n]))%10`
-/

namespace A064876.P18324485635681723825
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A259372 (A279211 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat) 10

end

end A064876.P18324485635681723825

/-! ## A064876.P6531044065677244092

`A259372(lcm(n, A118759(n)))%10`
-/

namespace A064876.P6531044065677244092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A259372 (Int.lcm (n : ℤ) (A118759 n))) 10

end

end A064876.P6531044065677244092

/-! ## A064876.P8171206016204027557

`A259372(A259361((n+1)²))%10`
-/

namespace A064876.P8171206016204027557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A259372 (A259361 ((n + 1) ^ 2)).toNat) 10

end

end A064876.P8171206016204027557

/-! ## A064876.P7978965481940894912

`(A259372(n)%A005994(n²))%10`
-/

namespace A064876.P7978965481940894912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (A259372 n) (A005994 (n ^ 2))) 10

end

end A064876.P7978965481940894912

/-! ## A064876.P5036822469147603726

`(A055016(n)%A102698(n+1))%10`
-/

namespace A064876.P5036822469147603726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (A055016 n) (A102698 (n + 1))) 10

end

end A064876.P5036822469147603726

/-!
# A064877: a(n) = n - (A064873(n) + A064874(n) + A064875(n) + A064876(n)).

The programs for A064877, there is no canonical definition to state claims against.
-/

/-! ## A064877.P10445936134799527470

`n-(A064873(n)+A064874(n)+A064875(n)+A064876(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A064877.P10445936134799527470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A064873 n + A064874 n + A064875 n + A064876 n)

end

end A064877.P10445936134799527470

/-! ## A064877.P6085310264903539974

`n-∑{digits}[A259372(n), #]%A014418(A270181(n))`
-/

namespace A064877.P6085310264903539974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259372 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.tmod ((((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum : ℕ) : ℤ) (A014418 (A270181 n).toNat)

end

end A064877.P6085310264903539974

/-!
# A064879: Triangle of numbers composed of certain generalized Catalan numbers.

The programs for A064879, there is no canonical definition to state claims against.
-/

/-! ## A064879.P6060445331286648462

`A005136(A331278(n))*A155586(n)`
-/

namespace A064879.P6060445331286648462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005136 (A331278 n).toNat * A155586 n

end

end A064879.P6060445331286648462

/-! ## A064879.P9982497119035655744

`A005136(A331160(n)²)*A155586(n)`
-/

namespace A064879.P9982497119035655744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005136 (A331160 n ^ 2).toNat * A155586 n

end

end A064879.P9982497119035655744

/-! ## A064879.P16287178827227930168

`A181196(n+1)-A058276(A331160(n))`
-/

namespace A064879.P16287178827227930168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181196 (n + 1) - A058276 (A331160 n).toNat

end

end A064879.P16287178827227930168

/-! ## A064879.P7186104700229245152

`A181196(n+1)-A058276(A331570(n))`
-/

namespace A064879.P7186104700229245152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181196 (n + 1) - A058276 (A331570 n).toNat

end

end A064879.P7186104700229245152

/-! ## A064879.P10651196110007922502

`A005136(2*A331160(n))*A155586(n)`
-/

namespace A064879.P10651196110007922502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005136 (2 * A331160 n).toNat * A155586 n

end

end A064879.P10651196110007922502

/-!
# A064880: Row sums of triangle A064879.

The programs for A064880, there is no canonical definition to state claims against.
-/

/-! ## A064880.P15948043917112472969

`A090735(A125052(n)+A090725(n+1))`
-/

namespace A064880.P15948043917112472969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090735 (A125052 n + A090725 (n + 1)).toNat

end

end A064880.P15948043917112472969

/-! ## A064880.P606542784990706173

`A127763(A261082(n)+A192995(n+1))`
-/

namespace A064880.P606542784990706173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127763 (A261082 n + A192995 (n + 1)).toNat

end

end A064880.P606542784990706173

/-!
# A064881: Eisenstein array Ei(1,2).

The programs for A064881, there is no canonical definition to state claims against.
-/

/-! ## A064881.P3670082509033962961

`A049456(1+n)+A049455(n+1)`
-/

namespace A064881.P3670082509033962961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049456 (1 + n) + A049455 (n + 1)

end

end A064881.P3670082509033962961

/-! ## A064881.P3712130597597089060

`A064883(1+n)-A049455(n+1)`
-/

namespace A064881.P3712130597597089060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064883 (1 + n) - A049455 (n + 1)

end

end A064881.P3712130597597089060

/-! ## A064881.P7864822895325543005

`A064886(1+n)-A049456(n+1)`
-/

namespace A064881.P7864822895325543005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064886 (1 + n) - A049456 (n + 1)

end

end A064881.P7864822895325543005

/-! ## A064881.P5372824506961605056

`A070878(n)+2*A049455(n+1)`
-/

namespace A064881.P5372824506961605056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070878 n + 2 * A049455 (n + 1)

end

end A064881.P5372824506961605056

/-! ## A064881.P12012578868086036489

`2*A049456(n+1)-A070878(n)`
-/

namespace A064881.P12012578868086036489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A049456 (n + 1) - A070878 n

end

end A064881.P12012578868086036489

/-! ## A064881.P16192850698147286332

`(A064883(n+1)+A049456(n+1))/2`
-/

namespace A064881.P16192850698147286332
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064883 (n + 1) + A049456 (n + 1) : ℚ) / 2

end

end A064881.P16192850698147286332

/-! ## A064881.P7319399007441663353

`(A064886(n+1)+A049455(n+1))/2`
-/

namespace A064881.P7319399007441663353
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064886 (n + 1) + A049455 (n + 1) : ℚ) / 2

end

end A064881.P7319399007441663353

/-! ## A064881.P4910927403499920460

`3*A049456(n+1)-A064882(n+1)`
-/

namespace A064881.P4910927403499920460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A049456 (n + 1) - A064882 (n + 1)

end

end A064881.P4910927403499920460

/-! ## A064881.P11706586201350736648

`A070878(n)+A005843(A049455(n+1))`
-/

namespace A064881.P11706586201350736648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070878 n + A005843 (A049455 (n + 1)).toNat

end

end A064881.P11706586201350736648

/-! ## A064881.P10658010827884352244

`A004277(A049456(n+1))-A070878(n)`
-/

namespace A064881.P10658010827884352244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A049456 (n + 1)).toNat - A070878 n

end

end A064881.P10658010827884352244

/-! ## A064881.P17423854573174838708

`A008486(A049456(n+1))-A064882(n+1)`
-/

namespace A064881.P17423854573174838708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (A049456 (n + 1)).toNat - A064882 (n + 1)

end

end A064881.P17423854573174838708

/-! ## A064881.P3064013503432109906

`A049455(n+1)+A002487(A103354(n+2))`
-/

namespace A064881.P3064013503432109906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049455 (n + 1) + A002487 (A103354 (n + 2)).toNat

end

end A064881.P3064013503432109906

/-! ## A064881.P4831962470110865885

`A288003(A088948(n+1))+A049455(n+1)`
-/

namespace A064881.P4831962470110865885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288003 (A088948 (n + 1)).toNat + A049455 (n + 1)

end

end A064881.P4831962470110865885

/-! ## A064881.P11916801311945429659

`A002487(record[A285869(A004754(n+1))])`
-/

namespace A064881.P11916801311945429659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285869 (A004754 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A064881.P11916801311945429659

/-!
# A064882: Eisenstein array Ei(2,1).

The programs for A064882, there is no canonical definition to state claims against.
-/

/-! ## A064882.P9164178047744405788

`A070878(n)+A049456(n+1)`
-/

namespace A064882.P9164178047744405788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070878 n + A049456 (n + 1)

end

end A064882.P9164178047744405788

/-! ## A064882.P14391887062229583384

`A064884(1+n)-A070878(n)`
-/

namespace A064882.P14391887062229583384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064884 (1 + n) - A070878 n

end

end A064882.P14391887062229583384

/-! ## A064882.P11048982243644242480

`A064885(n+1)-A049456(n+1)`
-/

namespace A064882.P11048982243644242480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064885 (n + 1) - A049456 (n + 1)

end

end A064882.P11048982243644242480

/-! ## A064882.P13202338339840553797

`A049455(n+1)+2*A070878(n)`
-/

namespace A064882.P13202338339840553797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049455 (n + 1) + 2 * A070878 n

end

end A064882.P13202338339840553797

/-! ## A064882.P8149878034165650386

`2*A049456(n+1)-A049455(n+1)`
-/

namespace A064882.P8149878034165650386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A049456 (n + 1) - A049455 (n + 1)

end

end A064882.P8149878034165650386

/-! ## A064882.P16618543604716841042

`(A064884(n+1)+A049456(n+1))/2`
-/

namespace A064882.P16618543604716841042
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064884 (n + 1) + A049456 (n + 1) : ℚ) / 2

end

end A064882.P16618543604716841042

/-! ## A064882.P2174814303695618441

`A064886(n+1)-2*A049455(n+1)`
-/

namespace A064882.P2174814303695618441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064886 (n + 1) - 2 * A049455 (n + 1)

end

end A064882.P2174814303695618441

/-! ## A064882.P2340664488879086072

`3*A049456(n+1)-A064881(n+1)`
-/

namespace A064882.P2340664488879086072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A049456 (n + 1) - A064881 (n + 1)

end

end A064882.P2340664488879086072

/-! ## A064882.P5641967740612530746

`A049455(n+1)+A005843(A070878(n))`
-/

namespace A064882.P5641967740612530746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049455 (n + 1) + A005843 (A070878 n).toNat

end

end A064882.P5641967740612530746

/-! ## A064882.P16696064371165226032

`A004277(A049456(n+1))-A049455(n+1)`
-/

namespace A064882.P16696064371165226032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A049456 (n + 1)).toNat - A049455 (n + 1)

end

end A064882.P16696064371165226032

/-! ## A064882.P16192027445962013582

`A049455(n+1)+A064885(n+1)-A064881(n+1)`
-/

namespace A064882.P16192027445962013582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049455 (n + 1) + (A064885 (n + 1) - A064881 (n + 1))

end

end A064882.P16192027445962013582

/-! ## A064882.P996332564789666782

`A049456(n+1)+A064886(n+1)-A064883(n+1)`
-/

namespace A064882.P996332564789666782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049456 (n + 1) + (A064886 (n + 1) - A064883 (n + 1))

end

end A064882.P996332564789666782

/-! ## A064882.P13904021007617577524

`A064881(n+1)+A064885(n+1)-A064886(n+1)`
-/

namespace A064882.P13904021007617577524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064881 (n + 1) + (A064885 (n + 1) - A064886 (n + 1))

end

end A064882.P13904021007617577524

/-! ## A064882.P513999717436930744

`A070878(n)+A002487(A103354(n+2))`
-/

namespace A064882.P513999717436930744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070878 n + A002487 (A103354 (n + 2)).toNat

end

end A064882.P513999717436930744

/-! ## A064882.P3676988145567889812

`A288003(A088948(n+1))+A070878(n)`
-/

namespace A064882.P3676988145567889812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288003 (A088948 (n + 1)).toNat + A070878 n

end

end A064882.P3676988145567889812

/-! ## A064882.P2902271430879594032

`A002487(record[A139706(n+3)])`
-/

namespace A064882.P2902271430879594032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139706 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A064882.P2902271430879594032

/-!
# A064883: Eisenstein array Ei(1,3).

The programs for A064883, there is no canonical definition to state claims against.
-/

/-! ## A064883.P4764590384790553439

`A064886(1+n)-A070878(n)`
-/

namespace A064883.P4764590384790553439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064886 (1 + n) - A070878 n

end

end A064883.P4764590384790553439

/-! ## A064883.P17936346901984747911

`A064881(n+1)+A049455(n+1)`
-/

namespace A064883.P17936346901984747911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064881 (n + 1) + A049455 (n + 1)

end

end A064883.P17936346901984747911

/-! ## A064883.P11449858267142789881

`A070878(n)+3*A049455(n+1)`
-/

namespace A064883.P11449858267142789881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070878 n + 3 * A049455 (n + 1)

end

end A064883.P11449858267142789881

/-! ## A064883.P13236140402935728415

`A049456(n+1)+2*A049455(n+1)`
-/

namespace A064883.P13236140402935728415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049456 (n + 1) + 2 * A049455 (n + 1)

end

end A064883.P13236140402935728415

/-! ## A064883.P2288679481666843709

`2*A064881(n+1)-A049456(n+1)`
-/

namespace A064883.P2288679481666843709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A064881 (n + 1) - A049456 (n + 1)

end

end A064883.P2288679481666843709

/-! ## A064883.P5240527981426246707

`4*A049456(n+1)-A064884(n+1)`
-/

namespace A064883.P5240527981426246707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A049456 (n + 1) - A064884 (n + 1)

end

end A064883.P5240527981426246707

/-! ## A064883.P15524653511801959565

`A070878(n)+A008585(A049455(n+1))`
-/

namespace A064883.P15524653511801959565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070878 n + A008585 (A049455 (n + 1)).toNat

end

end A064883.P15524653511801959565

/-! ## A064883.P1011474826871672553

`A049456(n+1)+A005843(A049455(n+1))`
-/

namespace A064883.P1011474826871672553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049456 (n + 1) + A005843 (A049455 (n + 1)).toNat

end

end A064883.P1011474826871672553

/-! ## A064883.P2781108371280610087

`A004277(A064881(n+1))-A049456(n+1)`
-/

namespace A064883.P2781108371280610087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A064881 (n + 1)).toNat - A049456 (n + 1)

end

end A064883.P2781108371280610087

/-! ## A064883.P1519661449777512601

`A008574(A049456(n+1))-A064884(n+1)`
-/

namespace A064883.P1519661449777512601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (A049456 (n + 1)).toNat - A064884 (n + 1)

end

end A064883.P1519661449777512601

/-! ## A064883.P13982641940382162279

`A049456(n+1)+A064886(n+1)-A064882(n+1)`
-/

namespace A064883.P13982641940382162279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049456 (n + 1) + (A064886 (n + 1) - A064882 (n + 1))

end

end A064883.P13982641940382162279

/-! ## A064883.P1577401142640291712

`A288003(A088948(n+1))+2*A049455(n+1)`
-/

namespace A064883.P1577401142640291712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288003 (A088948 (n + 1)).toNat + 2 * A049455 (n + 1)

end

end A064883.P1577401142640291712

/-!
# A064884: Eisenstein array Ei(3,1).

The programs for A064884, there is no canonical definition to state claims against.
-/

/-! ## A064884.P12362039169628484527

`A070878(n)+A064882(n+1)`
-/

namespace A064884.P12362039169628484527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070878 n + A064882 (n + 1)

end

end A064884.P12362039169628484527

/-! ## A064884.P12742406260033981223

`A064885(n+1)-A049455(n+1)`
-/

namespace A064884.P12742406260033981223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064885 (n + 1) - A049455 (n + 1)

end

end A064884.P12742406260033981223

/-! ## A064884.P11466221840182964525

`A049456(1+n)+2*A070878(n)`
-/

namespace A064884.P11466221840182964525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049456 (1 + n) + 2 * A070878 n

end

end A064884.P11466221840182964525

/-! ## A064884.P6959907516844949708

`A049455(n+1)+3*A070878(n)`
-/

namespace A064884.P6959907516844949708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049455 (n + 1) + 3 * A070878 n

end

end A064884.P6959907516844949708

/-! ## A064884.P1873728949910205542

`2*A064882(n+1)-A049456(n+1)`
-/

namespace A064884.P1873728949910205542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A064882 (n + 1) - A049456 (n + 1)

end

end A064884.P1873728949910205542

/-! ## A064884.P17493349698941798821

`A049456(n+1)+A005843(A070878(n))`
-/

namespace A064884.P17493349698941798821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049456 (n + 1) + A005843 (A070878 n).toNat

end

end A064884.P17493349698941798821

/-! ## A064884.P7965823571077435488

`A049455(n+1)+A008585(A070878(n))`
-/

namespace A064884.P7965823571077435488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049455 (n + 1) + A008585 (A070878 n).toNat

end

end A064884.P7965823571077435488

/-! ## A064884.P8091057510963845355

`A004277(A064882(n+1))-A049456(n+1)`
-/

namespace A064884.P8091057510963845355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A064882 (n + 1)).toNat - A049456 (n + 1)

end

end A064884.P8091057510963845355

/-! ## A064884.P17252211913095060228

`A049456(n+1)+A064882(n+1)-A049455(n+1)`
-/

namespace A064884.P17252211913095060228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049456 (n + 1) + (A064882 (n + 1) - A049455 (n + 1))

end

end A064884.P17252211913095060228

/-! ## A064884.P15636921018308678156

`A049456(n+1)+A064885(n+1)-A064881(n+1)`
-/

namespace A064884.P15636921018308678156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049456 (n + 1) + (A064885 (n + 1) - A064881 (n + 1))

end

end A064884.P15636921018308678156

/-! ## A064884.P14141601686732893038

`A064882(n+1)+A064886(n+1)-A064883(n+1)`
-/

namespace A064884.P14141601686732893038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064882 (n + 1) + (A064886 (n + 1) - A064883 (n + 1))

end

end A064884.P14141601686732893038

/-! ## A064884.P1950984978284393952

`A288003(A088948(n+1))+2*A070878(n)`
-/

namespace A064884.P1950984978284393952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288003 (A088948 (n + 1)).toNat + 2 * A070878 n

end

end A064884.P1950984978284393952

/-! ## A064884.P2184110800056530065

`A288003(A088948(n+1))+A005843(A070878(n))`
-/

namespace A064884.P2184110800056530065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288003 (A088948 (n + 1)).toNat + A005843 (A070878 n).toNat

end

end A064884.P2184110800056530065

/-!
# A064885: Eisenstein array Ei(3,2).

The programs for A064885, there is no canonical definition to state claims against.
-/

/-! ## A064885.P11658237201478481969

`A064882(n+1)+A049456(n+1)`
-/

namespace A064885.P11658237201478481969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064882 (n + 1) + A049456 (n + 1)

end

end A064885.P11658237201478481969

/-! ## A064885.P4797707547206707167

`A064884(1+n)+A049455(n+1)`
-/

namespace A064885.P4797707547206707167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064884 (1 + n) + A049455 (n + 1)

end

end A064885.P4797707547206707167

/-! ## A064885.P15520492001319118668

`A070878(n)+2*A049456(n+1)`
-/

namespace A064885.P15520492001319118668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070878 n + 2 * A049456 (n + 1)

end

end A064885.P15520492001319118668

/-! ## A064885.P2885545814343528526

`A064881(n+1)+2*A070878(n)`
-/

namespace A064885.P2885545814343528526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064881 (n + 1) + 2 * A070878 n

end

end A064885.P2885545814343528526

/-! ## A064885.P166269978329676522

`2*A064882(n+1)-A070878(n)`
-/

namespace A064885.P166269978329676522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A064882 (n + 1) - A070878 n

end

end A064885.P166269978329676522

/-! ## A064885.P10245006702493960234

`3*A049456(n+1)-A049455(n+1)`
-/

namespace A064885.P10245006702493960234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A049456 (n + 1) - A049455 (n + 1)

end

end A064885.P10245006702493960234

/-! ## A064885.P7440582332757638666

`4*A049456(n+1)-A064881(n+1)`
-/

namespace A064885.P7440582332757638666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A049456 (n + 1) - A064881 (n + 1)

end

end A064885.P7440582332757638666

/-! ## A064885.P9187482001447826914

`5*A049456(n+1)-A064886(n+1)`
-/

namespace A064885.P9187482001447826914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A049456 (n + 1) - A064886 (n + 1)

end

end A064885.P9187482001447826914

/-! ## A064885.P5827408448243758923

`A070878(n)+A004277(A049456(n+1))`
-/

namespace A064885.P5827408448243758923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070878 n + A004277 (A049456 (n + 1)).toNat

end

end A064885.P5827408448243758923

/-! ## A064885.P6808063093111501685

`A004277(A064882(n+1))-A070878(n)`
-/

namespace A064885.P6808063093111501685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A064882 (n + 1)).toNat - A070878 n

end

end A064885.P6808063093111501685

/-! ## A064885.P11357146532222319469

`A064881(n+1)+A064884(n+1)-A049456(n+1)`
-/

namespace A064885.P11357146532222319469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064881 (n + 1) + (A064884 (n + 1) - A049456 (n + 1))

end

end A064885.P11357146532222319469

/-! ## A064885.P17782325708235857900

`A064883(n+1)+A064884(n+1)-A064881(n+1)`
-/

namespace A064885.P17782325708235857900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064883 (n + 1) + (A064884 (n + 1) - A064881 (n + 1))

end

end A064885.P17782325708235857900

/-! ## A064885.P12080958888601610408

`A064882(n+1)+A064886(n+1)-A064881(n+1)`
-/

namespace A064885.P12080958888601610408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064882 (n + 1) + (A064886 (n + 1) - A064881 (n + 1))

end

end A064885.P12080958888601610408

/-!
# A064886: Eisenstein array Ei(2,3).

The programs for A064886, there is no canonical definition to state claims against.
-/

/-! ## A064886.P14019667484050889425

`A070878(n)+A064883(n+1)`
-/

namespace A064886.P14019667484050889425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070878 n + A064883 (n + 1)

end

end A064886.P14019667484050889425

/-! ## A064886.P13692157665085728333

`A064881(1+n)+A049456(n+1)`
-/

namespace A064886.P13692157665085728333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064881 (1 + n) + A049456 (n + 1)

end

end A064886.P13692157665085728333

/-! ## A064886.P3279706286773908345

`3*A049456(n+1)-A070878(n)`
-/

namespace A064886.P3279706286773908345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A049456 (n + 1) - A070878 n

end

end A064886.P3279706286773908345

/-! ## A064886.P9823799664645572887

`A049455(n+1)+2*A049456(n+1)`
-/

namespace A064886.P9823799664645572887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049455 (n + 1) + 2 * A049456 (n + 1)

end

end A064886.P9823799664645572887

/-! ## A064886.P7681085623229315845

`A064882(n+1)+2*A049455(n+1)`
-/

namespace A064886.P7681085623229315845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064882 (n + 1) + 2 * A049455 (n + 1)

end

end A064886.P7681085623229315845

/-! ## A064886.P14939411696502652713

`2*A064881(n+1)-A049455(n+1)`
-/

namespace A064886.P14939411696502652713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A064881 (n + 1) - A049455 (n + 1)

end

end A064886.P14939411696502652713

/-! ## A064886.P6857839657471649843

`3*A064881(n+1)-A064883(n+1)`
-/

namespace A064886.P6857839657471649843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A064881 (n + 1) - A064883 (n + 1)

end

end A064886.P6857839657471649843

/-! ## A064886.P11499000333255710072

`4*A049456(n+1)-A064882(n+1)`
-/

namespace A064886.P11499000333255710072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A049456 (n + 1) - A064882 (n + 1)

end

end A064886.P11499000333255710072

/-! ## A064886.P6802028095761824892

`A049455(n+1)+A004277(A049456(n+1))`
-/

namespace A064886.P6802028095761824892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049455 (n + 1) + A004277 (A049456 (n + 1)).toNat

end

end A064886.P6802028095761824892

/-! ## A064886.P14237701114746553310

`A064882(n+1)+A005843(A049455(n+1))`
-/

namespace A064886.P14237701114746553310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064882 (n + 1) + A005843 (A049455 (n + 1)).toNat

end

end A064886.P14237701114746553310

/-! ## A064886.P14146941250063111954

`A064882(n+1)+A064883(n+1)-A049456(n+1)`
-/

namespace A064886.P14146941250063111954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064882 (n + 1) + (A064883 (n + 1) - A049456 (n + 1))

end

end A064886.P14146941250063111954

/-!
# A064887: Period of continued fraction for sqrt(14)*n.

The programs for A064887, there is no canonical definition to state claims against.
-/

/-! ## A064887.P18137675582560989917

`A003285(14*(n+1)²)`
-/

namespace A064887.P18137675582560989917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (14 * (n + 1) ^ 2)

end

end A064887.P18137675582560989917

/-! ## A064887.P2168674646886190419

`A097853(14*(n+1)²)`
-/

namespace A064887.P2168674646886190419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097853 (14 * (n + 1) ^ 2)

end

end A064887.P2168674646886190419

/-! ## A064887.P1972136432575566341

`A067280(14*(n+1)²)-1`
-/

namespace A064887.P1972136432575566341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067280 (14 * (n + 1) ^ 2) - 1

end

end A064887.P1972136432575566341

/-!
# A064888: Numerators of partial sums of 1/A051451.

The programs for A064888, there is no canonical definition to state claims against.
-/

/-! ## A064888.P6755726184901216804

`∑[floor(A245939(n!)/3)]`
-/

namespace A064888.P6755726184901216804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A245939 (Nat.factorial n) : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A064888.P6755726184901216804

/-!
# A064889: Denominators of partial sums of reciprocals of A051451 (A051451 includes lcm(1,...,x), x=power of prime from A000961 and also contains 1).

The programs for A064889, there is no canonical definition to state claims against.
-/

/-! ## A064889.P11638900339960125239

`A090951(A082743(n))/A076839(n+1)`
-/

namespace A064889.P11638900339960125239
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090951 (A082743 n).toNat : ℚ) / (A076839 (n + 1) : ℚ)

end

end A064889.P11638900339960125239

/-! ## A064889.P11246895620013846548

`A090951(A082743(n))/A092542(n+1)`
-/

namespace A064889.P11246895620013846548
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090951 (A082743 n).toNat : ℚ) / (A092542 (n + 1) : ℚ)

end

end A064889.P11246895620013846548

/-! ## A064889.P8989966580913591317

`A094307(∑[A007359(3*(n+1))])`
-/

namespace A064889.P8989966580913591317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007359 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094307 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A064889.P8989966580913591317

/-!
# A064891: "Binary potency" of n: length of shortest blocks of 0's inserted between the bits of n required to "dilute" it into a nonprime.

The programs for A064891, there is no canonical definition to state claims against.
-/

/-! ## A064891.P14520282786012641836

`A050605(A065089(A266193(n))+A061142(n+1))`
-/

namespace A064891.P14520282786012641836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050605 (A065089 (A266193 n).toNat + A061142 (n + 1)).toNat

end

end A064891.P14520282786012641836

/-! ## A064891.P16769972245702933464

`A010051(n+1)*A345116(A160001(n+1))`
-/

namespace A064891.P16769972245702933464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n + 1) * A345116 (A160001 (n + 1)).toNat

end

end A064891.P16769972245702933464

/-! ## A064891.P17702707683601896503

`A010051(n+1)*A102523(A202268(n+1))`
-/

namespace A064891.P17702707683601896503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n + 1) * A102523 (A202268 (n + 1)).toNat

end

end A064891.P17702707683601896503

/-! ## A064891.P3666547226713723720

`A124765(A010051(n+1)*A134421(2*(n+1)))`
-/

namespace A064891.P3666547226713723720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124765 (A010051 (n + 1) * A134421 (2 * (n + 1))).toNat

end

end A064891.P3666547226713723720

/-! ## A064891.P9895717113414353283

`A010051(n+1)*A066099(A066884(3*(n+1)))`
-/

namespace A064891.P9895717113414353283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n + 1) * A066099 (A066884 (3 * (n + 1))).toNat

end

end A064891.P9895717113414353283

/-!
# A064892: "Binary potency" of n-th prime p: length of shortest blocks of 0's inserted between the bits of p required to "dilute" it into a nonprime.

The programs for A064892, there is no canonical definition to state claims against.
-/

/-! ## A064892.P4528906643084670129

`A064891(Δ[A007504(n)])`
-/

namespace A064892.P4528906643084670129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064891 (f1 (n + 1) - f1 n).toNat

end

end A064892.P4528906643084670129

/-!
# A064893: Smallest number with "binary potency" of n. Blocks of at least n 0's must be inserted between the bits of a(n) to "dilute" it into a nonprime.

The programs for A064893, there is no canonical definition to state claims against.
-/

/-! ## A064893.P15334899046977474021

`A115972(a(n-2))` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A064893.P15334899046977474021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  A115972 (a (n - 2)).toNat

end

end A064893.P15334899046977474021

/-!
# A064894: Binary dilution of n. GCD of exponents in binary expansion of n.

The programs for A064894, the canonical program `A064894.P11778441932188558359` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A064894 has offset 0).

The definition of A064894 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A064894.P11778441932188558359

`gcd(-a(and(n, n-1)), A007814(n))` with `a(0)=0`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A064894

/-- `gcd(-a(and(n, n-1)), A007814(n))` -/
def P11778441932188558359.Spec : Prop :=
  ∀ n, (P11778441932188558359.a n : ℤ) = A064894 n

theorem P11778441932188558359.correct : P11778441932188558359.Spec := by
  intro n
  simp only [A064894]

end A064894

/-! ## A064894.P4368989427160948085

`A356352(A292600(n))`
-/

namespace A064894.P4368989427160948085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356352 (A292600 n).toNat

end

end A064894.P4368989427160948085

namespace A064894

/-- `A356352(A292600(n))` -/
def P4368989427160948085.Spec : Prop :=
  ∀ n, P4368989427160948085.a n = A064894 n

end A064894

/-! ## A064894.P4148618954422768095

`gcd(a(A164089(2*n)), A000523(n))` with `a(0)=0`
-/

namespace A064894.P4148618954422768095
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Int.gcd (a (A164089 (2 * n)).toNat : ℤ) (A000523 n)

end

end A064894.P4148618954422768095

namespace A064894

/-- `gcd(a(A164089(2*n)), A000523(n))` -/
def P4148618954422768095.Spec : Prop :=
  ∀ n, (P4148618954422768095.a n : ℤ) = A064894 n

end A064894

/-! ## A064894.P5701851761079720619

`gcd(a(and(n, n-1)), A262557(n))` with `a(0)=0`
-/

namespace A064894.P5701851761079720619
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Int.gcd (a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat : ℤ) (A262557 n)

end

end A064894.P5701851761079720619

namespace A064894

/-- `gcd(a(and(n, n-1)), A262557(n))` -/
def P5701851761079720619.Spec : Prop :=
  ∀ n, (P5701851761079720619.a n : ℤ) = A064894 n

end A064894

/-! ## A064894.P13309047595397321278

`A052409(A057335(A004526(n)))`
-/

namespace A064894.P13309047595397321278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052409 (A057335 (A004526 n).toNat).toNat

end

end A064894.P13309047595397321278

namespace A064894

/-- `A052409(A057335(A004526(n)))` -/
def P13309047595397321278.Spec : Prop :=
  ∀ n, P13309047595397321278.a n = A064894 n

end A064894

/-! ## A064894.P15772146300367335575

`A158378(A057335(floor(n/2)))`
-/

namespace A064894.P15772146300367335575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158378 (A057335 ⌊(n : ℚ) / 2⌋.toNat).toNat

end

end A064894.P15772146300367335575

namespace A064894

/-- `A158378(A057335(floor(n/2)))` -/
def P15772146300367335575.Spec : Prop :=
  ∀ n, P15772146300367335575.a n = A064894 n

end A064894

/-! ## A064894.P13165596012212942427

`A052409(A334031(floor(n/2)))`
-/

namespace A064894.P13165596012212942427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052409 (A334031 ⌊(n : ℚ) / 2⌋.toNat).toNat

end

end A064894.P13165596012212942427

namespace A064894

/-- `A052409(A334031(floor(n/2)))` -/
def P13165596012212942427.Spec : Prop :=
  ∀ n, P13165596012212942427.a n = A064894 n

end A064894

/-! ## A064894.P5969475588578637880

`A289508(A019565(floor(n/2)))`
-/

namespace A064894.P5969475588578637880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289508 (A019565 ⌊(n : ℚ) / 2⌋.toNat).toNat

end

end A064894.P5969475588578637880

namespace A064894

/-- `A289508(A019565(floor(n/2)))` -/
def P5969475588578637880.Spec : Prop :=
  ∀ n, P5969475588578637880.a n = A064894 n

end A064894

/-!
# A064895: Binary concentration of n. Replace 2^e_k with 2^(e_k/g(n)) in binary expansion of n, where g(n) = GCD of exponents e_k = A064894(n).

The programs for A064895, there is no canonical definition to state claims against.
-/

/-! ## A064895.P13576131274129368937

`n-A175917(n)%A068150(n+1)`
-/

namespace A064895.P13576131274129368937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.tmod (A175917 n) (A068150 (n + 1))

end

end A064895.P13576131274129368937

/-! ## A064895.P13281737453839184579

`A000007(A175941(n))+n-A175917(n)`
-/

namespace A064895.P13281737453839184579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A175941 n).toNat + (n : ℤ) - A175917 n

end

end A064895.P13281737453839184579

/-! ## A064895.P7435714555874310800

`A001222(2^n)-A175917(n)`
-/

namespace A064895.P7435714555874310800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (2 ^ n) - A175917 n

end

end A064895.P7435714555874310800

/-! ## A064895.P4619664445544336962

`A052409(2^n)-A175917(n)`
-/

namespace A064895.P4619664445544336962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052409 (2 ^ n) - A175917 n

end

end A064895.P4619664445544336962

/-! ## A064895.P1868805832340238687

`n-A175917(A001222(A000079(n)))`
-/

namespace A064895.P1868805832340238687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A175917 (A001222 (A000079 n).toNat).toNat

end

end A064895.P1868805832340238687

/-!
# A064896: Numbers of the form (2^(m*r)-1)/(2^r-1) for positive integers m, r.

The programs for A064896, there is no canonical definition to state claims against.
-/

/-! ## A064896.P17905529591209888482

`∩[A235264(n+1), A330220(n+1)]`
-/

namespace A064896.P17905529591209888482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235264 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330220 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064896.P17905529591209888482

/-! ## A064896.P15776237243790954472

`∩[A235264(n+1), A295235(n+1)]`
-/

namespace A064896.P15776237243790954472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235264 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295235 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064896.P15776237243790954472

/-! ## A064896.P14720598072903730031

`∩[A235264(n+1), A333762(n+1)]`
-/

namespace A064896.P14720598072903730031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235264 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333762 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064896.P14720598072903730031

/-! ## A064896.P27176434272060285

`∩[A164713(n+1), A390211(n+1)]`
-/

namespace A064896.P27176434272060285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164713 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390211 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064896.P27176434272060285

/-! ## A064896.P3838808409156436507

`∩[A235264(n+1), A390211(n+1)]`
-/

namespace A064896.P3838808409156436507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235264 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390211 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064896.P3838808409156436507

/-! ## A064896.P9121780664414145980

`∩[A295235(n+1), A390211(n+1)]`
-/

namespace A064896.P9121780664414145980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390211 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064896.P9121780664414145980

/-! ## A064896.P10592233002176583258

`∩[A330220(n+1), A390211(n+1)]`
-/

namespace A064896.P10592233002176583258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330220 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390211 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064896.P10592233002176583258

/-! ## A064896.P159737507809602926

`∩[A333762(n+1), A390211(n+1)]`
-/

namespace A064896.P159737507809602926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333762 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390211 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064896.P159737507809602926

/-! ## A064896.P10069100823274840100

`∩[A006995(n+1), A330220(n+1)]`
-/

namespace A064896.P10069100823274840100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006995 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330220 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064896.P10069100823274840100

/-! ## A064896.P7259257575196478322

`∩[A006995(n+1), A390211(n+1)]`
-/

namespace A064896.P7259257575196478322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006995 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390211 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064896.P7259257575196478322

/-!
# A064897: Period of continued fraction for sqrt(15)*n.

The programs for A064897, there is no canonical definition to state claims against.
-/

/-! ## A064897.P16030230652066700322

`A003285(15*(n+1)²)`
-/

namespace A064897.P16030230652066700322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (15 * (n + 1) ^ 2)

end

end A064897.P16030230652066700322

/-! ## A064897.P16361990435856459695

`A097853(15*(n+1)²)`
-/

namespace A064897.P16361990435856459695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097853 (15 * (n + 1) ^ 2)

end

end A064897.P16361990435856459695

/-! ## A064897.P12443339668147646565

`A067280(15*(n+1)²)-1`
-/

namespace A064897.P12443339668147646565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067280 (15 * (n + 1) ^ 2) - 1

end

end A064897.P12443339668147646565

/-!
# A064898: Stirling transform of derangements numbers.

The programs for A064898, there is no canonical definition to state claims against.
-/

/-! ## A064898.P4201636572357787836

`A331796(n)+A000587(n)`
-/

namespace A064898.P4201636572357787836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331796 n + A000587 n

end

end A064898.P4201636572357787836

/-! ## A064898.P16523819230220707562

`A331796(n)+A292894(A000096(n))`
-/

namespace A064898.P16523819230220707562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331796 n + A292894 (A000096 n).toNat

end

end A064898.P16523819230220707562

/-! ## A064898.P4336054655927384688

`A331796(n)+A292861(A034856(n+1))`
-/

namespace A064898.P4336054655927384688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331796 n + A292861 (A034856 (n + 1)).toNat

end

end A064898.P4336054655927384688

/-! ## A064898.P4750786873756396835

`A331796(n)+A293015(A347553(n+3))`
-/

namespace A064898.P4750786873756396835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331796 n + A293015 (A347553 (n + 3)).toNat

end

end A064898.P4750786873756396835

/-! ## A064898.P10980344247221925726

`A331796(n)+A247108(A000217(n))`
-/

namespace A064898.P10980344247221925726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331796 n + A247108 (A000217 n).toNat

end

end A064898.P10980344247221925726

/-!
# A064899: Numbers that are of the form pq where p and q are distinct primes that are the orders of non-Abelian groups.

The programs for A064899, there is no canonical definition to state claims against.
-/

/-! ## A064899.P13569156135611115066

`filter[A054395(n+1), A354927(#)]`
-/

namespace A064899.P13569156135611115066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354927 (f1 j).toNat = 1) n)

end

end A064899.P13569156135611115066

/-! ## A064899.P722231775510977219

`filter[A350586(n+1), A354927(#)]`
-/

namespace A064899.P722231775510977219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350586 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354927 (f1 j).toNat = 1) n)

end

end A064899.P722231775510977219

/-! ## A064899.P17960461412672349212

`filter[A350586(n+1), A064911(#)]`
-/

namespace A064899.P17960461412672349212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350586 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A064899.P17960461412672349212

/-! ## A064899.P9010179940203458114

`filter[A054395(n+1), A280710(#)]`
-/

namespace A064899.P9010179940203458114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A280710 (f1 j).toNat = 1) n)

end

end A064899.P9010179940203458114

/-! ## A064899.P16169843151296224134

`filter[A054395(n+1), A353471(#)]`
-/

namespace A064899.P16169843151296224134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353471 (f1 j).toNat = 1) n)

end

end A064899.P16169843151296224134

/-! ## A064899.P7678153623427448308

`filter[A054395(n+1), A353788(#)]`
-/

namespace A064899.P7678153623427448308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353788 (f1 j).toNat = 1) n)

end

end A064899.P7678153623427448308

/-! ## A064899.P6023891473663384399

`filter[A350586(n+1), A101040(#)]`
-/

namespace A064899.P6023891473663384399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350586 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A101040 (f1 j).toNat = 1) n)

end

end A064899.P6023891473663384399

/-! ## A064899.P1143748228752368379

`filter[A350586(n+1), A123927(#)]`
-/

namespace A064899.P1143748228752368379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350586 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A123927 (f1 j).toNat = 1) n)

end

end A064899.P1143748228752368379

/-! ## A064899.P2648362200354244286

`filter[A350586(n+1), A280710(#)]`
-/

namespace A064899.P2648362200354244286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350586 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A280710 (f1 j).toNat = 1) n)

end

end A064899.P2648362200354244286

/-! ## A064899.P17479633392480172824

`filter[A350586(n+1), A353471(#)]`
-/

namespace A064899.P17479633392480172824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350586 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353471 (f1 j).toNat = 1) n)

end

end A064899.P17479633392480172824

/-! ## A064899.P12692644779914639039

`filter[A350586(n+1), A353788(#)]`
-/

namespace A064899.P12692644779914639039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350586 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353788 (f1 j).toNat = 1) n)

end

end A064899.P12692644779914639039

/-! ## A064899.P14199972601540952496

`filter[A350586(n+1), A353799(#)]`
-/

namespace A064899.P14199972601540952496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350586 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353799 (f1 j).toNat = 1) n)

end

end A064899.P14199972601540952496

/-! ## A064899.P9625586914780793892

`∩[A006881(n+1), A054395(n+1)]`
-/

namespace A064899.P9625586914780793892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006881 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064899.P9625586914780793892

/-! ## A064899.P8140957926023238058

`∩[A054395(n+1), A068993(n+1)]`
-/

namespace A064899.P8140957926023238058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068993 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064899.P8140957926023238058

/-! ## A064899.P7855074430386808484

`∩[A007422(n+1), A054395(n+1)]`
-/

namespace A064899.P7855074430386808484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007422 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064899.P7855074430386808484

/-! ## A064899.P5549852866089327929

`∩[A030513(n+1), A054395(n+1)]`
-/

namespace A064899.P5549852866089327929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030513 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A064899.P5549852866089327929

/-! ## A064899.P16636012330483880893

`filter[A342256(n+1), A280710(#)]`
-/

namespace A064899.P16636012330483880893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342256 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A280710 (f1 j).toNat = 1) n)

end

end A064899.P16636012330483880893

/-! ## A064899.P13673552512402353510

`filter[A394433(n+1), A280710(#)]`
-/

namespace A064899.P13673552512402353510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394433 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A280710 (f1 j).toNat = 1) n)

end

end A064899.P13673552512402353510

/-! ## A064899.P7453774869636955469

`filter[A394433(n+1), A353471(#)]`
-/

namespace A064899.P7453774869636955469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394433 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353471 (f1 j).toNat = 1) n)

end

end A064899.P7453774869636955469

/-! ## A064899.P295159328899743098

`filter[A394433(n+1), A353788(#)]`
-/

namespace A064899.P295159328899743098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394433 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353788 (f1 j).toNat = 1) n)

end

end A064899.P295159328899743098

