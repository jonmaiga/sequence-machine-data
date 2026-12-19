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
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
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
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A162501: Lexicographically earliest permutation of the natural numbers such that in decimal representation the initial digit for each term is equal to the last nonzero digit of its predecessor; a(1)=1.

The programs for A162501, there is no canonical definition to state claims against.
-/

/-! ## A162501.P10760105632491494389

`fo[A162502(n+1)-1]+1`
-/

namespace A162501.P10760105632491494389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162502 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A162501.P10760105632491494389

/-! ## A162501.P6371405148126037471

`A162502(A162503(1+n))`
-/

namespace A162501.P6371405148126037471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162502 (A162503 (1 + n)).toNat

end

end A162501.P6371405148126037471

/-!
# A162502: Inverse permutation to A162501.

The programs for A162502, there is no canonical definition to state claims against.
-/

/-! ## A162502.P7188370231361166399

`fo[A162501(n+1)-1]+1`
-/

namespace A162502.P7188370231361166399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162501 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A162502.P7188370231361166399

/-! ## A162502.P5934312663895322973

`A162501(A162504(n+1))`
-/

namespace A162502.P5934312663895322973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162501 (A162504 (n + 1)).toNat

end

end A162502.P5934312663895322973

/-! ## A162502.P9906424130415811877

`A162504(A162501(n+1))`
-/

namespace A162502.P9906424130415811877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162504 (A162501 (n + 1)).toNat

end

end A162502.P9906424130415811877

/-!
# A162503: A162501(A162501(n)).

The programs for A162503, there is no canonical definition to state claims against.
-/

/-! ## A162503.P14532386705534274522

`A162501(A162501(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A162503.P14532386705534274522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162501 (A162501 (n + 1)).toNat

end

end A162503.P14532386705534274522

/-!
# A162504: A162502(A162502(n)).

The programs for A162504, there is no canonical definition to state claims against.
-/

/-! ## A162504.P6615040290321420206

`A162502(A162502(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A162504.P6615040290321420206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162502 (A162502 (n + 1)).toNat

end

end A162504.P6615040290321420206

/-! ## A162504.P8804685019485781544

`fo[A162503(n+1)-1]+1`
-/

namespace A162504.P8804685019485781544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162503 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A162504.P8804685019485781544

/-!
# A162507: Triangle read by rows, finite differences of an array generated by an infinite product (Cf. A162506).

The programs for A162507, there is no canonical definition to state claims against.
-/

/-! ## A162507.P966436163988059592

`A162590(A055645(n))+A077028(n+1)`
-/

namespace A162507.P966436163988059592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162590 (A055645 n).toNat + A077028 (n + 1)

end

end A162507.P966436163988059592

/-! ## A162507.P5073122172947048897

`A338138(A104259(n))`
-/

namespace A162507.P5073122172947048897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338138 (A104259 n).toNat

end

end A162507.P5073122172947048897

/-! ## A162507.P8774061806118214495

`(A132623(n)+1)%p?[A323718(n)]`
-/

namespace A162507.P8774061806118214495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323718 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A132623 n + 1) (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A162507.P8774061806118214495

/-! ## A162507.P17802283835536946957

`A002260(n+2)^A209918(2^(C(comp[∑[n]]-n, 2)-n))`
-/

namespace A162507.P17802283835536946957
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002260 (n + 2) : ℚ) ^ (A209918 (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ) : ℤ))).toNat : ℤ)

end

end A162507.P17802283835536946957

/-! ## A162507.P9495523470210206651

`A262988(A317716(n+2))^A317756(n+1)`
-/

namespace A162507.P9495523470210206651
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A262988 (A317716 (n + 2)).toNat : ℚ) ^ (A317756 (n + 1) : ℤ)

end

end A162507.P9495523470210206651

/-!
# A162508: A binomial sum of powers related to the Bernoulli numbers, triangular array read by rows.

The programs for A162508, the canonical program `A162508.P11482251332756433851` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162508 has offset 1).

The definition of A162508 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162508.P11482251332756433851

`(col(n)+2)*T(n-1,k)-(col(n)+1)*T(n-1,k-1)` with `a(0)=-1`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A162508

/-- `(col(n)+2)*T(n-1,k)-(col(n)+1)*T(n-1,k-1)` -/
def P11482251332756433851.Spec : Prop :=
  ∀ n, P11482251332756433851.a n = A162508 (n + 1)

theorem P11482251332756433851.correct : P11482251332756433851.Spec := by
  intro n
  simp only [A162508, Nat.add_sub_cancel]

end A162508

/-! ## A162508.P4610677110026702457

`Δ[(T(n-1,k)-T(n-1,k-1))*A002260(n+1)]` with `a(0)=1, a(1)=0`
-/

namespace A162508.P4610677110026702457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  (SequenceMachineLib.triUp f1 n - SequenceMachineLib.triUpLeft f1 n) * A002260 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162508.P4610677110026702457

namespace A162508

/-- `Δ[(T(n-1,k)-T(n-1,k-1))*A002260(n+1)]` -/
def P4610677110026702457.Spec : Prop :=
  ∀ n, P4610677110026702457.a n = A162508 (n + 1)

end A162508

/-! ## A162508.P1753228597495830488

`A038608(col(n)+1)*A038719(n)`
-/

namespace A162508.P1753228597495830488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038608 (SequenceMachineLib.triCol n + 1) * A038719 n

end

end A162508.P1753228597495830488

namespace A162508

/-- `A038608(col(n)+1)*A038719(n)` -/
def P1753228597495830488.Spec : Prop :=
  ∀ n, P1753228597495830488.a n = A162508 (n + 1)

end A162508

/-! ## A162508.P4467624103910595748

`A038608(A002260(1+n))*A038719(n)`
-/

namespace A162508.P4467624103910595748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038608 (A002260 (1 + n)).toNat * A038719 n

end

end A162508.P4467624103910595748

namespace A162508

/-- `A038608(A002260(1+n))*A038719(n)` -/
def P4467624103910595748.Spec : Prop :=
  ∀ n, P4467624103910595748.a n = A162508 (n + 1)

end A162508

/-! ## A162508.P2638972551936885760

`A033999(A002260(n+1))*A199400(n)`
-/

namespace A162508.P2638972551936885760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A002260 (n + 1)).toNat * A199400 n

end

end A162508.P2638972551936885760

namespace A162508

/-- `A033999(A002260(n+1))*A199400(n)` -/
def P2638972551936885760.Spec : Prop :=
  ∀ n, P2638972551936885760.a n = A162508 (n + 1)

end A162508

/-! ## A162508.P380638891644187472

`A033999(A133819(n+1))*A199400(n)`
-/

namespace A162508.P380638891644187472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A133819 (n + 1)).toNat * A199400 n

end

end A162508.P380638891644187472

namespace A162508

/-- `A033999(A133819(n+1))*A199400(n)` -/
def P380638891644187472.Spec : Prop :=
  ∀ n, P380638891644187472.a n = A162508 (n + 1)

end A162508

/-! ## A162508.P14305495861771796600

`A033999(A002260(n+1))*A166350(n+1)*A143494(n+2)`
-/

namespace A162508.P14305495861771796600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A002260 (n + 1)).toNat * A166350 (n + 1) * A143494 (n + 2)

end

end A162508.P14305495861771796600

namespace A162508

/-- `A033999(A002260(n+1))*A166350(n+1)*A143494(n+2)` -/
def P14305495861771796600.Spec : Prop :=
  ∀ n, P14305495861771796600.a n = A162508 (n + 1)

end A162508

/-!
# A162509: Row sums of the absolute values of a triangular array related to the Bernoulli numbers.

The programs for A162509, the canonical program `A162509.P9769521892284274763` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162509 has offset 0).

The definition of A162509 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A335461, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A162509.P9769521892284274763

`∑{#}[n, A335461(C(n+1, 2)+#)*2^(n-#)]`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A162509

/-- `∑{#}[n, A335461(C(n+1, 2)+#)*2^(n-#)]` -/
def P9769521892284274763.Spec : Prop :=
  ∀ n, P9769521892284274763.a n = (A162509 n : ℚ)

end A162509

/-! ## A162509.P15009819897935263211

`Δ[A129062(1+∑[n])]`
-/

namespace A162509.P15009819897935263211
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129062 (1 + ∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162509.P15009819897935263211

namespace A162509

/-- `Δ[A129062(1+∑[n])]` -/
def P15009819897935263211.Spec : Prop :=
  ∀ n, P15009819897935263211.a n = A162509 n

end A162509

/-! ## A162509.P6055200856786331625

`abs(Δ[A000629(abs(1-n))])`
-/

namespace A162509.P6055200856786331625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000629 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A162509.P6055200856786331625

namespace A162509

/-- `abs(Δ[A000629(abs(1-n))])` -/
def P6055200856786331625.Spec : Prop :=
  ∀ n, P6055200856786331625.a n = A162509 n

end A162509

/-! ## A162509.P7133881125740036523

`A073146(lt[A078812(n+1), 3])`
-/

namespace A162509.P7133881125740036523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078812 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073146 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A162509.P7133881125740036523

namespace A162509

/-- `A073146(lt[A078812(n+1), 3])` -/
def P7133881125740036523.Spec : Prop :=
  ∀ n, P7133881125740036523.a n = A162509 n

end A162509

/-! ## A162509.P1618694180601803662

`A000629(n)-A129062(A000124(n))`
-/

namespace A162509.P1618694180601803662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000629 n - A129062 (A000124 n).toNat

end

end A162509.P1618694180601803662

namespace A162509

/-- `A000629(n)-A129062(A000124(n))` -/
def P1618694180601803662.Spec : Prop :=
  ∀ n, P1618694180601803662.a n = A162509 n

end A162509

/-! ## A162509.P8475306642685125625

`A002050(n)+1-A129062(A000124(n))`
-/

namespace A162509.P8475306642685125625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002050 n + (1 - A129062 (A000124 n).toNat)

end

end A162509.P8475306642685125625

namespace A162509

/-- `A002050(n)+1-A129062(A000124(n))` -/
def P8475306642685125625.Spec : Prop :=
  ∀ n, P8475306642685125625.a n = A162509 n

end A162509

/-! ## A162509.P11821920458376098603

`A054255(∑[n+1])-A129062(A000124(n))`
-/

namespace A162509.P11821920458376098603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054255 (∑ j ∈ Finset.range (n + 1), f1 j) - A129062 (A000124 n).toNat

end

end A162509.P11821920458376098603

namespace A162509

/-- `A054255(∑[n+1])-A129062(A000124(n))` -/
def P11821920458376098603.Spec : Prop :=
  ∀ n, P11821920458376098603.a n = A162509 n

end A162509

/-!
# A162510: Dirichlet inverse of A076479.

The programs for A162510, the canonical program `A162510.P14867611667462240532` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162510 has offset 1).

The definition of A162510 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162510.P14867611667462240532

`2^A046660(n+1)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A162510

/-- `2^A046660(n+1)` -/
def P14867611667462240532.Spec : Prop :=
  ∀ n, P14867611667462240532.a n = (A162510 (n + 1) : ℚ)

end A162510

/-! ## A162510.P17664244348923925157

`A061142(n+1)/A034444(n+1)`
-/

namespace A162510.P17664244348923925157
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061142 (n + 1) : ℚ) / (A034444 (n + 1) : ℚ)

end

end A162510.P17664244348923925157

namespace A162510

/-- `A061142(n+1)/A034444(n+1)` -/
def P17664244348923925157.Spec : Prop :=
  ∀ n, P17664244348923925157.a n = (A162510 (n + 1) : ℚ)

end A162510

/-! ## A162510.P2299712543228400827

`2^(A001222(n+1)-A001221(n+1))`
-/

namespace A162510.P2299712543228400827
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001222 (n + 1) - A001221 (n + 1) : ℤ)

end

end A162510.P2299712543228400827

namespace A162510

/-- `2^(A001222(n+1)-A001221(n+1))` -/
def P2299712543228400827.Spec : Prop :=
  ∀ n, P2299712543228400827.a n = (A162510 (n + 1) : ℚ)

end A162510

/-! ## A162510.P13109207876489899243

`∑{d}[n+1, A008683(#)*2^A001222((n+1)/#)]`
-/

namespace A162510.P13109207876489899243
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A008683 d : ℚ) * (2 : ℚ) ^ (A001222 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat : ℤ)

end

end A162510.P13109207876489899243

namespace A162510

/-- `∑{d}[n+1, A008683(#)*2^A001222((n+1)/#)]` -/
def P13109207876489899243.Spec : Prop :=
  ∀ n, P13109207876489899243.a n = (A162510 (n + 1) : ℚ)

end A162510

/-! ## A162510.P6307975799726251350

`2^∑{e}[1+n, #-1]`
-/

namespace A162510.P6307975799726251350
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ p ∈ Nat.primeFactors (f1 n), ((Nat.factorization (f1 n) p : ℤ) - 1) : ℤ)

end

end A162510.P6307975799726251350

namespace A162510

/-- `2^∑{e}[1+n, #-1]` -/
def P6307975799726251350.Spec : Prop :=
  ∀ n, P6307975799726251350.a n = (A162510 (n + 1) : ℚ)

end A162510

/-! ## A162510.P6644668193737164320

`∏{e}[n+1, 2^(#-1)]`
-/

namespace A162510.P6644668193737164320
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (2 : ℚ) ^ ((Nat.factorization (f1 n) p : ℤ) - 1 : ℤ)

end

end A162510.P6644668193737164320

namespace A162510

/-- `∏{e}[n+1, 2^(#-1)]` -/
def P6644668193737164320.Spec : Prop :=
  ∀ n, P6644668193737164320.a n = (A162510 (n + 1) : ℚ)

end A162510

/-! ## A162510.P4270747840551352008

`sqrt(∏{e}[n+1, 4^#/4])`
-/

namespace A162510.P4270747840551352008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((∏ p ∈ Nat.primeFactors (f1 n), (4 ^ Nat.factorization (f1 n) p : ℚ) / 4 : ℚ) : ℝ)

end

end A162510.P4270747840551352008

namespace A162510

/-- `sqrt(∏{e}[n+1, 4^#/4])` -/
def P4270747840551352008.Spec : Prop :=
  ∀ n, P4270747840551352008.a n = (A162510 (n + 1) : ℝ)

end A162510

/-! ## A162510.P2631233650354820406

`floor(∏{e}[n+1, 2^#/2])`
-/

namespace A162510.P2631233650354820406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∏ p ∈ Nat.primeFactors (f1 n), (2 ^ Nat.factorization (f1 n) p : ℚ) / 2⌋

end

end A162510.P2631233650354820406

namespace A162510

/-- `floor(∏{e}[n+1, 2^#/2])` -/
def P2631233650354820406.Spec : Prop :=
  ∀ n, P2631233650354820406.a n = A162510 (n + 1)

end A162510

/-! ## A162510.P5279349248711846681

`ceil(∏{e}[n+1, 2^#/2])`
-/

namespace A162510.P5279349248711846681
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∏ p ∈ Nat.primeFactors (f1 n), (2 ^ Nat.factorization (f1 n) p : ℚ) / 2⌉

end

end A162510.P5279349248711846681

namespace A162510

/-- `ceil(∏{e}[n+1, 2^#/2])` -/
def P5279349248711846681.Spec : Prop :=
  ∀ n, P5279349248711846681.a n = A162510 (n + 1)

end A162510

/-! ## A162510.P3043670635779581420

`round(∏{e}[n+1, 2^#/2])`
-/

namespace A162510.P3043670635779581420
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∏ p ∈ Nat.primeFactors (f1 n), (2 ^ Nat.factorization (f1 n) p : ℚ) / 2)

end

end A162510.P3043670635779581420

namespace A162510

/-- `round(∏{e}[n+1, 2^#/2])` -/
def P3043670635779581420.Spec : Prop :=
  ∀ n, P3043670635779581420.a n = A162510 (n + 1)

end A162510

/-! ## A162510.P15348110477688775582

`abs(A162512(n+1))`
-/

namespace A162510.P15348110477688775582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A162512 (n + 1)|

end

end A162510.P15348110477688775582

namespace A162510

/-- `abs(A162512(n+1))` -/
def P15348110477688775582.Spec : Prop :=
  ∀ n, P15348110477688775582.a n = A162510 (n + 1)

end A162510

/-! ## A162510.P8588097555601607279

`2^A001222((n+1)/∏{p}[n+1, #])`
-/

namespace A162510.P8588097555601607279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001222 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ))).toNat : ℤ)

end

end A162510.P8588097555601607279

namespace A162510

/-- `2^A001222((n+1)/∏{p}[n+1, #])` -/
def P8588097555601607279.Spec : Prop :=
  ∀ n, P8588097555601607279.a n = (A162510 (n + 1) : ℚ)

end A162510

/-! ## A162510.P877994344077437297

`A000079(A046660(n+1))`
-/

namespace A162510.P877994344077437297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A046660 (n + 1)).toNat

end

end A162510.P877994344077437297

namespace A162510

/-- `A000079(A046660(n+1))` -/
def P877994344077437297.Spec : Prop :=
  ∀ n, P877994344077437297.a n = A162510 (n + 1)

end A162510

/-! ## A162510.P7636471544071170667

`A061142(A003557(n+1))`
-/

namespace A162510.P7636471544071170667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (A003557 (n + 1)).toNat

end

end A162510.P7636471544071170667

namespace A162510

/-- `A061142(A003557(n+1))` -/
def P7636471544071170667.Spec : Prop :=
  ∀ n, P7636471544071170667.a n = A162510 (n + 1)

end A162510

/-! ## A162510.P17867643474507956984

`gcd(A000038(n), A162512(n+1))`
-/

namespace A162510.P17867643474507956984
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A162512 (n + 1))

end

end A162510.P17867643474507956984

namespace A162510

/-- `gcd(A000038(n), A162512(n+1))` -/
def P17867643474507956984.Spec : Prop :=
  ∀ n, (P17867643474507956984.a n : ℤ) = A162510 (n + 1)

end A162510

/-! ## A162510.P4850787403014656810

`lcm(A020985(n), A162512(n+1))`
-/

namespace A162510.P4850787403014656810
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A162512 (n + 1))

end

end A162510.P4850787403014656810

namespace A162510

/-- `lcm(A020985(n), A162512(n+1))` -/
def P4850787403014656810.Spec : Prop :=
  ∀ n, (P4850787403014656810.a n : ℤ) = A162510 (n + 1)

end A162510

/-! ## A162510.P10591297085442536670

`∑{d}[A162512(n+1), A000010(#)]`
-/

namespace A162510.P10591297085442536670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162512 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000010 d

end

end A162510.P10591297085442536670

namespace A162510

/-- `∑{d}[A162512(n+1), A000010(#)]` -/
def P10591297085442536670.Spec : Prop :=
  ∀ n, P10591297085442536670.a n = A162510 (n + 1)

end A162510

/-! ## A162510.P7839778427332925459

`A008836(n+1)*A162512(n+1)`
-/

namespace A162510.P7839778427332925459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (n + 1) * A162512 (n + 1)

end

end A162510.P7839778427332925459

namespace A162510

/-- `A008836(n+1)*A162512(n+1)` -/
def P7839778427332925459.Spec : Prop :=
  ∀ n, P7839778427332925459.a n = A162510 (n + 1)

end A162510

/-! ## A162510.P8227871725524778240

`A317934(n+1)*A382291(n+1)`
-/

namespace A162510.P8227871725524778240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317934 (n + 1) * A382291 (n + 1)

end

end A162510.P8227871725524778240

namespace A162510

/-- `A317934(n+1)*A382291(n+1)` -/
def P8227871725524778240.Spec : Prop :=
  ∀ n, P8227871725524778240.a n = A162510 (n + 1)

end A162510

/-! ## A162510.P14032600932380505962

`A165872(n+1)/A158522(n+1)`
-/

namespace A162510.P14032600932380505962
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165872 (n + 1) : ℚ) / (A158522 (n + 1) : ℚ)

end

end A162510.P14032600932380505962

namespace A162510

/-- `A165872(n+1)/A158522(n+1)` -/
def P14032600932380505962.Spec : Prop :=
  ∀ n, P14032600932380505962.a n = (A162510 (n + 1) : ℚ)

end A162510

/-!
# A162511: Multiplicative function with a(p^e) = (-1)^(e-1).

The programs for A162511, the canonical program `A162511.P10433238674007229868` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162511 has offset 1).

The definition of A162511 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162511.P10433238674007229868

`A076479(n+1)*A008836(n+1)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A162511

/-- `A076479(n+1)*A008836(n+1)` -/
def P10433238674007229868.Spec : Prop :=
  ∀ n, P10433238674007229868.a n = A162511 (n + 1)

theorem P10433238674007229868.correct : P10433238674007229868.Spec := by
  intro n
  simp only [A162511, Nat.add_sub_cancel]

end A162511

/-! ## A162511.P3150692476471607980

`(-1)^(A001222(n+1)-A001221(n+1))`
-/

namespace A162511.P3150692476471607980
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A001222 (n + 1) - A001221 (n + 1) : ℤ)

end

end A162511.P3150692476471607980

namespace A162511

/-- `(-1)^(A001222(n+1)-A001221(n+1))` -/
def P3150692476471607980.Spec : Prop :=
  ∀ n, P3150692476471607980.a n = (A162511 (n + 1) : ℚ)

end A162511

/-! ## A162511.P3763204226054713320

`∏{e}[n+1, -(-1)^#]`
-/

namespace A162511.P3763204226054713320
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (-((-1) ^ Nat.factorization (f1 n) p))

end

end A162511.P3763204226054713320

namespace A162511

/-- `∏{e}[n+1, -(-1)^#]` -/
def P3763204226054713320.Spec : Prop :=
  ∀ n, P3763204226054713320.a n = A162511 (n + 1)

end A162511

/-! ## A162511.P16031846253452247247

`(-1)^∑{e}[1+n, #+1]`
-/

namespace A162511.P16031846253452247247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (∑ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1))

end

end A162511.P16031846253452247247

namespace A162511

/-- `(-1)^∑{e}[1+n, #+1]` -/
def P16031846253452247247.Spec : Prop :=
  ∀ n, P16031846253452247247.a n = A162511 (n + 1)

end A162511

/-! ## A162511.P14588231998858962453

`(-1)^A046660(1+n)`
-/

namespace A162511.P14588231998858962453
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A046660 (1 + n) : ℤ)

end

end A162511.P14588231998858962453

namespace A162511

/-- `(-1)^A046660(1+n)` -/
def P14588231998858962453.Spec : Prop :=
  ∀ n, P14588231998858962453.a n = (A162511 (n + 1) : ℚ)

end A162511

/-! ## A162511.P11218999100814281485

`(-1)^A080256(n+1)`
-/

namespace A162511.P11218999100814281485
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A080256 (n + 1) : ℤ)

end

end A162511.P11218999100814281485

namespace A162511

/-- `(-1)^A080256(n+1)` -/
def P11218999100814281485.Spec : Prop :=
  ∀ n, P11218999100814281485.a n = (A162511 (n + 1) : ℚ)

end A162511

/-! ## A162511.P5250939437937275363

`(-1)^A162641(n+1)`
-/

namespace A162511.P5250939437937275363
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A162641 (n + 1) : ℤ)

end

end A162511.P5250939437937275363

namespace A162511

/-- `(-1)^A162641(n+1)` -/
def P5250939437937275363.Spec : Prop :=
  ∀ n, P5250939437937275363.a n = (A162511 (n + 1) : ℚ)

end A162511

/-! ## A162511.P4644711436978262971

`(-1)^A229121(n+1)`
-/

namespace A162511.P4644711436978262971
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A229121 (n + 1) : ℤ)

end

end A162511.P4644711436978262971

namespace A162511

/-- `(-1)^A229121(n+1)` -/
def P4644711436978262971.Spec : Prop :=
  ∀ n, P4644711436978262971.a n = (A162511 (n + 1) : ℚ)

end A162511

/-! ## A162511.P13278418988337192330

`A008836((n+1)/∏{p}[n+1, #])`
-/

namespace A162511.P13278418988337192330
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ))).toNat

end

end A162511.P13278418988337192330

namespace A162511

/-- `A008836((n+1)/∏{p}[n+1, #])` -/
def P13278418988337192330.Spec : Prop :=
  ∀ n, P13278418988337192330.a n = A162511 (n + 1)

end A162511

/-! ## A162511.P2106672210949477019

`A016303(A046660(n+1))`
-/

namespace A162511.P2106672210949477019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016303 (A046660 (n + 1)).toNat

end

end A162511.P2106672210949477019

namespace A162511

/-- `A016303(A046660(n+1))` -/
def P2106672210949477019.Spec : Prop :=
  ∀ n, P2106672210949477019.a n = A162511 (n + 1)

end A162511

/-! ## A162511.P13097399569532164797

`A076479(A071974(n+1))`
-/

namespace A162511.P13097399569532164797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076479 (A071974 (n + 1)).toNat

end

end A162511.P13097399569532164797

namespace A162511

/-- `A076479(A071974(n+1))` -/
def P13097399569532164797.Spec : Prop :=
  ∀ n, P13097399569532164797.a n = A162511 (n + 1)

end A162511

/-! ## A162511.P122907792681255682

`A166234(A066990(n+1))`
-/

namespace A162511.P122907792681255682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166234 (A066990 (n + 1)).toNat

end

end A162511.P122907792681255682

namespace A162511

/-- `A166234(A066990(n+1))` -/
def P122907792681255682.Spec : Prop :=
  ∀ n, P122907792681255682.a n = A162511 (n + 1)

end A162511

/-! ## A162511.P9523702196815373263

`A008683(A336643(n+1))`
-/

namespace A162511.P9523702196815373263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A336643 (n + 1)).toNat

end

end A162511.P9523702196815373263

namespace A162511

/-- `A008683(A336643(n+1))` -/
def P9523702196815373263.Spec : Prop :=
  ∀ n, P9523702196815373263.a n = A162511 (n + 1)

end A162511

/-! ## A162511.P3590136971312425153

`A011596(abs(A162512(n+1)))`
-/

namespace A162511.P3590136971312425153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011596 |A162512 (n + 1)|.toNat

end

end A162511.P3590136971312425153

namespace A162511

/-- `A011596(abs(A162512(n+1)))` -/
def P3590136971312425153.Spec : Prop :=
  ∀ n, P3590136971312425153.a n = A162511 (n + 1)

end A162511

/-! ## A162511.P15439154765542613253

`A390490(A356191(n+1)/(n+1))`
-/

namespace A162511.P15439154765542613253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390490 (SequenceMachineLib.roundAway ((A356191 (n + 1) : ℚ) / (n + 1 : ℚ))).toNat

end

end A162511.P15439154765542613253

namespace A162511

/-- `A390490(A356191(n+1)/(n+1))` -/
def P15439154765542613253.Spec : Prop :=
  ∀ n, P15439154765542613253.a n = A162511 (n + 1)

end A162511

/-! ## A162511.P173704040284822673

`∑{d}[n+1, A008683(#)*A055076((n+1)/#)]`
-/

namespace A162511.P173704040284822673
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A055076 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A162511.P173704040284822673

namespace A162511

/-- `∑{d}[n+1, A008683(#)*A055076((n+1)/#)]` -/
def P173704040284822673.Spec : Prop :=
  ∀ n, P173704040284822673.a n = A162511 (n + 1)

end A162511

/-! ## A162511.P16119929014035319749

`∑{d}[n+1, A008836(#)*A074823((n+1)/#)]`
-/

namespace A162511.P16119929014035319749
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008836 d * A074823 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A162511.P16119929014035319749

namespace A162511

/-- `∑{d}[n+1, A008836(#)*A074823((n+1)/#)]` -/
def P16119929014035319749.Spec : Prop :=
  ∀ n, P16119929014035319749.a n = A162511 (n + 1)

end A162511

/-! ## A162511.P9701091196800137423

`∑{d}[n+1, A074816(#)*A158522((n+1)/#)]`
-/

namespace A162511.P9701091196800137423
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A074816 d * A158522 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A162511.P9701091196800137423

namespace A162511

/-- `∑{d}[n+1, A074816(#)*A158522((n+1)/#)]` -/
def P9701091196800137423.Spec : Prop :=
  ∀ n, P9701091196800137423.a n = A162511 (n + 1)

end A162511

/-! ## A162511.P2799836606291565601

`∑{d}[n+1, A023900(#)*A333569((n+1)/#)]`
-/

namespace A162511.P2799836606291565601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A023900 d * A333569 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A162511.P2799836606291565601

namespace A162511

/-- `∑{d}[n+1, A023900(#)*A333569((n+1)/#)]` -/
def P2799836606291565601.Spec : Prop :=
  ∀ n, P2799836606291565601.a n = A162511 (n + 1)

end A162511

/-! ## A162511.P16715092717866077531

`∑{d}[n+1, A055615(#)*A327668((n+1)/#)]`
-/

namespace A162511.P16715092717866077531
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A055615 d * A327668 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A162511.P16715092717866077531

namespace A162511

/-- `∑{d}[n+1, A055615(#)*A327668((n+1)/#)]` -/
def P16715092717866077531.Spec : Prop :=
  ∀ n, P16715092717866077531.a n = A162511 (n + 1)

end A162511

/-!
# A162512: Dirichlet inverse of A162511.

The programs for A162512, the canonical program `A162512.P312784321035030297` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162512 has offset 1).

The definition of A162512 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A162512.P312784321035030297

`∏{e}[n+1, (-2)^#/2]`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A162512

/-- `∏{e}[n+1, (-2)^#/2]` -/
def P312784321035030297.Spec : Prop :=
  ∀ n, P312784321035030297.a n = (A162512 (n + 1) : ℚ)

end A162512

/-! ## A162512.P3473574082484682882

`2^∑{e}[1+n, #-1]*(-1)^∑{e}[n+1, #]`
-/

namespace A162512.P3473574082484682882
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ p ∈ Nat.primeFactors (f1 n), ((Nat.factorization (f1 n) p : ℤ) - 1) : ℤ) * ((-1) ^ (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p) : ℚ)

end

end A162512.P3473574082484682882

namespace A162512

/-- `2^∑{e}[1+n, #-1]*(-1)^∑{e}[n+1, #]` -/
def P3473574082484682882.Spec : Prop :=
  ∀ n, P3473574082484682882.a n = (A162512 (n + 1) : ℚ)

end A162512

/-! ## A162512.P7153560029894452043

`2^∑{e}[1+n, #-1]/(-1)^∑{e}[n+1, #]`
-/

namespace A162512.P7153560029894452043
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ p ∈ Nat.primeFactors (f1 n), ((Nat.factorization (f1 n) p : ℤ) - 1) : ℤ) / ((-1) ^ (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p) : ℚ)

end

end A162512.P7153560029894452043

namespace A162512

/-- `2^∑{e}[1+n, #-1]/(-1)^∑{e}[n+1, #]` -/
def P7153560029894452043.Spec : Prop :=
  ∀ n, P7153560029894452043.a n = (A162512 (n + 1) : ℚ)

end A162512

/-! ## A162512.P17299768888075954598

`(-1)^∑{e}[n+1, #]*A162510(n+1)`
-/

namespace A162512.P17299768888075954598
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) * A162510 (n + 1)

end

end A162512.P17299768888075954598

namespace A162512

/-- `(-1)^∑{e}[n+1, #]*A162510(n+1)` -/
def P17299768888075954598.Spec : Prop :=
  ∀ n, P17299768888075954598.a n = A162512 (n + 1)

end A162512

/-! ## A162512.P17957538442879269766

`2^∑{e}[n+1, #-1]*A008836(n+1)`
-/

namespace A162512.P17957538442879269766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ p ∈ Nat.primeFactors (f1 n), ((Nat.factorization (f1 n) p : ℤ) - 1) : ℤ) * (A008836 (n + 1) : ℚ)

end

end A162512.P17957538442879269766

namespace A162512

/-- `2^∑{e}[n+1, #-1]*A008836(n+1)` -/
def P17957538442879269766.Spec : Prop :=
  ∀ n, P17957538442879269766.a n = (A162512 (n + 1) : ℚ)

end A162512

/-! ## A162512.P8871932048138874084

`(-1)^∑{e}[n+1, #]*A000079(∑{e}[1+n, #-1])`
-/

namespace A162512.P8871932048138874084
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) * A000079 (∑ p ∈ Nat.primeFactors (f2 n), ((Nat.factorization (f2 n) p : ℤ) - 1)).toNat

end

end A162512.P8871932048138874084

namespace A162512

/-- `(-1)^∑{e}[n+1, #]*A000079(∑{e}[1+n, #-1])` -/
def P8871932048138874084.Spec : Prop :=
  ∀ n, P8871932048138874084.a n = A162512 (n + 1)

end A162512

/-! ## A162512.P8669512458009766384

`A008836(n+1)*A162510(n+1)`
-/

namespace A162512.P8669512458009766384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (n + 1) * A162510 (n + 1)

end

end A162512.P8669512458009766384

namespace A162512

/-- `A008836(n+1)*A162510(n+1)` -/
def P8669512458009766384.Spec : Prop :=
  ∀ n, P8669512458009766384.a n = A162512 (n + 1)

end A162512

/-! ## A162512.P6559876645770844160

`A165872(n+1)/A034444(n+1)`
-/

namespace A162512.P6559876645770844160
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165872 (n + 1) : ℚ) / (A034444 (n + 1) : ℚ)

end

end A162512.P6559876645770844160

namespace A162512

/-- `A165872(n+1)/A034444(n+1)` -/
def P6559876645770844160.Spec : Prop :=
  ∀ n, P6559876645770844160.a n = (A162512 (n + 1) : ℚ)

end A162512

/-! ## A162512.P10617393390855616704

`A061142(n+1)/A158522(n+1)`
-/

namespace A162512.P10617393390855616704
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061142 (n + 1) : ℚ) / (A158522 (n + 1) : ℚ)

end

end A162512.P10617393390855616704

namespace A162512

/-- `A061142(n+1)/A158522(n+1)` -/
def P10617393390855616704.Spec : Prop :=
  ∀ n, P10617393390855616704.a n = (A162512 (n + 1) : ℚ)

end A162512

/-! ## A162512.P3876333837983733848

`A123667(n+1)/A298473(n+1)`
-/

namespace A162512.P3876333837983733848
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123667 (n + 1) : ℚ) / (A298473 (n + 1) : ℚ)

end

end A162512.P3876333837983733848

namespace A162512

/-- `A123667(n+1)/A298473(n+1)` -/
def P3876333837983733848.Spec : Prop :=
  ∀ n, P3876333837983733848.a n = (A162512 (n + 1) : ℚ)

end A162512

/-! ## A162512.P1760017534368822723

`∑{d}[n+1, A008966(#)*A165872((n+1)/#)]`
-/

namespace A162512.P1760017534368822723
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008966 d * A165872 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A162512.P1760017534368822723

namespace A162512

/-- `∑{d}[n+1, A008966(#)*A165872((n+1)/#)]` -/
def P1760017534368822723.Spec : Prop :=
  ∀ n, P1760017534368822723.a n = A162512 (n + 1)

end A162512

/-! ## A162512.P2724660496366247126

`A008683(A007913(n+1))*A162510(n+1)`
-/

namespace A162512.P2724660496366247126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A007913 (n + 1)).toNat * A162510 (n + 1)

end

end A162512.P2724660496366247126

namespace A162512

/-- `A008683(A007913(n+1))*A162510(n+1)` -/
def P2724660496366247126.Spec : Prop :=
  ∀ n, P2724660496366247126.a n = A162512 (n + 1)

end A162512

/-! ## A162512.P7225268257909345651

`A167312(A061142(n+1))/A034444(n+1)`
-/

namespace A162512.P7225268257909345651
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167312 (A061142 (n + 1)).toNat : ℚ) / (A034444 (n + 1) : ℚ)

end

end A162512.P7225268257909345651

namespace A162512

/-- `A167312(A061142(n+1))/A034444(n+1)` -/
def P7225268257909345651.Spec : Prop :=
  ∀ n, P7225268257909345651.a n = (A162512 (n + 1) : ℚ)

end A162512

/-! ## A162512.P2653367758800499797

`A076479(n+1)*A162510(n+1)*A162511(n+1)`
-/

namespace A162512.P2653367758800499797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076479 (n + 1) * A162510 (n + 1) * A162511 (n + 1)

end

end A162512.P2653367758800499797

namespace A162512

/-- `A076479(n+1)*A162510(n+1)*A162511(n+1)` -/
def P2653367758800499797.Spec : Prop :=
  ∀ n, P2653367758800499797.a n = A162512 (n + 1)

end A162512

/-!
# A162513: G.f. is the polynomial (1-x^3) * (1-x^6) * (1-x^9) * (1-x^12) * (1-x^15) / (1-x)^5.

The programs for A162513, there is no canonical definition to state claims against.
-/

/-! ## A162513.P13148074384183913904

`record[A162499(96-A004198(n))]`
-/

namespace A162513.P13148074384183913904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162499 (96 - A004198 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162513.P13148074384183913904

/-!
# A162514: Triangle of coefficients of polynomials defined by the Binet form P(n,x) = U^n + L^n, where U = (x + d)/2, L = (x - d)/2, d = (4 + x^2)^(1/2). Decreasing powers of x.

The programs for A162514, the canonical program `A162514.P8715730541407026886` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162514 has offset 0).

The definition of A162514 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A162514.P16984226281602105375

`T(row(n)-2, col(n)-2)+T(n-1,k)` with `a(0)=2, a(1)=1`
-/

namespace A162514.P16984226281602105375
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2) + SequenceMachineLib.triUp a n

end

end A162514.P16984226281602105375

namespace A162514

/-- `T(row(n)-2, col(n)-2)+T(n-1,k)` -/
def P16984226281602105375.Spec : Prop :=
  ∀ n, (P16984226281602105375.a n : ℤ) = A162514 n

end A162514

/-! ## A162514.P961791603275019521

`T(row(n)-2, col(n)-2)-(T(n-1,k-1)-1)*T(n-1,k)` with `a(0)=2, a(1)=1`
-/

namespace A162514.P961791603275019521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2) - (SequenceMachineLib.triUpLeft a n - 1) * SequenceMachineLib.triUp a n

end

end A162514.P961791603275019521

namespace A162514

/-- `T(row(n)-2, col(n)-2)-(T(n-1,k-1)-1)*T(n-1,k)` -/
def P961791603275019521.Spec : Prop :=
  ∀ n, P961791603275019521.a n = A162514 n

end A162514

/-! ## A162514.P13698283818774281036

`T(row(n)-2, col(n)-2)-(T(n-2,k-1)-1)*T(n-1,k)` with `a(0)=2, a(1)=1`
-/

namespace A162514.P13698283818774281036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2) - (SequenceMachineLib.triUp2Left a n - 1) * SequenceMachineLib.triUp a n

end

end A162514.P13698283818774281036

namespace A162514

/-- `T(row(n)-2, col(n)-2)-(T(n-2,k-1)-1)*T(n-1,k)` -/
def P13698283818774281036.Spec : Prop :=
  ∀ n, P13698283818774281036.a n = A162514 n

end A162514

/-! ## A162514.P5802975930608337090

`T(row(n)-2, col(n)-2)-(T(row(n)-3, col(n)-1)-1)*T(n-1,k)` with `a(0)=2, a(1)=1`
-/

namespace A162514.P5802975930608337090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2) - (SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 3) ((SequenceMachineLib.triCol n : ℤ) - 1) - 1) * SequenceMachineLib.triUp a n

end

end A162514.P5802975930608337090

namespace A162514

/-- `T(row(n)-2, col(n)-2)-(T(row(n)-3, col(n)-1)-1)*T(n-1,k)` -/
def P5802975930608337090.Spec : Prop :=
  ∀ n, P5802975930608337090.a n = A162514 n

end A162514

/-! ## A162514.P8715730541407026886

`abs(A133607(n)+A108299(n))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A162514

/-- `abs(A133607(n)+A108299(n))` -/
def P8715730541407026886.Spec : Prop :=
  ∀ n, P8715730541407026886.a n = A162514 n

theorem P8715730541407026886.correct : P8715730541407026886.Spec := by
  intro n
  simp only [A162514]

end A162514

/-! ## A162514.P7148505214467984362

`2*A081265(n)/A130321(n)`
-/

namespace A162514.P7148505214467984362
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((A081265 n : ℚ) / (A130321 n : ℚ))

end

end A162514.P7148505214467984362

namespace A162514

/-- `2*A081265(n)/A130321(n)` -/
def P7148505214467984362.Spec : Prop :=
  ∀ n, P7148505214467984362.a n = (A162514 n : ℚ)

end A162514

/-! ## A162514.P9239557219895927857

`A114525(row(n)-2*col(n)+n)`
-/

namespace A162514.P9239557219895927857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114525 ((SequenceMachineLib.triRow n : ℤ) - (2 * SequenceMachineLib.triCol n : ℤ) + (n : ℤ)).toNat

end

end A162514.P9239557219895927857

namespace A162514

/-- `A114525(row(n)-2*col(n)+n)` -/
def P9239557219895927857.Spec : Prop :=
  ∀ n, P9239557219895927857.a n = A162514 n

end A162514

/-!
# A162515: Triangle of coefficients of polynomials defined by Binet form: P(n,x) = (U^n - L^n)/d, where U = (x + d)/2, L = (x - d)/2, d = sqrt(x^2 + 4).

The programs for A162515, the canonical program `A162515.P5058619030763213821` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162515 has offset 0).

The definition of A162515 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5152 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A162515.P17615265387374152058

`A168561(∑[char[∑[n]]]²-n)`
-/

namespace A162515.P17615265387374152058
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168561 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A162515.P17615265387374152058

namespace A162515

/-- `A168561(∑[char[∑[n]]]²-n)` -/
def P17615265387374152058.Spec : Prop :=
  ∀ n, P17615265387374152058.a n = A162515 n

end A162515

/-! ## A162515.P5058619030763213821

`abs(A049310(A038722(1+n)))`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A162515

/-- `abs(A049310(A038722(1+n)))` -/
def P5058619030763213821.Spec : Prop :=
  ∀ n, P5058619030763213821.a n = A162515 n

theorem P5058619030763213821.correct : P5058619030763213821.Spec := by
  intro n
  simp only [A162515]

end A162515

/-! ## A162515.P15542812734767262938

`abs(A049310(A061579(n)+1))`
-/

namespace A162515.P15542812734767262938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A049310 (A061579 n + 1).toNat|

end

end A162515.P15542812734767262938

namespace A162515

/-- `abs(A049310(A061579(n)+1))` -/
def P15542812734767262938.Spec : Prop :=
  ∀ n, P15542812734767262938.a n = A162515 n

end A162515

/-! ## A162515.P9474282832816883788

`abs(A049310(2-A127948(n)+n))`
-/

namespace A162515.P9474282832816883788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A049310 (2 - A127948 n + (n : ℤ)).toNat|

end

end A162515.P9474282832816883788

namespace A162515

/-- `abs(A049310(2-A127948(n)+n))` -/
def P9474282832816883788.Spec : Prop :=
  ∀ n, P9474282832816883788.a n = A162515 n

end A162515

/-! ## A162515.P429255407598864288

`lcm(A020985(n), A049310(A038722(n+1)))`
-/

namespace A162515.P429255407598864288
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A049310 (A038722 (n + 1)).toNat)

end

end A162515.P429255407598864288

namespace A162515

/-- `lcm(A020985(n), A049310(A038722(n+1)))` -/
def P429255407598864288.Spec : Prop :=
  ∀ n, (P429255407598864288.a n : ℤ) = A162515 n

end A162515

/-! ## A162515.P17272020503930899202

`∑{d}[A049310(A038722(n+1)), A000010(#)]`
-/

namespace A162515.P17272020503930899202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049310 (A038722 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000010 d

end

end A162515.P17272020503930899202

namespace A162515

/-- `∑{d}[A049310(A038722(n+1)), A000010(#)]` -/
def P17272020503930899202.Spec : Prop :=
  ∀ n, P17272020503930899202.a n = A162515 n

end A162515

/-!
# A162516: Triangle of coefficients of polynomials defined by Binet form: P(n,x) = ((x+d)^n + (x-d)^n)/2, where d=sqrt(x+4).

The programs for A162516, there is no canonical definition to state claims against.
-/

/-! ## A162516.P7939824165436385641

`∑[A163762(n+1)-A162517(n+1)]`
-/

namespace A162516.P7939824165436385641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163762 (n + 1) - A162517 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162516.P7939824165436385641

/-!
# A162518: Characteristic function of magic numbers A018226: 1 if n is a magic number else 0.

The programs for A162518, there is no canonical definition to state claims against.
-/

/-! ## A162518.P14552971063484826145

`1-A162519(n+1)`
-/

namespace A162518.P14552971063484826145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A162519 (n + 1)

end

end A162518.P14552971063484826145

/-!
# A162519: Characteristic function of magic numbers A018226: 0 if n is a magic number else 1.

The programs for A162519, there is no canonical definition to state claims against.
-/

/-! ## A162519.P10361466699045151970

`1-A162518(1+n)`
-/

namespace A162519.P10361466699045151970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A162518 (1 + n)

end

end A162519.P10361466699045151970

/-!
# A162520: Pairs (i,j) of positive integers where j<10.

The programs for A162520, there is no canonical definition to state claims against.
-/

/-! ## A162520.P1443349845097971724

`dr(A031087(10+n)+9)`
-/

namespace A162520.P1443349845097971724
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A031087 (10 + n) + 9)

end

end A162520.P1443349845097971724

/-! ## A162520.P4910303539836638412

`A031076(n+9)+n%2`
-/

namespace A162520.P4910303539836638412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031076 (n + 9) + ((n % 2 : ℕ) : ℤ)

end

end A162520.P4910303539836638412

/-! ## A162520.P15566085591624408978

`dr(ceil((n+1)/A040080(n)))`
-/

namespace A162520.P15566085591624408978
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot ⌈(n + 1 : ℚ) / (A040080 n : ℚ)⌉

end

end A162520.P15566085591624408978

/-! ## A162520.P14054250163377129687

`A031076(n+9)+A000035(n)`
-/

namespace A162520.P14054250163377129687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031076 (n + 9) + A000035 n

end

end A162520.P14054250163377129687

/-! ## A162520.P13141657027935695554

`A031076(n+9)+log2(A000034(n))`
-/

namespace A162520.P13141657027935695554
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A031076 (n + 9) : ℝ) + Real.logb 2 (A000034 n : ℝ)

end

end A162520.P13141657027935695554

/-! ## A162520.P3012988100833984631

`A031076(n+9)+Δ[A004526(n)]`
-/

namespace A162520.P3012988100833984631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031076 (n + 9) + (f1 (n + 1) - f1 n)

end

end A162520.P3012988100833984631

/-! ## A162520.P7946151586618436759

`A031076(n+9)+Δ[A008619(n)]`
-/

namespace A162520.P7946151586618436759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031076 (n + 9) + (f1 (n + 1) - f1 n)

end

end A162520.P7946151586618436759

/-! ## A162520.P9940059744101877578

`A031076(n+9)+char[A005408(n)]`
-/

namespace A162520.P9940059744101877578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031076 (n + 9) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A162520.P9940059744101877578

/-! ## A162520.P8299931162003815873

`A031076(n+9)+n-A052928(n)`
-/

namespace A162520.P8299931162003815873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031076 (n + 9) + ((n : ℤ) - A052928 n)

end

end A162520.P8299931162003815873

/-! ## A162520.P4491338672233173044

`A031076(n+9)+A056594(n+1)²`
-/

namespace A162520.P4491338672233173044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031076 (n + 9) + A056594 (n + 1) ^ 2

end

end A162520.P4491338672233173044

/-! ## A162520.P14915381548074616211

`A031076(n+9)+Δ[A123108(n+2)]`
-/

namespace A162520.P14915381548074616211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031076 (n + 9) + (f1 (n + 1) - f1 n)

end

end A162520.P14915381548074616211

/-! ## A162520.P14901437851890819479

`A031076(n+9)-A008683(A265723(n+2))`
-/

namespace A162520.P14901437851890819479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031076 (n + 9) - A008683 (A265723 (n + 2)).toNat

end

end A162520.P14901437851890819479

/-!
# A162524: Partial sums of magic numbers A018226.

The programs for A162524, there is no canonical definition to state claims against.
-/

/-! ## A162524.P7008270924059303000

`∑[A018226(1+n)]`
-/

namespace A162524.P7008270924059303000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018226 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162524.P7008270924059303000

/-! ## A162524.P5695597935189265873

`∑[A162626(n+1)]`
-/

namespace A162524.P5695597935189265873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162626 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162524.P5695597935189265873

/-! ## A162524.P15123372875526850047

`2*A162525(n+1)`
-/

namespace A162524.P15123372875526850047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A162525 (n + 1)

end

end A162524.P15123372875526850047

/-!
# A162525: Partial sums of magic numbers A018226, divided by 2.

The programs for A162525, there is no canonical definition to state claims against.
-/

/-! ## A162525.P17728676248932006911

`A162524(n+1)/2`
-/

namespace A162525.P17728676248932006911
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162524 (n + 1) : ℚ) / 2

end

end A162525.P17728676248932006911

/-! ## A162525.P5395471356356480284

`∑[∑[a(n-1)+n]]` with `a(0)=1, a(1)=3, a(2)=6, a(3)=4, a(4)=11`
-/

namespace A162525.P5395471356356480284
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 6, 4, 11] fun n f2 =>
  f2 (n - 1) + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162525.P5395471356356480284

/-! ## A162525.P12014514982904483123

`∑[A162521(n+1)]`
-/

namespace A162525.P12014514982904483123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162521 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162525.P12014514982904483123

/-!
# A162526: Numbers k whose largest divisor <= sqrt(k) equals 6.

The programs for A162526, the canonical program `A162526.P65744712905578184` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162526 has offset 1).

The definition of A162526 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5134 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A162526.P17491266297965000689

`6*A162786(n+1)`
-/

namespace A162526.P17491266297965000689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A162786 (n + 1)

end

end A162526.P17491266297965000689

namespace A162526

/-- `6*A162786(n+1)` -/
def P17491266297965000689.Spec : Prop :=
  ∀ n, P17491266297965000689.a n = A162526 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17491266297965000689.correct : P17491266297965000689.Spec := by
  intro n
  simp only [A162526, Nat.add_sub_cancel, A162526.P17491266297965000689.a, A162526.P65744712905578184.f1, A162526.P65744712905578184.f2, A162526.P65744712905578184.a, A006530, A006530.P7497384957521200611.a, A162786, A162786.P3053637740842247818.f1, A162786.P3053637740842247818.f2, A162786.P3053637740842247818.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A162526

/-! ## A162526.P65744712905578184

`6*(lt[n-1, A006530(n+6)]+6)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A162526

/-- `6*(lt[n-1, A006530(n+6)]+6)` -/
def P65744712905578184.Spec : Prop :=
  ∀ n, (P65744712905578184.a n : ℤ) = A162526 (n + 1)

theorem P65744712905578184.correct : P65744712905578184.Spec := by
  intro n
  simp only [A162526, Nat.add_sub_cancel]

end A162526

/-! ## A162526.P4904409806250548399

`6*(lt[n-3, A020639(n+6)]+6)`
-/

namespace A162526.P4904409806250548399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 6)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * (SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 6)

end

end A162526.P4904409806250548399

namespace A162526

/-- `6*(lt[n-3, A020639(n+6)]+6)` -/
def P4904409806250548399.Spec : Prop :=
  ∀ n, (P4904409806250548399.a n : ℤ) = A162526 (n + 1)

end A162526

/-! ## A162526.P7164838884506734164

`A008458(A162786(n+1))`
-/

namespace A162526.P7164838884506734164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 (A162786 (n + 1)).toNat

end

end A162526.P7164838884506734164

namespace A162526

/-- `A008458(A162786(n+1))` -/
def P7164838884506734164.Spec : Prop :=
  ∀ n, P7164838884506734164.a n = A162526 (n + 1)

end A162526

/-! ## A162526.P18159812160850194126

`record[6*A092487(2*(n+3))]`
-/

namespace A162526.P18159812160850194126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A092487 (2 * (n + 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162526.P18159812160850194126

namespace A162526

/-- `record[6*A092487(2*(n+3))]` -/
def P18159812160850194126.Spec : Prop :=
  ∀ n, P18159812160850194126.a n = A162526 (n + 1)

end A162526

/-! ## A162526.P13947231430414590682

`6*record[A092487(A018252(n+3))]`
-/

namespace A162526.P13947231430414590682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092487 (A018252 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162526.P13947231430414590682

namespace A162526

/-- `6*record[A092487(A018252(n+3))]` -/
def P13947231430414590682.Spec : Prop :=
  ∀ n, P13947231430414590682.a n = A162526 (n + 1)

end A162526

/-! ## A162526.P8129212972387255989

`eq[6, A033676(n+1)]+1`
-/

namespace A162526.P8129212972387255989
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A162526.P8129212972387255989

namespace A162526

/-- `eq[6, A033676(n+1)]+1` -/
def P8129212972387255989.Spec : Prop :=
  ∀ n, (P8129212972387255989.a n : ℤ) = A162526 (n + 1)

end A162526

/-! ## A162526.P9240492357035751721

`record[6*A033677(6*(n+3))]`
-/

namespace A162526.P9240492357035751721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A033677 (6 * (n + 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162526.P9240492357035751721

namespace A162526

/-- `record[6*A033677(6*(n+3))]` -/
def P9240492357035751721.Spec : Prop :=
  ∀ n, P9240492357035751721.a n = A162526 (n + 1)

end A162526

/-! ## A162526.P17436744424131620240

`eq[6, A033676(A028310(n))]`
-/

namespace A162526.P17436744424131620240
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A162526.P17436744424131620240

namespace A162526

/-- `eq[6, A033676(A028310(n))]` -/
def P17436744424131620240.Spec : Prop :=
  ∀ n, (P17436744424131620240.a n : ℤ) = A162526 (n + 1)

end A162526

/-! ## A162526.P8623117101149319879

`6*eq[n, A033677(A008458(n))]`
-/

namespace A162526.P8623117101149319879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (A008458 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A162526.P8623117101149319879

namespace A162526

/-- `6*eq[n, A033677(A008458(n))]` -/
def P8623117101149319879.Spec : Prop :=
  ∀ n, (P8623117101149319879.a n : ℤ) = A162526 (n + 1)

end A162526

/-!
# A162527: Numbers k whose largest divisor <= sqrt(k) equals 7.

The programs for A162527, there is no canonical definition to state claims against.
-/

/-! ## A162527.P3868704350308978668

`7*A162787(n+1)`
-/

namespace A162527.P3868704350308978668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A162787 (n + 1)

end

end A162527.P3868704350308978668

/-! ## A162527.P12070986128663512376

`A008589(A162787(n+1)-n)+A008589(n)`
-/

namespace A162527.P12070986128663512376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008589 (A162787 (n + 1) - (n : ℤ)).toNat + A008589 n

end

end A162527.P12070986128663512376

/-! ## A162527.P7606901939967500931

`A008589(A162787(1+n))`
-/

namespace A162527.P7606901939967500931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008589 (A162787 (1 + n)).toNat

end

end A162527.P7606901939967500931

/-! ## A162527.P11848465905405456052

`eq[7, A033676(n+1)]+1`
-/

namespace A162527.P11848465905405456052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A162527.P11848465905405456052

/-! ## A162527.P2226041251441947287

`record[7*A033677(7*(n+1))]`
-/

namespace A162527.P2226041251441947287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A033677 (7 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162527.P2226041251441947287

/-! ## A162527.P4782370457296665184

`7*record[7*(n+1)/A033676(7*(n+1))]`
-/

namespace A162527.P4782370457296665184
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (7 * (n + 1) : ℚ) / (A033676 (7 * (n + 1)) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  7 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162527.P4782370457296665184

/-! ## A162527.P2375769975997514283

`eq[7, A033676(A028310(n))]`
-/

namespace A162527.P2375769975997514283
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A162527.P2375769975997514283

/-! ## A162527.P2550423462057225270

`eq[7, A033676(A123108(2*n))]`
-/

namespace A162527.P2550423462057225270
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A162527.P2550423462057225270

/-!
# A162528: Numbers k whose largest divisor <= sqrt(k) equals 8.

The programs for A162528, there is no canonical definition to state claims against.
-/

/-! ## A162528.P4156505130839897235

`8*A162788(n+1)`
-/

namespace A162528.P4156505130839897235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A162788 (n + 1)

end

end A162528.P4156505130839897235

/-! ## A162528.P5202763672666834005

`A008590(A162788(n+1))`
-/

namespace A162528.P5202763672666834005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008590 (A162788 (n + 1)).toNat

end

end A162528.P5202763672666834005

/-! ## A162528.P13213791639943703371

`A022144(A162788(1+n)%A141759(n))`
-/

namespace A162528.P13213791639943703371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022144 (Int.tmod (A162788 (1 + n)) (A141759 n)).toNat

end

end A162528.P13213791639943703371

/-! ## A162528.P4747709690248323208

`A008586(A162788(n+1)+A162788(n+1))`
-/

namespace A162528.P4747709690248323208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008586 (A162788 (n + 1) + A162788 (n + 1)).toNat

end

end A162528.P4747709690248323208

/-! ## A162528.P836260711199322878

`eq[8, A033676(n+1)]+1`
-/

namespace A162528.P836260711199322878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A162528.P836260711199322878

/-! ## A162528.P8779726863298495089

`record[8*A033677(8*(n+4))]`
-/

namespace A162528.P8779726863298495089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A033677 (8 * (n + 4))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162528.P8779726863298495089

/-! ## A162528.P17525858677770894478

`eq[8, A033676(A028310(n))]`
-/

namespace A162528.P17525858677770894478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A162528.P17525858677770894478

/-!
# A162529: Numbers k whose largest divisor <= sqrt(k) equals 9.

The programs for A162529, there is no canonical definition to state claims against.
-/

/-! ## A162529.P6247153244669172698

`9*A162789(n+1)`
-/

namespace A162529.P6247153244669172698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A162789 (n + 1)

end

end A162529.P6247153244669172698

/-! ## A162529.P14712486379869445703

`A008591(A162789(n+1))`
-/

namespace A162529.P14712486379869445703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008591 (A162789 (n + 1)).toNat

end

end A162529.P14712486379869445703

/-! ## A162529.P16774306337124219980

`A168103(A162789(1+n)%A168103(n))`
-/

namespace A162529.P16774306337124219980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168103 (Int.tmod (A162789 (1 + n)) (A168103 n)).toNat

end

end A162529.P16774306337124219980

/-! ## A162529.P3092650229913240006

`eq[9, A033676(n+1)]+1`
-/

namespace A162529.P3092650229913240006
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A162529.P3092650229913240006

/-! ## A162529.P6968318657864905148

`record[9*A033677(9*(n+3))]`
-/

namespace A162529.P6968318657864905148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A033677 (9 * (n + 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162529.P6968318657864905148

/-! ## A162529.P14645257918177434303

`eq[9, A033676(A028310(n))]`
-/

namespace A162529.P14645257918177434303
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A162529.P14645257918177434303

/-! ## A162529.P18381249968244060399

`A020725(eq[9, A033676(n+1)])`
-/

namespace A162529.P18381249968244060399
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A162529.P18381249968244060399

/-! ## A162529.P2986485748714283313

`A065475(eq[9, A033676(n+1)])`
-/

namespace A162529.P2986485748714283313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A162529.P2986485748714283313

/-! ## A162529.P2095552756224322155

`eq[9, A033676(A143097(n+1))]`
-/

namespace A162529.P2095552756224322155
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (A143097 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A162529.P2095552756224322155

/-! ## A162529.P15649970594346914814

`A326178(eq[9, A033676(n+1)])`
-/

namespace A162529.P15649970594346914814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326178 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A162529.P15649970594346914814

/-! ## A162529.P7274115775406498125

`9*eq[9, A033676(A168103(n))]`
-/

namespace A162529.P7274115775406498125
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (A168103 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A162529.P7274115775406498125

/-! ## A162529.P16073286551730361524

`eq[9, A033676(A138153(n+1))]`
-/

namespace A162529.P16073286551730361524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (A138153 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A162529.P16073286551730361524

/-!
# A162530: Numbers k whose largest divisor <= sqrt(k) equals 10.

The programs for A162530, there is no canonical definition to state claims against.
-/

/-! ## A162530.P452156550432351044

`10*A162790(n+1)`
-/

namespace A162530.P452156550432351044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A162790 (n + 1)

end

end A162530.P452156550432351044

/-! ## A162530.P18156419670540334355

`A008592(A162790(1+n))`
-/

namespace A162530.P18156419670540334355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008592 (A162790 (1 + n)).toNat

end

end A162530.P18156419670540334355

/-! ## A162530.P11240581291449399431

`10*record[A033677(10*(n+5))]`
-/

namespace A162530.P11240581291449399431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (10 * (n + 5))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162530.P11240581291449399431

/-! ## A162530.P18445991992765912993

`5*2*eq[10, A033676(10*(abs(1-n)+1))]`
-/

namespace A162530.P18445991992765912993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (10 * (|1 - (n : ℤ)| + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * (2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A162530.P18445991992765912993

/-! ## A162530.P13918772637773768705

`eq[10, A033676(A028310(n))]`
-/

namespace A162530.P13918772637773768705
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A162530.P13918772637773768705

/-! ## A162530.P8253625303479793909

`A014681(eq[10, A033676(n+1)])`
-/

namespace A162530.P8253625303479793909
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A162530.P8253625303479793909

/-! ## A162530.P13457361362621610788

`A020725(eq[10, A033676(n+1)])`
-/

namespace A162530.P13457361362621610788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A162530.P13457361362621610788

/-! ## A162530.P13221766785371497606

`eq[10, A033676(A085229(n+1))]`
-/

namespace A162530.P13221766785371497606
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (A085229 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A162530.P13221766785371497606

/-! ## A162530.P601548544293763551

`A103889(eq[10, A033676(n+1)])`
-/

namespace A162530.P601548544293763551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103889 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A162530.P601548544293763551

/-! ## A162530.P12382115435265294658

`10*eq[10, A033676(A008706(2*n))]`
-/

namespace A162530.P12382115435265294658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (A008706 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A162530.P12382115435265294658

/-!
# A162531: Numbers k whose largest divisor <= sqrt(k) is 11.

The programs for A162531, there is no canonical definition to state claims against.
-/

/-! ## A162531.P17187323761054022815

`11*A162903(n+1)`
-/

namespace A162531.P17187323761054022815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * A162903 (n + 1)

end

end A162531.P17187323761054022815

/-! ## A162531.P6944346136417376971

`A008593(A162903(1+n))`
-/

namespace A162531.P6944346136417376971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008593 (A162903 (1 + n)).toNat

end

end A162531.P6944346136417376971

/-! ## A162531.P2462902037577353254

`A168104(A162903(1+n)%A168104(n))`
-/

namespace A162531.P2462902037577353254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168104 (Int.tmod (A162903 (1 + n)) (A168104 n)).toNat

end

end A162531.P2462902037577353254

/-! ## A162531.P2236558242840582388

`A301708(A162903(n+1)+A162903(n+1))`
-/

namespace A162531.P2236558242840582388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301708 (A162903 (n + 1) + A162903 (n + 1)).toNat

end

end A162531.P2236558242840582388

/-! ## A162531.P9675428922257031267

`record[11*A033677(11*(n+1))]`
-/

namespace A162531.P9675428922257031267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * A033677 (11 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162531.P9675428922257031267

/-! ## A162531.P13828625693779735181

`eq[11, A033676(A028310(n))]`
-/

namespace A162531.P13828625693779735181
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A162531.P13828625693779735181

/-! ## A162531.P16368006217538839376

`A020725(eq[11, A033676(n+1)])`
-/

namespace A162531.P16368006217538839376
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A162531.P16368006217538839376

/-!
# A162532: Numbers k whose largest divisor <= sqrt(k) equals 12.

The programs for A162532, there is no canonical definition to state claims against.
-/

/-! ## A162532.P678322882953112909

`12*A162792(n+1)`
-/

namespace A162532.P678322882953112909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A162792 (n + 1)

end

end A162532.P678322882953112909

/-! ## A162532.P11678899434087598539

`A008594(A162792(n+1))`
-/

namespace A162532.P11678899434087598539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008594 (A162792 (n + 1)).toNat

end

end A162532.P11678899434087598539

/-! ## A162532.P16358790493830443515

`A017641(A162792(1+n)-1)+2`
-/

namespace A162532.P16358790493830443515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017641 (A162792 (1 + n) - 1).toNat + 2

end

end A162532.P16358790493830443515

/-! ## A162532.P7265019527023532700

`A008458(A162792(n+1)+A162792(n+1))`
-/

namespace A162532.P7265019527023532700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 (A162792 (n + 1) + A162792 (n + 1)).toNat

end

end A162532.P7265019527023532700

/-! ## A162532.P7421354809091137936

`eq[12, A033676(A028310(n))]`
-/

namespace A162532.P7421354809091137936
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A162532.P7421354809091137936

/-! ## A162532.P13814720123828779809

`A014681(eq[12, A033676(n+1)])`
-/

namespace A162532.P13814720123828779809
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A162532.P13814720123828779809

/-! ## A162532.P9004220607619814746

`A020725(eq[12, A033676(n+1)])`
-/

namespace A162532.P9004220607619814746
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A162532.P9004220607619814746

/-! ## A162532.P17652032598323870978

`eq[12, A033676(A065190(n+1))]`
-/

namespace A162532.P17652032598323870978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (A065190 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A162532.P17652032598323870978

/-! ## A162532.P7629389033145905154

`A133265(eq[12, A033676(n+1)])`
-/

namespace A162532.P7629389033145905154
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133265 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A162532.P7629389033145905154

/-!
# A162533: a(n) = Sum_{k=0..n} binomial(n,2k)*A002426(k).

The programs for A162533, there is no canonical definition to state claims against.
-/

/-! ## A162533.P15844572098217367890

`2*A140203(a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A162533.P15844572098217367890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 * A140203 (a (n - 1)).toNat

end

end A162533.P15844572098217367890

/-! ## A162533.P14940294512536320888

`A100196(A149042(n))`
-/

namespace A162533.P14940294512536320888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (A149042 n).toNat

end

end A162533.P14940294512536320888

/-! ## A162533.P1561565094158139965

`A227911(A096588(n+1))`
-/

namespace A162533.P1561565094158139965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227911 (A096588 (n + 1)).toNat

end

end A162533.P1561565094158139965

/-! ## A162533.P1246037612311833962

`A217038(A137960(n)+3)`
-/

namespace A162533.P1246037612311833962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217038 (A137960 n + 3).toNat

end

end A162533.P1246037612311833962

/-!
# A162534: A positive integer k is included if every length of the runs of 0's and 1's in the binary representation of k divides k.

The programs for A162534, the canonical program `A162534.P4700803953881938638` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162534 has offset 1).

The definition of A162534 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2036 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A162534.P4700803953881938638

`lt[n%A284559(n)*n, n]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A162534

/-- `lt[n%A284559(n)*n, n]` -/
def P4700803953881938638.Spec : Prop :=
  ∀ n, (P4700803953881938638.a n : ℤ) = A162534 (n + 1)

theorem P4700803953881938638.correct : P4700803953881938638.Spec := by
  intro n
  simp only [A162534, Nat.add_sub_cancel]

end A162534

/-! ## A162534.P14827197912109240501

`eq[0, (n+1)%A284559(n+1)]+1`
-/

namespace A162534.P14827197912109240501
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A284559 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A162534.P14827197912109240501

namespace A162534

/-- `eq[0, (n+1)%A284559(n+1)]+1` -/
def P14827197912109240501.Spec : Prop :=
  ∀ n, (P14827197912109240501.a n : ℤ) = A162534 (n + 1)

end A162534

/-! ## A162534.P7782449252778340655

`eq[n%A284559(n), A000007(n)]`
-/

namespace A162534.P7782449252778340655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A284559 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A162534.P7782449252778340655

namespace A162534

/-- `eq[n%A284559(n), A000007(n)]` -/
def P7782449252778340655.Spec : Prop :=
  ∀ n, (P7782449252778340655.a n : ℤ) = A162534 (n + 1)

end A162534

/-! ## A162534.P16026672316542024780

`lt[A162536(A028310(n)), n+1]`
-/

namespace A162534.P16026672316542024780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162536 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A162534.P16026672316542024780

namespace A162534

/-- `lt[A162536(A028310(n)), n+1]` -/
def P16026672316542024780.Spec : Prop :=
  ∀ n, (P16026672316542024780.a n : ℤ) = A162534 (n + 1)

end A162534

/-! ## A162534.P5576400710625287529

`eq[n, A162536(A000007(n)+n)]`
-/

namespace A162534.P5576400710625287529
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162536 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A162534.P5576400710625287529

namespace A162534

/-- `eq[n, A162536(A000007(n)+n)]` -/
def P5576400710625287529.Spec : Prop :=
  ∀ n, (P5576400710625287529.a n : ℤ) = A162534 (n + 1)

end A162534

/-! ## A162534.P16786102272882055798

`record[A317108(n+1)-A162536(n+1)]`
-/

namespace A162534.P16786102272882055798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317108 (n + 1) - A162536 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162534.P16786102272882055798

namespace A162534

/-- `record[A317108(n+1)-A162536(n+1)]` -/
def P16786102272882055798.Spec : Prop :=
  ∀ n, P16786102272882055798.a n = A162534 (n + 1)

end A162534

/-! ## A162534.P680989061977023440

`record[A052938(n)²/A162536(A052938(n))]`
-/

namespace A162534.P680989061977023440
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052938 n ^ 2 : ℚ) / (A162536 (A052938 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162534.P680989061977023440

namespace A162534

/-- `record[A052938(n)²/A162536(A052938(n))]` -/
def P680989061977023440.Spec : Prop :=
  ∀ n, P680989061977023440.a n = (A162534 (n + 1) : ℚ)

end A162534

/-! ## A162534.P96310651100457111

`A052938(record[A016777(n)-A162536(n+1)])`
-/

namespace A162534.P96310651100457111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 n - A162536 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A162534.P96310651100457111

namespace A162534

/-- `A052938(record[A016777(n)-A162536(n+1)])` -/
def P96310651100457111.Spec : Prop :=
  ∀ n, P96310651100457111.a n = A162534 (n + 1)

end A162534

/-!
# A162535: A positive integer k is included if every length of the runs of 0's and 1's in the binary representation of k is coprime to k.

The programs for A162535, the canonical program `A162535.P17899088752392247826` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162535 has offset 1).

The definition of A162535 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3253 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A162535.P17899088752392247826

`eq[1, gcd(n+1, A167489(n+1))]+1`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A162535

/-- `eq[1, gcd(n+1, A167489(n+1))]+1` -/
def P17899088752392247826.Spec : Prop :=
  ∀ n, (P17899088752392247826.a n : ℤ) = A162535 (n + 1)

theorem P17899088752392247826.correct : P17899088752392247826.Spec := by
  intro n
  simp only [A162535, Nat.add_sub_cancel]

end A162535

/-! ## A162535.P3393418620496283220

`eq[gcd(n, A167489(n)), A057427(n)]`
-/

namespace A162535.P3393418620496283220
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A167489 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A162535.P3393418620496283220

namespace A162535

/-- `eq[gcd(n, A167489(n)), A057427(n)]` -/
def P3393418620496283220.Spec : Prop :=
  ∀ n, (P3393418620496283220.a n : ℤ) = A162535 (n + 1)

end A162535

/-! ## A162535.P18349489566806604769

`eq[1+n, A162537(n+1)]+1`
-/

namespace A162535.P18349489566806604769
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162537 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A162535.P18349489566806604769

namespace A162535

/-- `eq[1+n, A162537(n+1)]+1` -/
def P18349489566806604769.Spec : Prop :=
  ∀ n, (P18349489566806604769.a n : ℤ) = A162535 (n + 1)

end A162535

/-! ## A162535.P16855988785946835783

`eq[n, A162537(A028310(n))]`
-/

namespace A162535.P16855988785946835783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162537 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A162535.P16855988785946835783

namespace A162535

/-- `eq[n, A162537(A028310(n))]` -/
def P16855988785946835783.Spec : Prop :=
  ∀ n, (P16855988785946835783.a n : ℤ) = A162535 (n + 1)

end A162535

/-! ## A162535.P13015880729403654600

`eq[n, A162537(A000007(n)+n)]`
-/

namespace A162535.P13015880729403654600
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162537 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A162535.P13015880729403654600

namespace A162535

/-- `eq[n, A162537(A000007(n)+n)]` -/
def P13015880729403654600.Spec : Prop :=
  ∀ n, (P13015880729403654600.a n : ℤ) = A162535 (n + 1)

end A162535

/-!
# A162539: G.f. is the polynomial (1-x^3) * (1-x^6) * (1-x^9) * (1-x^12) * (1-x^15) * (1-x^18) / (1-x)^6.

The programs for A162539, there is no canonical definition to state claims against.
-/

/-! ## A162539.P17021796023867816275

`∑[A162513(A001222(2^n))]`
-/

namespace A162539.P17021796023867816275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162513 (A001222 (2 ^ n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162539.P17021796023867816275

/-!
# A162540: a(n) = (2*n+1)*(2*n+3)*(2*n+5)/3.

The programs for A162540, the canonical program `A162540.P13395131758421197773` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162540 has offset 0).

The definition of A162540 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*n+1)*(2*n+3)*(2*n+5)/3` (program `A162540.P8665770322905157949`, by `A162540.P8665770322905157949.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A162540.P12295740690000209848

`ogf((5+15x-5x^2+x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A162540.P12295740690000209848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 15, -5, 1] [1, -4, 6, -4, 1] n

end

end A162540.P12295740690000209848

namespace A162540

/-- `ogf((5+15x-5x^2+x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P12295740690000209848.Spec : Prop :=
  ∀ n, P12295740690000209848.a n = A162540 n

/-- Found by the tactic `generating_function`. -/
theorem P12295740690000209848.correct : P12295740690000209848.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A162540, Nat.add_sub_cancel, A162540.P12295740690000209848.a, A162540.P13395131758421197773.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A162540

/-! ## A162540.P8665770322905157949

`(2*n+1)*(2*n+3)*(2*n+5)/3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A162540.P8665770322905157949
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1) * (2 * n + 3) * (2 * n + 5) : ℚ) / 3

end

end A162540.P8665770322905157949

namespace A162540

/-- `(2*n+1)*(2*n+3)*(2*n+5)/3` -/
def P8665770322905157949.Spec : Prop :=
  ∀ n, P8665770322905157949.a n = (A162540 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P8665770322905157949.correct : P8665770322905157949.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A162540, Nat.add_sub_cancel, A162540.P8665770322905157949.a, A162540.P13395131758421197773.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A162540, Nat.add_sub_cancel, A162540.P8665770322905157949.a, A162540.P13395131758421197773.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A162540

/-! ## A162540.P13395131758421197773

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=5, a(1)=35, a(2)=105, a(3)=231`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A162540

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P13395131758421197773.Spec : Prop :=
  ∀ n, P13395131758421197773.a n = A162540 n

theorem P13395131758421197773.correct : P13395131758421197773.Spec := by
  intro n
  simp only [A162540]

end A162540

/-! ## A162540.P17728685264764967930

`A077415(2*n+3)`
-/

namespace A162540.P17728685264764967930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077415 (2 * n + 3)

end

end A162540.P17728685264764967930

namespace A162540

/-- `A077415(2*n+3)` -/
def P17728685264764967930.Spec : Prop :=
  ∀ n, P17728685264764967930.a n = A162540 n

end A162540

/-! ## A162540.P13172309284022348522

`Δ[C(2*(n+2)*n, 2)/3]`
-/

namespace A162540.P13172309284022348522
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * (n + 2) * n) 2 : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162540.P13172309284022348522

namespace A162540

/-- `Δ[C(2*(n+2)*n, 2)/3]` -/
def P13172309284022348522.Spec : Prop :=
  ∀ n, P13172309284022348522.a n = (A162540 n : ℚ)

end A162540

/-! ## A162540.P15495144041903759019

`a(n-1)+8*(n+1)²-2` with `a(0)=5`
-/

namespace A162540.P15495144041903759019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  a (n - 1) + (8 * (n + 1) ^ 2 : ℤ) - 2

end

end A162540.P15495144041903759019

namespace A162540

/-- `a(n-1)+8*(n+1)²-2` -/
def P15495144041903759019.Spec : Prop :=
  ∀ n, P15495144041903759019.a n = A162540 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15495144041903759019.correct : P15495144041903759019.Spec := by
  sequence_tactic Tactics.keepers_merged [A162540] [A162540.P15495144041903759019.a, A162540.P13395131758421197773.a] []

end A162540

/-! ## A162540.P17017212707482452874

`∑[C(4*(n+1), 2)+2*n]-1`
-/

namespace A162540.P17017212707482452874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (4 * (n + 1)) 2 + 2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A162540.P17017212707482452874

namespace A162540

/-- `∑[C(4*(n+1), 2)+2*n]-1` -/
def P17017212707482452874.Spec : Prop :=
  ∀ n, P17017212707482452874.a n = A162540 n

end A162540

/-! ## A162540.P9992100708989543629

`∑[lcm(2*n+1, Δ[(n+2)*2*n])]-1`
-/

namespace A162540.P9992100708989543629
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) * (2 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (2 * n + 1 : ℤ) ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A162540.P9992100708989543629

namespace A162540

/-- `∑[lcm(2*n+1, Δ[(n+2)*2*n])]-1` -/
def P9992100708989543629.Spec : Prop :=
  ∀ n, P9992100708989543629.a n = A162540 n

end A162540

/-! ## A162540.P11407973666542569976

`Δ[A196506(n)/3]`
-/

namespace A162540.P11407973666542569976
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A196506 n : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162540.P11407973666542569976

namespace A162540

/-- `Δ[A196506(n)/3]` -/
def P11407973666542569976.Spec : Prop :=
  ∀ n, P11407973666542569976.a n = (A162540 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P11407973666542569976.correct : P11407973666542569976.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A162540, Nat.add_sub_cancel, A162540.P11407973666542569976.f1, A162540.P11407973666542569976.a, A162540.P13395131758421197773.a, A196506, A196506.P13094109565414344105.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A162540, Nat.add_sub_cancel, A162540.P11407973666542569976.f1, A162540.P11407973666542569976.a, A162540.P13395131758421197773.a, A196506, A196506.P13094109565414344105.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A162540

/-! ## A162540.P15427838209149458801

`2*A268484(n)-1`
-/

namespace A162540.P15427838209149458801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A268484 n - 1

end

end A162540.P15427838209149458801

namespace A162540

/-- `2*A268484(n)-1` -/
def P15427838209149458801.Spec : Prop :=
  ∀ n, P15427838209149458801.a n = A162540 n

end A162540

/-! ## A162540.P9737649894662457296

`∑[A108928(n+1)]+n`
-/

namespace A162540.P9737649894662457296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108928 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A162540.P9737649894662457296

namespace A162540

/-- `∑[A108928(n+1)]+n` -/
def P9737649894662457296.Spec : Prop :=
  ∀ n, P9737649894662457296.a n = A162540 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9737649894662457296.correct : P9737649894662457296.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162540] [A162540.P9737649894662457296.f1, A162540.P9737649894662457296.a, A162540.P13395131758421197773.a] [A108928, A108928.P15662389116913581176.a]

end A162540

/-! ## A162540.P6843446991785732152

`A199531(n+1)/2-1`
-/

namespace A162540.P6843446991785732152
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A199531 (n + 1) : ℚ) / 2 - 1

end

end A162540.P6843446991785732152

namespace A162540

/-- `A199531(n+1)/2-1` -/
def P6843446991785732152.Spec : Prop :=
  ∀ n, P6843446991785732152.a n = (A162540 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6843446991785732152.correct : P6843446991785732152.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162540] [A162540.P6843446991785732152.a, A162540.P13395131758421197773.a] [A199531, A199531.P5419283736454593924.a]

end A162540

/-! ## A162540.P13994976599847019408

`A358035(n+1)-2*n`
-/

namespace A162540.P13994976599847019408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358035 (n + 1) - (2 * n : ℤ)

end

end A162540.P13994976599847019408

namespace A162540

/-- `A358035(n+1)-2*n` -/
def P13994976599847019408.Spec : Prop :=
  ∀ n, P13994976599847019408.a n = A162540 n

end A162540

/-! ## A162540.P18207928941092287432

`A199833(n+1)-a(n-1)` with `a(0)=5`
-/

namespace A162540.P18207928941092287432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  A199833 (n + 1) - a (n - 1)

end

end A162540.P18207928941092287432

namespace A162540

/-- `A199833(n+1)-a(n-1)` -/
def P18207928941092287432.Spec : Prop :=
  ∀ n, P18207928941092287432.a n = A162540 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18207928941092287432.correct : P18207928941092287432.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162540] [A162540.P18207928941092287432.a, A162540.P13395131758421197773.a] [A199833, A199833.P3106740456241004658.a]

end A162540

/-! ## A162540.P17188702469395734382

`A089207(n+1)-A166464(n)`
-/

namespace A162540.P17188702469395734382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089207 (n + 1) - A166464 n

end

end A162540.P17188702469395734382

namespace A162540

/-- `A089207(n+1)-A166464(n)` -/
def P17188702469395734382.Spec : Prop :=
  ∀ n, P17188702469395734382.a n = A162540 n

end A162540

/-! ## A162540.P1740343839892840251

`A102094(n+1)-A199833(n+1)`
-/

namespace A162540.P1740343839892840251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102094 (n + 1) - A199833 (n + 1)

end

end A162540.P1740343839892840251

namespace A162540

/-- `A102094(n+1)-A199833(n+1)` -/
def P1740343839892840251.Spec : Prop :=
  ∀ n, P1740343839892840251.a n = A162540 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1740343839892840251.correct : P1740343839892840251.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162540] [A162540.P1740343839892840251.a, A162540.P13395131758421197773.a] [A102094, A102094.P1850624615912936497.a, A199833, A199833.P3106740456241004658.a]

end A162540

/-! ## A162540.P16294437263755122407

`Δ[A072819(n+1)-(n+1)²]`
-/

namespace A162540.P16294437263755122407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072819 (n + 1) - ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162540.P16294437263755122407

namespace A162540

/-- `Δ[A072819(n+1)-(n+1)²]` -/
def P16294437263755122407.Spec : Prop :=
  ∀ n, P16294437263755122407.a n = A162540 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16294437263755122407.correct : P16294437263755122407.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162540] [A162540.P16294437263755122407.f1, A162540.P16294437263755122407.a, A162540.P13395131758421197773.a] [A072819, A072819.P14090172225751623983.a, A008911, A008911.P13273812959186450040.a]

end A162540

/-! ## A162540.P6461105345572874729

`A005917(n+2)-(A005894(n+1)+A005894(n+1))`
-/

namespace A162540.P6461105345572874729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005917 (n + 2) - (A005894 (n + 1) + A005894 (n + 1))

end

end A162540.P6461105345572874729

namespace A162540

/-- `A005917(n+2)-(A005894(n+1)+A005894(n+1))` -/
def P6461105345572874729.Spec : Prop :=
  ∀ n, P6461105345572874729.a n = A162540 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6461105345572874729.correct : P6461105345572874729.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162540] [A162540.P6461105345572874729.a, A162540.P13395131758421197773.a] [A005894, A005894.P8041375310560838070.a, A005917, A005917.P593194106963301078.a]

end A162540

/-! ## A162540.P268490398792396962

`A193218(n+2)-(A057813(n+1)+A005894(n+1))`
-/

namespace A162540.P268490398792396962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193218 (n + 2) - (A057813 (n + 1) + A005894 (n + 1))

end

end A162540.P268490398792396962

namespace A162540

/-- `A193218(n+2)-(A057813(n+1)+A005894(n+1))` -/
def P268490398792396962.Spec : Prop :=
  ∀ n, P268490398792396962.a n = A162540 n

end A162540

/-! ## A162540.P5654969913058923278

`A005902(n+1)-(A049480(n+2)+A049480(n+2))`
-/

namespace A162540.P5654969913058923278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005902 (n + 1) - (A049480 (n + 2) + A049480 (n + 2))

end

end A162540.P5654969913058923278

namespace A162540

/-- `A005902(n+1)-(A049480(n+2)+A049480(n+2))` -/
def P5654969913058923278.Spec : Prop :=
  ∀ n, P5654969913058923278.a n = A162540 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5654969913058923278.correct : P5654969913058923278.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162540] [A162540.P5654969913058923278.a, A162540.P13395131758421197773.a] [A005902, A005902.P17180095149968854473.a, A049480, A049480.P2420942401070284196.a, A000290, A000290.P12206242496348924484.a, A100174, A100174.P14392812240721064556.a]

end A162540

/-!
# A162541: Primes p such that a splitting of the cyclic group Zp by the perfect 3-shift code {+-1,+-2,+-3} exists.

The programs for A162541, there is no canonical definition to state claims against.
-/

/-! ## A162541.P2536300963863497392

`∩[A040034(n+1), A040046(n+1)]`
-/

namespace A162541.P2536300963863497392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040034 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040046 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162541.P2536300963863497392

/-! ## A162541.P4415181241134379220

`∩[A040038(n+1), A040046(n+1)]`
-/

namespace A162541.P4415181241134379220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040038 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040046 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162541.P4415181241134379220

/-! ## A162541.P14011703214379533363

`∩[A040046(n+1), A040064(n+1)]`
-/

namespace A162541.P14011703214379533363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040064 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162541.P14011703214379533363

/-! ## A162541.P6383052793032448074

`∩[A040046(n+1), A332335(n+1)]`
-/

namespace A162541.P6383052793032448074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332335 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162541.P6383052793032448074

/-!
# A162543: A Chebyshev transform of the large Schroeder numbers A006318.

The programs for A162543, the canonical program `A162543.P1379307130518184547` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162543 has offset 0).

The definition of A162543 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162543.P1379307130518184547

`∑{#}[floor(n/2), (-1)^#*C(n-#, #)*A006318(n-2*#)]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A162543

/-- `∑{#}[floor(n/2), (-1)^#*C(n-#, #)*A006318(n-2*#)]` -/
def P1379307130518184547.Spec : Prop :=
  ∀ n, P1379307130518184547.a n = A162543 n

theorem P1379307130518184547.correct : P1379307130518184547.Spec := by
  intro n
  simp only [A162543]

end A162543

/-! ## A162543.P12648924459194018013

`A065033(Δ[A127632(n)]+n)`
-/

namespace A162543.P12648924459194018013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127632 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (f1 (n + 1) - f1 n + (n : ℤ)).toNat

end

end A162543.P12648924459194018013

namespace A162543

/-- `A065033(Δ[A127632(n)]+n)` -/
def P12648924459194018013.Spec : Prop :=
  ∀ n, P12648924459194018013.a n = A162543 n

end A162543

/-! ## A162543.P12092636633476016591

`A187183(A073075(n+1)+3)`
-/

namespace A162543.P12092636633476016591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187183 (A073075 (n + 1) + 3).toNat

end

end A162543.P12092636633476016591

namespace A162543

/-- `A187183(A073075(n+1)+3)` -/
def P12092636633476016591.Spec : Prop :=
  ∀ n, P12092636633476016591.a n = A162543 n

end A162543

/-!
# A162546: A Somos-4 variant: a(n) = (36*a(n-1)*a(n-3) - 68*a(n-2)^2)/a(n-4).

The programs for A162546, the canonical program `A162546.P4449368629757980474` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162546 has offset 0).

The definition of A162546 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162546.P4449368629757980474

`(36*a(n-1)*a(n-3)-68*a(n-2)²)/a(n-4)` with `a(0)=1, a(1)=1, a(2)=-16, a(3)=-644`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A162546

/-- `(36*a(n-1)*a(n-3)-68*a(n-2)²)/a(n-4)` -/
def P4449368629757980474.Spec : Prop :=
  ∀ n, P4449368629757980474.a n = (A162546 n : ℚ)

end A162546

/-!
# A162547: Somos-4 variant: if n!=4k+1, then a(n) = (4*a(n-1)*a(n-3) - 4*a(n-2)^2) / a(n-4), otherwise a(n) = 0, with a(-2) = a(-1) = a(0) = 1.

The programs for A162547, there is no canonical definition to state claims against.
-/

/-! ## A162547.P2223406806040759499

`∏[2^floor(n/2)]*A146559(n+1)`
-/

namespace A162547.P2223406806040759499
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) * (A146559 (n + 1) : ℚ)

end

end A162547.P2223406806040759499

/-! ## A162547.P12407710935820994323

`Δ[A099087(n)]*A060656(n)`
-/

namespace A162547.P12407710935820994323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099087 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A060656 n

end

end A162547.P12407710935820994323

/-! ## A162547.P1100628072567557754

`Δ[A099087(n)]*∏[A016116(n)]`
-/

namespace A162547.P1100628072567557754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099087 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * (∏ j ∈ Finset.range (n + 1), f2 j)

end

end A162547.P1100628072567557754

/-! ## A162547.P17090844768759143548

`∏[A016116(n)]*A138232(2*n)`
-/

namespace A162547.P17090844768759143548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) * A138232 (2 * n)

end

end A162547.P17090844768759143548

/-! ## A162547.P12001154757751064716

`∏[A016116(n+1)]*A046978(n+3)`
-/

namespace A162547.P12001154757751064716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) * A046978 (n + 3)

end

end A162547.P12001154757751064716

/-!
# A162548: A Chebyshev transform of the little Schroeder numbers A001003.

The programs for A162548, the canonical program `A162548.P7231852609785431725` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162548 has offset 0).

The definition of A162548 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 138 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A162548.P7231852609785431725

`(A162543(n)+A056594(n))/2`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A162548

/-- `(A162543(n)+A056594(n))/2` -/
def P7231852609785431725.Spec : Prop :=
  ∀ n, P7231852609785431725.a n = (A162548 n : ℚ)

end A162548

/-! ## A162548.P11713565340106275344

`A273943(A162543(n)+A056594(n))`
-/

namespace A162548.P11713565340106275344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A162543 n + A056594 n).toNat

end

end A162548.P11713565340106275344

namespace A162548

/-- `A273943(A162543(n)+A056594(n))` -/
def P11713565340106275344.Spec : Prop :=
  ∀ n, P11713565340106275344.a n = A162548 n

end A162548

/-! ## A162548.P6109609203258594752

`A300076(A162543(n))`
-/

namespace A162548.P6109609203258594752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300076 (A162543 n).toNat

end

end A162548.P6109609203258594752

namespace A162548

/-- `A300076(A162543(n))` -/
def P6109609203258594752.Spec : Prop :=
  ∀ n, P6109609203258594752.a n = A162548 n

end A162548

/-! ## A162548.P13218298377319676190

`A032742(A162543(n)+A056594(n))`
-/

namespace A162548.P13218298377319676190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A162543 n + A056594 n).toNat

end

end A162548.P13218298377319676190

namespace A162548

/-- `A032742(A162543(n)+A056594(n))` -/
def P13218298377319676190.Spec : Prop :=
  ∀ n, P13218298377319676190.a n = A162548 n

end A162548

/-!
# A162549: Table of Dyck words.

The programs for A162549, there is no canonical definition to state claims against.
-/

/-! ## A162549.P8279522657891516003

`char[2*n-A370222(n+1)]`
-/

namespace A162549.P8279522657891516003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A370222 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A162549.P8279522657891516003

/-! ## A162549.P9187617973742865865

`A179081(A082053(n+1)+A051717(A346596(n+1)))`
-/

namespace A162549.P9187617973742865865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179081 (A082053 (n + 1) + A051717 (A346596 (n + 1)).toNat).toNat

end

end A162549.P9187617973742865865

/-! ## A162549.P8297546984237328879

`A383287(A327249(n+1))`
-/

namespace A162549.P8297546984237328879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383287 (A327249 (n + 1)).toNat

end

end A162549.P8297546984237328879

/-! ## A162549.P7886950959306351647

`A341389(A256290(n+2)-2)`
-/

namespace A162549.P7886950959306351647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341389 (A256290 (n + 2) - 2).toNat

end

end A162549.P7886950959306351647

/-! ## A162549.P9063312340397161777

`A195467(A242474(n+1))%2`
-/

namespace A162549.P9063312340397161777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A195467 (A242474 (n + 1)).toNat) 2

end

end A162549.P9063312340397161777

/-!
# A162550: 2n repeated C_n times, where C_n = A000108(n) is a Catalan number.

The programs for A162550, the canonical program `A162550.P4693385428906052129` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162550 has offset 0).

The definition of A162550 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A072643, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A162550.P4693385428906052129

`2*A072643(n)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A162550

/-- `2*A072643(n)` -/
def P4693385428906052129.Spec : Prop :=
  ∀ n, P4693385428906052129.a n = A162550 n

theorem P4693385428906052129.correct : P4693385428906052129.Spec := by
  intro n
  simp only [A162550]

end A162550

/-! ## A162550.P3624223111127456064

`fp[A110199(n)]`
-/

namespace A162550.P3624223111127456064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110199 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A162550.P3624223111127456064

namespace A162550

/-- `fp[A110199(n)]` -/
def P3624223111127456064.Spec : Prop :=
  ∀ n, (P3624223111127456064.a n : ℤ) = A162550 n

end A162550

/-! ## A162550.P4156708245710182974

`∑{digits}[A071152(n), #]`
-/

namespace A162550.P4156708245710182974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071152 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A162550.P4156708245710182974

namespace A162550

/-- `∑{digits}[A071152(n), #]` -/
def P4156708245710182974.Spec : Prop :=
  ∀ n, (P4156708245710182974.a n : ℤ) = A162550 n

end A162550

/-! ## A162550.P11837804819514827845

`fp[∑[A126120(n)]]`
-/

namespace A162550.P11837804819514827845
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126120 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A162550.P11837804819514827845

namespace A162550

/-- `fp[∑[A126120(n)]]` -/
def P11837804819514827845.Spec : Prop :=
  ∀ n, (P11837804819514827845.a n : ℤ) = A162550 n

end A162550

/-! ## A162550.P8731816978996858372

`fp[A145972(∑[n])]`
-/

namespace A162550.P8731816978996858372
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145972 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A162550.P8731816978996858372

namespace A162550

/-- `fp[A145972(∑[n])]` -/
def P8731816978996858372.Spec : Prop :=
  ∀ n, (P8731816978996858372.a n : ℤ) = A162550 n

end A162550

/-! ## A162550.P1821240119254680226

`floor(log2(A194045(n)+1))`
-/

namespace A162550.P1821240119254680226
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A194045 n + 1).toNat

end

end A162550.P1821240119254680226

namespace A162550

/-- `floor(log2(A194045(n)+1))` -/
def P1821240119254680226.Spec : Prop :=
  ∀ n, (P1821240119254680226.a n : ℤ) = A162550 n

end A162550

/-! ## A162550.P6499022356131019172

`ceil(log2(A014486(n)+1))`
-/

namespace A162550.P6499022356131019172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A014486 n + 1 : ℝ)⌉

end

end A162550.P6499022356131019172

namespace A162550

/-- `ceil(log2(A014486(n)+1))` -/
def P6499022356131019172.Spec : Prop :=
  ∀ n, P6499022356131019172.a n = A162550 n

end A162550

/-! ## A162550.P17533837898708734686

`∑{digits}[2*A063171(n), #]`
-/

namespace A162550.P17533837898708734686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A063171 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A162550.P17533837898708734686

namespace A162550

/-- `∑{digits}[2*A063171(n), #]` -/
def P17533837898708734686.Spec : Prop :=
  ∀ n, (P17533837898708734686.a n : ℤ) = A162550 n

end A162550

/-! ## A162550.P11483233033374688539

`∑[2*char[A014137(n)]]`
-/

namespace A162550.P11483233033374688539
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014137 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (if ∃ j, f2 j = (n : ℤ) then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162550.P11483233033374688539

namespace A162550

/-- `∑[2*char[A014137(n)]]` -/
def P11483233033374688539.Spec : Prop :=
  ∀ n, (P11483233033374688539.a n : ℤ) = A162550 n

end A162550

/-! ## A162550.P18400890234139094770

`∑[2*char[A057551(n)]]`
-/

namespace A162550.P18400890234139094770
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057551 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (if ∃ j, f2 j = (n : ℤ) then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162550.P18400890234139094770

namespace A162550

/-- `∑[2*char[A057551(n)]]` -/
def P18400890234139094770.Spec : Prop :=
  ∀ n, (P18400890234139094770.a n : ℤ) = A162550 n

end A162550

/-! ## A162550.P2843482170902864702

`fp[∑[A097331(n+1)]]`
-/

namespace A162550.P2843482170902864702
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097331 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A162550.P2843482170902864702

namespace A162550

/-- `fp[∑[A097331(n+1)]]` -/
def P2843482170902864702.Spec : Prop :=
  ∀ n, (P2843482170902864702.a n : ℤ) = A162550 n

end A162550

/-! ## A162550.P11623343496215071055

`fp[A166588(n)-1]-1`
-/

namespace A162550.P11623343496215071055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166588 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 : ℤ) - 1

end

end A162550.P11623343496215071055

namespace A162550

/-- `fp[A166588(n)-1]-1` -/
def P11623343496215071055.Spec : Prop :=
  ∀ n, P11623343496215071055.a n = A162550 n

end A162550

/-! ## A162550.P13066079322092072608

`2*(A358551(n+1)-1)`
-/

namespace A162550.P13066079322092072608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A358551 (n + 1) - 1)

end

end A162550.P13066079322092072608

namespace A162550

/-- `2*(A358551(n+1)-1)` -/
def P13066079322092072608.Spec : Prop :=
  ∀ n, P13066079322092072608.a n = A162550 n

/-- Found by the tactic `unfold_references`. -/
theorem P13066079322092072608.correct : P13066079322092072608.Spec := by
  intro n
  simp only [A162550, Nat.add_sub_cancel, A162550.P13066079322092072608.a, A162550.P4693385428906052129.a, A072643, A072643.P12225597338338433714.f1, A072643.P12225597338338433714.a, A358551, A358551.P14086074353940531701.a, A014137, A014137.P1978746088953100721.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A162550

/-! ## A162550.P5531417186482640964

`A075302(A370291(n))`
-/

namespace A162550.P5531417186482640964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075302 (A370291 n).toNat

end

end A162550.P5531417186482640964

namespace A162550

/-- `A075302(A370291(n))` -/
def P5531417186482640964.Spec : Prop :=
  ∀ n, P5531417186482640964.a n = A162550 n

end A162550

/-! ## A162550.P16317306483701417988

`A007928(A358551(n+1))`
-/

namespace A162550.P16317306483701417988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007928 (A358551 (n + 1)).toNat

end

end A162550.P16317306483701417988

namespace A162550

/-- `A007928(A358551(n+1))` -/
def P16317306483701417988.Spec : Prop :=
  ∀ n, P16317306483701417988.a n = A162550 n

end A162550

/-! ## A162550.P18325500487796670930

`2*(A126306(n)+A057514(n))`
-/

namespace A162550.P18325500487796670930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A126306 n + A057514 n)

end

end A162550.P18325500487796670930

namespace A162550

/-- `2*(A126306(n)+A057514(n))` -/
def P18325500487796670930.Spec : Prop :=
  ∀ n, P18325500487796670930.a n = A162550 n

end A162550

/-! ## A162550.P9364446930047545787

`∑[2*char[A057550(n)]]`
-/

namespace A162550.P9364446930047545787
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057550 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (if ∃ j, f2 j = (n : ℤ) then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162550.P9364446930047545787

namespace A162550

/-- `∑[2*char[A057550(n)]]` -/
def P9364446930047545787.Spec : Prop :=
  ∀ n, (P9364446930047545787.a n : ℤ) = A162550 n

end A162550

/-!
# A162551: a(n) = 2 * C(2*n,n-1).

The programs for A162551, the canonical program `A162551.P10524967716150044895` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162551 has offset 0).

The definition of A162551 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162551.P10524967716150044895

`2*A001791(n)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A162551

/-- `2*A001791(n)` -/
def P10524967716150044895.Spec : Prop :=
  ∀ n, P10524967716150044895.a n = A162551 n

theorem P10524967716150044895.correct : P10524967716150044895.Spec := by
  intro n
  simp only [A162551]

end A162551

/-! ## A162551.P1388178410566777443

`2*n*A000108(n)`
-/

namespace A162551.P1388178410566777443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) * A000108 n

end

end A162551.P1388178410566777443

namespace A162551

/-- `2*n*A000108(n)` -/
def P1388178410566777443.Spec : Prop :=
  ∀ n, P1388178410566777443.a n = A162551 n

/-- Found by the tactic `unfold_references`. -/
theorem P1388178410566777443.correct : P1388178410566777443.Spec := by
  intro n
  simp only [A162551, Nat.add_sub_cancel, A162551.P1388178410566777443.a, A162551.P10524967716150044895.a, A000108, A000108.P17551949696095299361.a, A001791, A001791.P9713013280951293137.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A162551

/-! ## A162551.P1002398329138086827

`C(2*n+2, n+1)-A028329(n)`
-/

namespace A162551.P1002398329138086827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n + 2) (n + 1) : ℤ) - A028329 n

end

end A162551.P1002398329138086827

namespace A162551

/-- `C(2*n+2, n+1)-A028329(n)` -/
def P1002398329138086827.Spec : Prop :=
  ∀ n, P1002398329138086827.a n = A162551 n

end A162551

/-! ## A162551.P4680859697376980543

`2*∑{#}[n, C(n, #)*C(n, #+1)]`
-/

namespace A162551.P4680859697376980543
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * Nat.choose n (k + 1))

end

end A162551.P4680859697376980543

namespace A162551

/-- `2*∑{#}[n, C(n, #)*C(n, #+1)]` -/
def P4680859697376980543.Spec : Prop :=
  ∀ n, (P4680859697376980543.a n : ℤ) = A162551 n

end A162551

/-! ## A162551.P9265468792654074197

`2*∑{#}[n, (-1)^#*2^(n-#)*C(n, #)*C(#, floor(#/2))]*n`
-/

namespace A162551.P9265468792654074197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((∑ k ∈ Finset.range (f1 n + 1), ((-1) ^ k : ℚ) * (2 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (Nat.choose k ⌊(k : ℚ) / 2⌋.toNat : ℚ)) * (n : ℚ))

end

end A162551.P9265468792654074197

namespace A162551

/-- `2*∑{#}[n, (-1)^#*2^(n-#)*C(n, #)*C(#, floor(#/2))]*n` -/
def P9265468792654074197.Spec : Prop :=
  ∀ n, P9265468792654074197.a n = (A162551 n : ℚ)

end A162551

/-! ## A162551.P6199004583321846663

`Δ[A281593(n)]`
-/

namespace A162551.P6199004583321846663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281593 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162551.P6199004583321846663

namespace A162551

/-- `Δ[A281593(n)]` -/
def P6199004583321846663.Spec : Prop :=
  ∀ n, P6199004583321846663.a n = A162551 n

end A162551

/-! ## A162551.P9406223942031333445

`A238452(2*n)`
-/

namespace A162551.P9406223942031333445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238452 (2 * n)

end

end A162551.P9406223942031333445

namespace A162551

/-- `A238452(2*n)` -/
def P9406223942031333445.Spec : Prop :=
  ∀ n, P9406223942031333445.a n = A162551 n

end A162551

/-! ## A162551.P11171191175061594123

`n*A068875(n)`
-/

namespace A162551.P11171191175061594123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A068875 n

end

end A162551.P11171191175061594123

namespace A162551

/-- `n*A068875(n)` -/
def P11171191175061594123.Spec : Prop :=
  ∀ n, P11171191175061594123.a n = A162551 n

end A162551

/-! ## A162551.P6480982247626599409

`record[Δ[A057977(n)]]`
-/

namespace A162551.P6480982247626599409
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057977 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162551.P6480982247626599409

namespace A162551

/-- `record[Δ[A057977(n)]]` -/
def P6480982247626599409.Spec : Prop :=
  ∀ n, P6480982247626599409.a n = A162551 n

end A162551

/-! ## A162551.P13183021990413203193

`Δ[2*A279561(n)]`
-/

namespace A162551.P13183021990413203193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A279561 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162551.P13183021990413203193

namespace A162551

/-- `Δ[2*A279561(n)]` -/
def P13183021990413203193.Spec : Prop :=
  ∀ n, P13183021990413203193.a n = A162551 n

end A162551

/-! ## A162551.P514663591237684955

`record[n*A099363(n)]`
-/

namespace A162551.P514663591237684955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A099363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162551.P514663591237684955

namespace A162551

/-- `record[n*A099363(n)]` -/
def P514663591237684955.Spec : Prop :=
  ∀ n, P514663591237684955.a n = A162551 n

end A162551

/-! ## A162551.P17735423718478526167

`record[n*A126120(n)]`
-/

namespace A162551.P17735423718478526167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A126120 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162551.P17735423718478526167

namespace A162551

/-- `record[n*A126120(n)]` -/
def P17735423718478526167.Spec : Prop :=
  ∀ n, P17735423718478526167.a n = A162551 n

end A162551

/-! ## A162551.P15934781493656176312

`2*(A323229(n)-1)`
-/

namespace A162551.P15934781493656176312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A323229 n - 1)

end

end A162551.P15934781493656176312

namespace A162551

/-- `2*(A323229(n)-1)` -/
def P15934781493656176312.Spec : Prop :=
  ∀ n, P15934781493656176312.a n = A162551 n

end A162551

/-! ## A162551.P8620333426468606330

`A128650(n+2)/2`
-/

namespace A162551.P8620333426468606330
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128650 (n + 2) : ℚ) / 2

end

end A162551.P8620333426468606330

namespace A162551

/-- `A128650(n+2)/2` -/
def P8620333426468606330.Spec : Prop :=
  ∀ n, P8620333426468606330.a n = (A162551 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8620333426468606330.correct : P8620333426468606330.Spec := by
  intro n
  simp only [A162551, Nat.add_sub_cancel, A162551.P8620333426468606330.a, A162551.P10524967716150044895.a, A001791, A001791.P9713013280951293137.a, A128650, A128650.P16731929856799845103.a, A000108, A000108.P17551949696095299361.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A162551

/-! ## A162551.P1324275321768813899

`2*A037952(2*n)`
-/

namespace A162551.P1324275321768813899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A037952 (2 * n)

end

end A162551.P1324275321768813899

namespace A162551

/-- `2*A037952(2*n)` -/
def P1324275321768813899.Spec : Prop :=
  ∀ n, P1324275321768813899.a n = A162551 n

end A162551

/-! ## A162551.P5788305213299242127

`2*A037955(2*n)`
-/

namespace A162551.P5788305213299242127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A037955 (2 * n)

end

end A162551.P5788305213299242127

namespace A162551

/-- `2*A037955(2*n)` -/
def P5788305213299242127.Spec : Prop :=
  ∀ n, P5788305213299242127.a n = A162551 n

end A162551

/-! ## A162551.P13356096813708148270

`2/3*A062561(n)`
-/

namespace A162551.P13356096813708148270
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) / 3 * (A062561 n : ℚ)

end

end A162551.P13356096813708148270

namespace A162551

/-- `2/3*A062561(n)` -/
def P13356096813708148270.Spec : Prop :=
  ∀ n, P13356096813708148270.a n = (A162551 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13356096813708148270.correct : P13356096813708148270.Spec := by
  intro n
  simp only [A162551, Nat.add_sub_cancel, A162551.P13356096813708148270.a, A162551.P10524967716150044895.a, A001791, A001791.P9713013280951293137.a, A062561, A062561.P8999694222887573335.a, A000108, A000108.P17551949696095299361.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A162551

/-! ## A162551.P15572095073796448939

`n*(A131428(n)+1)`
-/

namespace A162551.P15572095073796448939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A131428 n + 1)

end

end A162551.P15572095073796448939

namespace A162551

/-- `n*(A131428(n)+1)` -/
def P15572095073796448939.Spec : Prop :=
  ∀ n, P15572095073796448939.a n = A162551 n

end A162551

/-! ## A162551.P2838821306243461833

`n*A262543(n+1)`
-/

namespace A162551.P2838821306243461833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A262543 (n + 1)

end

end A162551.P2838821306243461833

namespace A162551

/-- `n*A262543(n+1)` -/
def P2838821306243461833.Spec : Prop :=
  ∀ n, P2838821306243461833.a n = A162551 n

end A162551

/-!
# A162552: L.g.f.: log( Sum_{n>=0} x^(n^2) ), the log of the characteristic function of the squares.

The programs for A162552, there is no canonical definition to state claims against.
-/

/-! ## A162552.P14367639509196881341

`∑{d}[1+n, #*A308297(#)]`
-/

namespace A162552.P14367639509196881341
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A308297 d

end

end A162552.P14367639509196881341

/-!
# A162553: G.f.: A(x) = exp( Sum_{n>=1} A162552(n)^2*x^n/n ) where the l.g.f. of A162552 is the log of the characteristic function of the squares.

The programs for A162553, there is no canonical definition to state claims against.
-/

/-! ## A162553.P17536246765851477797

`A308975(3*n+2)+A055642(∏{e}[A072133(n), #+1])`
-/

namespace A162553.P17536246765851477797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072133 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308975 (3 * n + 2) + A055642 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1))

end

end A162553.P17536246765851477797

/-! ## A162553.P17077266883407756201

`A308975(3*n+2)+A055642(∏{e}[A214078(n²), #+1])`
-/

namespace A162553.P17077266883407756201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214078 (n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308975 (3 * n + 2) + A055642 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1))

end

end A162553.P17077266883407756201

/-!
# A162557: a(n) = ((3+sqrt(3))*(4+sqrt(3))^n+(3-sqrt(3))*(4-sqrt(3))^n)/6.

The programs for A162557, the canonical program `A162557.P8306289337867086119` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162557 has offset 0).

The definition of A162557 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162557.P16891228573704883961

`ogf((1-3x)/(1-8x+13x^2))`
-/

namespace A162557.P16891228573704883961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3] [1, -8, 13] n

end

end A162557.P16891228573704883961

namespace A162557

/-- `ogf((1-3x)/(1-8x+13x^2))` -/
def P16891228573704883961.Spec : Prop :=
  ∀ n, P16891228573704883961.a n = A162557 n

/-- Found by the tactic `generating_function`. -/
theorem P16891228573704883961.correct : P16891228573704883961.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A162557, Nat.add_sub_cancel, A162557.P16891228573704883961.a, A162557.P8306289337867086119.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A162557

/-! ## A162557.P8306289337867086119

`8*a(n-1)-13*a(n-2)` with `a(0)=1, a(1)=5`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A162557

/-- `8*a(n-1)-13*a(n-2)` -/
def P8306289337867086119.Spec : Prop :=
  ∀ n, P8306289337867086119.a n = A162557 n

theorem P8306289337867086119.correct : P8306289337867086119.Spec := by
  intro n
  simp only [A162557]

end A162557

/-! ## A162557.P11402346145503666399

`∑[A136777(1+n)]`
-/

namespace A162557.P11402346145503666399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136777 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162557.P11402346145503666399

namespace A162557

/-- `∑[A136777(1+n)]` -/
def P11402346145503666399.Spec : Prop :=
  ∀ n, P11402346145503666399.a n = A162557 n

end A162557

/-! ## A162557.P8045523278507214425

`∑{#}[n, C(n, #)*A086405(#)]`
-/

namespace A162557.P8045523278507214425
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A086405 k

end

end A162557.P8045523278507214425

namespace A162557

/-- `∑{#}[n, C(n, #)*A086405(#)]` -/
def P8045523278507214425.Spec : Prop :=
  ∀ n, P8045523278507214425.a n = A162557 n

end A162557

/-! ## A162557.P16382179810901337990

`A163470(n)/3`
-/

namespace A162557.P16382179810901337990
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163470 n : ℚ) / 3

end

end A162557.P16382179810901337990

namespace A162557

/-- `A163470(n)/3` -/
def P16382179810901337990.Spec : Prop :=
  ∀ n, P16382179810901337990.a n = (A162557 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16382179810901337990.correct : P16382179810901337990.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162557] [A162557.P16382179810901337990.a, A162557.P8306289337867086119.a] [A163470, A163470.P16832419038858848767.a]

end A162557

/-! ## A162557.P3626903748777089198

`Δ[A136784(n+1)/2]`
-/

namespace A162557.P3626903748777089198
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A136784 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162557.P3626903748777089198

namespace A162557

/-- `Δ[A136784(n+1)/2]` -/
def P3626903748777089198.Spec : Prop :=
  ∀ n, P3626903748777089198.a n = (A162557 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3626903748777089198.correct : P3626903748777089198.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162557] [A162557.P3626903748777089198.f1, A162557.P3626903748777089198.a, A162557.P8306289337867086119.a] [A136784, A136784.P10864623646059846194.a]

end A162557

/-! ## A162557.P14263164291370953366

`((3+sqrt(3))*(sqrt(3)+4)^n+(3-sqrt(3))*(4-sqrt(3))^n)/6`
-/

namespace A162557.P14263164291370953366
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((3 + Real.sqrt (3 : ℝ)) * (Real.sqrt (3 : ℝ) + 4) ^ n + (3 - Real.sqrt (3 : ℝ)) * (4 - Real.sqrt (3 : ℝ)) ^ n) / 6

end

end A162557.P14263164291370953366

namespace A162557

/-- `((3+sqrt(3))*(sqrt(3)+4)^n+(3-sqrt(3))*(4-sqrt(3))^n)/6` -/
def P14263164291370953366.Spec : Prop :=
  ∀ n, P14263164291370953366.a n = (A162557 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P14263164291370953366.correct : P14263164291370953366.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A162557, Nat.add_sub_cancel, A162557.P14263164291370953366.a, A162557.P8306289337867086119.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A162557, Nat.add_sub_cancel, A162557.P14263164291370953366.a, A162557.P8306289337867086119.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A162557

/-! ## A162557.P17630693767062306374

`∑{#}[n, (-1)^(n-#)*C(n, #)*A162558(#)]`
-/

namespace A162557.P17630693767062306374
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A162558 k : ℚ)

end

end A162557.P17630693767062306374

namespace A162557

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A162558(#)]` -/
def P17630693767062306374.Spec : Prop :=
  ∀ n, P17630693767062306374.a n = (A162557 n : ℚ)

end A162557

/-!
# A162558: a(n) = ((3+sqrt(3))*(5+sqrt(3))^n + (3-sqrt(3))*(5-sqrt(3))^n)/6.

The programs for A162558, the canonical program `A162558.P5986750557205246973` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162558 has offset 0).

The definition of A162558 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162558.P8225858553238978571

`ogf((1-4x)/(1-10x+22x^2))`
-/

namespace A162558.P8225858553238978571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4] [1, -10, 22] n

end

end A162558.P8225858553238978571

namespace A162558

/-- `ogf((1-4x)/(1-10x+22x^2))` -/
def P8225858553238978571.Spec : Prop :=
  ∀ n, P8225858553238978571.a n = A162558 n

/-- Found by the tactic `generating_function`. -/
theorem P8225858553238978571.correct : P8225858553238978571.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A162558, Nat.add_sub_cancel, A162558.P8225858553238978571.a, A162558.P5986750557205246973.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A162558

/-! ## A162558.P5986750557205246973

`10*a(n-1)-22*a(n-2)` with `a(0)=1, a(1)=6`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A162558

/-- `10*a(n-1)-22*a(n-2)` -/
def P5986750557205246973.Spec : Prop :=
  ∀ n, P5986750557205246973.a n = A162558 n

theorem P5986750557205246973.correct : P5986750557205246973.Spec := by
  intro n
  simp only [A162558]

end A162558

/-! ## A162558.P9081142227773944347

`A163471(n)/3`
-/

namespace A162558.P9081142227773944347
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163471 n : ℚ) / 3

end

end A162558.P9081142227773944347

namespace A162558

/-- `A163471(n)/3` -/
def P9081142227773944347.Spec : Prop :=
  ∀ n, P9081142227773944347.a n = (A162558 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9081142227773944347.correct : P9081142227773944347.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162558] [A162558.P9081142227773944347.a, A162558.P5986750557205246973.a] [A163471, A163471.P5787975317206011047.a]

end A162558

/-! ## A162558.P10159699309570621733

`∑{#}[n, C(n, #)*A162557(#)]`
-/

namespace A162558.P10159699309570621733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A162557 k

end

end A162558.P10159699309570621733

namespace A162558

/-- `∑{#}[n, C(n, #)*A162557(#)]` -/
def P10159699309570621733.Spec : Prop :=
  ∀ n, P10159699309570621733.a n = A162558 n

end A162558

/-! ## A162558.P10339991396229834105

`record[ratio[A163471(A352909(n+1))]]`
-/

namespace A162558.P10339991396229834105
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163471 (A352909 (n + 1)).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162558.P10339991396229834105

namespace A162558

/-- `record[ratio[A163471(A352909(n+1))]]` -/
def P10339991396229834105.Spec : Prop :=
  ∀ n, P10339991396229834105.a n = (A162558 n : ℚ)

end A162558

/-! ## A162558.P12085256117798605765

`(Δ[A143647(n)]-A143647(n))/3`
-/

namespace A162558.P12085256117798605765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143647 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n - A143647 n : ℚ) / 3

end

end A162558.P12085256117798605765

namespace A162558

/-- `(Δ[A143647(n)]-A143647(n))/3` -/
def P12085256117798605765.Spec : Prop :=
  ∀ n, P12085256117798605765.a n = (A162558 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12085256117798605765.correct : P12085256117798605765.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162558] [A162558.P12085256117798605765.f1, A162558.P12085256117798605765.a, A162558.P5986750557205246973.a] [A143647, A143647.P14834715568352761673.a]

end A162558

/-! ## A162558.P7077908000314672121

`(A162275(n)+A162275(n)-A162272(n))/3`
-/

namespace A162558.P7077908000314672121
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162275 n + (A162275 n - A162272 n) : ℚ) / 3

end

end A162558.P7077908000314672121

namespace A162558

/-- `(A162275(n)+A162275(n)-A162272(n))/3` -/
def P7077908000314672121.Spec : Prop :=
  ∀ n, P7077908000314672121.a n = (A162558 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7077908000314672121.correct : P7077908000314672121.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162558] [A162558.P7077908000314672121.a, A162558.P5986750557205246973.a] [A162272, A162272.P8909762715163668265.a, A162275, A162275.P11378674586530654501.a]

end A162558

/-! ## A162558.P16823026884058657102

`((3+sqrt(3))*(sqrt(3)+5)^n+(3-sqrt(3))*(5-sqrt(3))^n)/6`
-/

namespace A162558.P16823026884058657102
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((3 + Real.sqrt (3 : ℝ)) * (Real.sqrt (3 : ℝ) + 5) ^ n + (3 - Real.sqrt (3 : ℝ)) * (5 - Real.sqrt (3 : ℝ)) ^ n) / 6

end

end A162558.P16823026884058657102

namespace A162558

/-- `((3+sqrt(3))*(sqrt(3)+5)^n+(3-sqrt(3))*(5-sqrt(3))^n)/6` -/
def P16823026884058657102.Spec : Prop :=
  ∀ n, P16823026884058657102.a n = (A162558 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P16823026884058657102.correct : P16823026884058657102.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A162558, Nat.add_sub_cancel, A162558.P16823026884058657102.a, A162558.P5986750557205246973.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A162558, Nat.add_sub_cancel, A162558.P16823026884058657102.a, A162558.P5986750557205246973.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A162558

/-!
# A162559: a(n) = ((4+sqrt(3))*(1+sqrt(3))^n + (4-sqrt(3))*(1-sqrt(3))^n)/2.

The programs for A162559, the canonical program `A162559.P14391144251727932533` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162559 has offset 0).

The definition of A162559 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162559.P10350982331571998443

`ogf((4-x)/(1-2x-2x^2))`
-/

namespace A162559.P10350982331571998443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -1] [1, -2, -2] n

end

end A162559.P10350982331571998443

namespace A162559

/-- `ogf((4-x)/(1-2x-2x^2))` -/
def P10350982331571998443.Spec : Prop :=
  ∀ n, P10350982331571998443.a n = A162559 n

/-- Found by the tactic `generating_function`. -/
theorem P10350982331571998443.correct : P10350982331571998443.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A162559, Nat.add_sub_cancel, A162559.P10350982331571998443.a, A162559.P14391144251727932533.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A162559

/-! ## A162559.P14391144251727932533

`2*a(n-1)+2*a(n-2)` with `a(0)=4, a(1)=7`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A162559

/-- `2*a(n-1)+2*a(n-2)` -/
def P14391144251727932533.Spec : Prop :=
  ∀ n, (P14391144251727932533.a n : ℤ) = A162559 n

theorem P14391144251727932533.correct : P14391144251727932533.Spec := by
  intro n
  simp only [A162559]

end A162559

/-! ## A162559.P17202549924357389666

`2*(a(n-1)+a(n-2))` with `a(0)=4, a(1)=7`
-/

namespace A162559.P17202549924357389666
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4, 7] fun n a =>
  2 * (a (n - 1) + a (n - 2))

end

end A162559.P17202549924357389666

namespace A162559

/-- `2*(a(n-1)+a(n-2))` -/
def P17202549924357389666.Spec : Prop :=
  ∀ n, (P17202549924357389666.a n : ℤ) = A162559 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17202549924357389666.correct : P17202549924357389666.Spec := by
  intro n
  simp only [A162559, Nat.add_sub_cancel, A162559.P17202549924357389666.a, A162559.P14391144251727932533.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A162559

/-! ## A162559.P594965472809999609

`2*(a(n-1)-ceil(-a(n-2)))` with `a(0)=4, a(1)=7`

`ceil` is left out, it is the identity on integers.
-/

namespace A162559.P594965472809999609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 7] fun n a =>
  2 * (a (n - 1) - (-a (n - 2)))

end

end A162559.P594965472809999609

namespace A162559

/-- `2*(a(n-1)-ceil(-a(n-2)))` -/
def P594965472809999609.Spec : Prop :=
  ∀ n, P594965472809999609.a n = A162559 n

/-- Found by the tactic `keepers_merged`. -/
theorem P594965472809999609.correct : P594965472809999609.Spec := by
  sequence_tactic Tactics.keepers_merged [A162559] [A162559.P594965472809999609.a, A162559.P14391144251727932533.a] []

end A162559

/-! ## A162559.P982471686088718096

`2*(a(n-1)-round(-a(n-2)))` with `a(0)=4, a(1)=7`

`round` is left out, it is the identity on integers.
-/

namespace A162559.P982471686088718096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 7] fun n a =>
  2 * (a (n - 1) - (-a (n - 2)))

end

end A162559.P982471686088718096

namespace A162559

/-- `2*(a(n-1)-round(-a(n-2)))` -/
def P982471686088718096.Spec : Prop :=
  ∀ n, P982471686088718096.a n = A162559 n

/-- Found by the tactic `keepers_merged`. -/
theorem P982471686088718096.correct : P982471686088718096.Spec := by
  sequence_tactic Tactics.keepers_merged [A162559] [A162559.P982471686088718096.a, A162559.P14391144251727932533.a] []

end A162559

/-! ## A162559.P12681633201430114006

`(a(n-1)+a(n-2))/sqrt(1/4)` with `a(0)=4, a(1)=7`
-/

namespace A162559.P12681633201430114006
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [4, 7] fun n a =>
  (a (n - 1) + a (n - 2)) / Real.sqrt ((1 : ℚ) / 4 : ℝ)

end

end A162559.P12681633201430114006

namespace A162559

/-- `(a(n-1)+a(n-2))/sqrt(1/4)` -/
def P12681633201430114006.Spec : Prop :=
  ∀ n, P12681633201430114006.a n = (A162559 n : ℝ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P12681633201430114006.correct : P12681633201430114006.Spec := by
  sequence_tactic Tactics.offset_window_closers [A162559] [A162559.P12681633201430114006.a, A162559.P14391144251727932533.a] []

end A162559

/-! ## A162559.P14282753416177770742

`2-2*(1-a(n-1)-a(n-2))` with `a(0)=4, a(1)=7`
-/

namespace A162559.P14282753416177770742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 7] fun n a =>
  2 - 2 * (1 - a (n - 1) - a (n - 2))

end

end A162559.P14282753416177770742

namespace A162559

/-- `2-2*(1-a(n-1)-a(n-2))` -/
def P14282753416177770742.Spec : Prop :=
  ∀ n, P14282753416177770742.a n = A162559 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14282753416177770742.correct : P14282753416177770742.Spec := by
  sequence_tactic Tactics.keepers_merged [A162559] [A162559.P14282753416177770742.a, A162559.P14391144251727932533.a] []

end A162559

/-! ## A162559.P9675646895160855174

`a(n-1)+a(n-2)+a(n-1)+a(n-2)` with `a(0)=4, a(1)=7`
-/

namespace A162559.P9675646895160855174
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4, 7] fun n a =>
  a (n - 1) + (a (n - 2) + (a (n - 1) + a (n - 2)))

end

end A162559.P9675646895160855174

namespace A162559

/-- `a(n-1)+a(n-2)+a(n-1)+a(n-2)` -/
def P9675646895160855174.Spec : Prop :=
  ∀ n, (P9675646895160855174.a n : ℤ) = A162559 n

/-- Found by the tactic `unfold_ring`. -/
theorem P9675646895160855174.correct : P9675646895160855174.Spec := by
  intro n
  simp only [A162559, Nat.add_sub_cancel, A162559.P9675646895160855174.a, A162559.P14391144251727932533.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A162559

/-! ## A162559.P845573489453631303

`∑{#}[n, C(n, #)*A162766(#+1)]`
-/

namespace A162559.P845573489453631303
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A162766 (k + 1)

end

end A162559.P845573489453631303

namespace A162559

/-- `∑{#}[n, C(n, #)*A162766(#+1)]` -/
def P845573489453631303.Spec : Prop :=
  ∀ n, P845573489453631303.a n = A162559 n

end A162559

/-! ## A162559.P17473368192266924637

`A080040(n)+Δ[A028859(n)]`
-/

namespace A162559.P17473368192266924637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028859 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080040 n + (f1 (n + 1) - f1 n)

end

end A162559.P17473368192266924637

namespace A162559

/-- `A080040(n)+Δ[A028859(n)]` -/
def P17473368192266924637.Spec : Prop :=
  ∀ n, P17473368192266924637.a n = A162559 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17473368192266924637.correct : P17473368192266924637.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162559] [A162559.P17473368192266924637.f1, A162559.P17473368192266924637.a, A162559.P14391144251727932533.a] [A028859, A028859.P2844454633362135006.a, A080040, A080040.P13554563392356567984.a]

end A162559

/-! ## A162559.P14571548076894213141

`A083337(n+1)+A026150(n)`
-/

namespace A162559.P14571548076894213141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083337 (n + 1) + A026150 n

end

end A162559.P14571548076894213141

namespace A162559

/-- `A083337(n+1)+A026150(n)` -/
def P14571548076894213141.Spec : Prop :=
  ∀ n, P14571548076894213141.a n = A162559 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14571548076894213141.correct : P14571548076894213141.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162559] [A162559.P14571548076894213141.a, A162559.P14391144251727932533.a] [A026150, A026150.P9924932656140297593.a, A083337, A083337.P3424264278947881640.a]

end A162559

/-! ## A162559.P17344746393581531915

`A080040(n)+A052945(n+1)`
-/

namespace A162559.P17344746393581531915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080040 n + A052945 (n + 1)

end

end A162559.P17344746393581531915

namespace A162559

/-- `A080040(n)+A052945(n+1)` -/
def P17344746393581531915.Spec : Prop :=
  ∀ n, P17344746393581531915.a n = A162559 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17344746393581531915.correct : P17344746393581531915.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162559] [A162559.P17344746393581531915.a, A162559.P14391144251727932533.a] [A052945, A052945.P3457878619843099141.a, A080040, A080040.P13554563392356567984.a]

end A162559

/-! ## A162559.P16488372627816399246

`A028859(n+1)-A028860(n)`
-/

namespace A162559.P16488372627816399246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028859 (n + 1) - A028860 n

end

end A162559.P16488372627816399246

namespace A162559

/-- `A028859(n+1)-A028860(n)` -/
def P16488372627816399246.Spec : Prop :=
  ∀ n, P16488372627816399246.a n = A162559 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16488372627816399246.correct : P16488372627816399246.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162559] [A162559.P16488372627816399246.a, A162559.P14391144251727932533.a] [A028859, A028859.P2844454633362135006.a, A028860, A028860.P5485938680263245250.a]

end A162559

/-! ## A162559.P15876664321562643130

`A287594(n)+A094306(n+2)`
-/

namespace A162559.P15876664321562643130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287594 n + A094306 (n + 2)

end

end A162559.P15876664321562643130

namespace A162559

/-- `A287594(n)+A094306(n+2)` -/
def P15876664321562643130.Spec : Prop :=
  ∀ n, P15876664321562643130.a n = A162559 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15876664321562643130.correct : P15876664321562643130.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162559] [A162559.P15876664321562643130.a, A162559.P14391144251727932533.a] [A094306, A094306.P3055788036748361225.a, A287594, A287594.P913544811923215527.a, A080040, A080040.P13554563392356567984.a]

end A162559

/-! ## A162559.P17187576330026367189

`A083337(n)+2*A080040(n)`
-/

namespace A162559.P17187576330026367189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083337 n + 2 * A080040 n

end

end A162559.P17187576330026367189

namespace A162559

/-- `A083337(n)+2*A080040(n)` -/
def P17187576330026367189.Spec : Prop :=
  ∀ n, P17187576330026367189.a n = A162559 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17187576330026367189.correct : P17187576330026367189.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162559] [A162559.P17187576330026367189.a, A162559.P14391144251727932533.a] [A080040, A080040.P13554563392356567984.a, A083337, A083337.P3424264278947881640.a]

end A162559

/-! ## A162559.P11622091011740096437

`A052945(n+1)+2*A026150(n)`
-/

namespace A162559.P11622091011740096437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052945 (n + 1) + 2 * A026150 n

end

end A162559.P11622091011740096437

namespace A162559

/-- `A052945(n+1)+2*A026150(n)` -/
def P11622091011740096437.Spec : Prop :=
  ∀ n, P11622091011740096437.a n = A162559 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11622091011740096437.correct : P11622091011740096437.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162559] [A162559.P11622091011740096437.a, A162559.P14391144251727932533.a] [A026150, A026150.P9924932656140297593.a, A052945, A052945.P3457878619843099141.a]

end A162559

/-! ## A162559.P17748904040946252188

`A026150(n+1)+3*A026150(n)`
-/

namespace A162559.P17748904040946252188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026150 (n + 1) + 3 * A026150 n

end

end A162559.P17748904040946252188

namespace A162559

/-- `A026150(n+1)+3*A026150(n)` -/
def P17748904040946252188.Spec : Prop :=
  ∀ n, P17748904040946252188.a n = A162559 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17748904040946252188.correct : P17748904040946252188.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162559] [A162559.P17748904040946252188.a, A162559.P14391144251727932533.a] [A026150, A026150.P9924932656140297593.a]

end A162559

/-! ## A162559.P5082391196148592175

`A160572(2*n+1)+A083337(n+1)`
-/

namespace A162559.P5082391196148592175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160572 (2 * n + 1) + A083337 (n + 1)

end

end A162559.P5082391196148592175

namespace A162559

/-- `A160572(2*n+1)+A083337(n+1)` -/
def P5082391196148592175.Spec : Prop :=
  ∀ n, P5082391196148592175.a n = A162559 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5082391196148592175.correct : P5082391196148592175.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162559] [A162559.P5082391196148592175.a, A162559.P14391144251727932533.a] [A083337, A083337.P3424264278947881640.a, A160572, A160572.P1110752825214206468.a]

end A162559

/-! ## A162559.P14585862809932313327

`A026150(n)+∑[A080040(n)+A026150(n)]`
-/

namespace A162559.P14585862809932313327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080040 n + A026150 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026150 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162559.P14585862809932313327

namespace A162559

/-- `A026150(n)+∑[A080040(n)+A026150(n)]` -/
def P14585862809932313327.Spec : Prop :=
  ∀ n, P14585862809932313327.a n = A162559 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14585862809932313327.correct : P14585862809932313327.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162559] [A162559.P14585862809932313327.f1, A162559.P14585862809932313327.a, A162559.P14391144251727932533.a] [A026150, A026150.P9924932656140297593.a, A080040, A080040.P13554563392356567984.a]

end A162559

/-! ## A162559.P8223939738683815186

`A026150(n+1)+A080040(n)+A026150(n)`
-/

namespace A162559.P8223939738683815186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026150 (n + 1) + (A080040 n + A026150 n)

end

end A162559.P8223939738683815186

namespace A162559

/-- `A026150(n+1)+A080040(n)+A026150(n)` -/
def P8223939738683815186.Spec : Prop :=
  ∀ n, P8223939738683815186.a n = A162559 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8223939738683815186.correct : P8223939738683815186.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162559] [A162559.P8223939738683815186.a, A162559.P14391144251727932533.a] [A026150, A026150.P9924932656140297593.a, A080040, A080040.P13554563392356567984.a]

end A162559

/-!
# A162560: a(n) = (4+sqrt(3))*(3+sqrt(3))^n + (4-sqrt(3))*(3-sqrt(3))^n.

The programs for A162560, there is no canonical definition to state claims against.
-/

/-! ## A162560.P5496853490229182538

`6*a(n-1)-6*a(n-2)` with `a(0)=3, a(1)=8`
-/

namespace A162560.P5496853490229182538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 8] fun n a =>
  6 * a (n - 1) - 6 * a (n - 2)

end

end A162560.P5496853490229182538

/-! ## A162560.P11360712467425168806

`ogf((3-10x)/(1-6x+6x^2))`
-/

namespace A162560.P11360712467425168806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -10] [1, -6, 6] n

end

end A162560.P11360712467425168806

/-! ## A162560.P7559548824923229622

`6*(a(n-1)-a(n-2))` with `a(0)=3, a(1)=8`
-/

namespace A162560.P7559548824923229622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 8] fun n a =>
  6 * (a (n - 1) - a (n - 2))

end

end A162560.P7559548824923229622

/-! ## A162560.P11641623271407435959

`A094433(n+1)+A094433(n+2)`
-/

namespace A162560.P11641623271407435959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094433 (n + 1) + A094433 (n + 2)

end

end A162560.P11641623271407435959

/-! ## A162560.P15736554478228769010

`A094434(n+1)+∑[A083881(n)]+2`
-/

namespace A162560.P15736554478228769010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083881 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094434 (n + 1) + (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A162560.P15736554478228769010

/-! ## A162560.P8576071511027948626

`A094434(n+1)+∑[A083881(A028310(n))]`
-/

namespace A162560.P8576071511027948626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083881 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094434 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162560.P8576071511027948626

/-! ## A162560.P12617983888280824234

`4*A083881(n)-A086405(n)`
-/

namespace A162560.P12617983888280824234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A083881 n - A086405 n

end

end A162560.P12617983888280824234

/-! ## A162560.P571425247494883041

`A162814(n)-Δ[A094434(n+1)]`
-/

namespace A162560.P571425247494883041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094434 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162814 n - (f1 (n + 1) - f1 n)

end

end A162560.P571425247494883041

/-!
# A162561: a(n) = ((4+sqrt(3))*(5+sqrt(3))^nv+v(4-sqrt(3))*(5-sqrt(3))^n)/2.

The programs for A162561, the canonical program `A162561.P623083873253464604` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162561 has offset 0).

The definition of A162561 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162561.P11497888389166562245

`ogf((4-17x)/(1-10x+22x^2))`
-/

namespace A162561.P11497888389166562245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -17] [1, -10, 22] n

end

end A162561.P11497888389166562245

namespace A162561

/-- `ogf((4-17x)/(1-10x+22x^2))` -/
def P11497888389166562245.Spec : Prop :=
  ∀ n, P11497888389166562245.a n = A162561 n

/-- Found by the tactic `generating_function`. -/
theorem P11497888389166562245.correct : P11497888389166562245.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A162561, Nat.add_sub_cancel, A162561.P11497888389166562245.a, A162561.P623083873253464604.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A162561

/-! ## A162561.P623083873253464604

`10*a(n-1)-22*a(n-2)` with `a(0)=4, a(1)=23`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A162561

/-- `10*a(n-1)-22*a(n-2)` -/
def P623083873253464604.Spec : Prop :=
  ∀ n, P623083873253464604.a n = A162561 n

theorem P623083873253464604.correct : P623083873253464604.Spec := by
  intro n
  simp only [A162561]

end A162561

/-! ## A162561.P7722453420662483609

`Δ[A143647(n)]`
-/

namespace A162561.P7722453420662483609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143647 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162561.P7722453420662483609

namespace A162561

/-- `Δ[A143647(n)]` -/
def P7722453420662483609.Spec : Prop :=
  ∀ n, P7722453420662483609.a n = A162561 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7722453420662483609.correct : P7722453420662483609.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162561] [A162561.P7722453420662483609.f1, A162561.P7722453420662483609.a, A162561.P623083873253464604.a] [A143647, A143647.P14834715568352761673.a]

end A162561

/-! ## A162561.P6742494004828385998

`Δ[∑{#}[n, C(n, #)*A083882(#)]]`
-/

namespace A162561.P6742494004828385998
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), (Nat.choose n k : ℤ) * A083882 k

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162561.P6742494004828385998

namespace A162561

/-- `Δ[∑{#}[n, C(n, #)*A083882(#)]]` -/
def P6742494004828385998.Spec : Prop :=
  ∀ n, P6742494004828385998.a n = A162561 n

end A162561

/-! ## A162561.P13553651783062739901

`A163471(n)+A143647(n)`
-/

namespace A162561.P13553651783062739901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163471 n + A143647 n

end

end A162561.P13553651783062739901

namespace A162561

/-- `A163471(n)+A143647(n)` -/
def P13553651783062739901.Spec : Prop :=
  ∀ n, P13553651783062739901.a n = A162561 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13553651783062739901.correct : P13553651783062739901.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162561] [A162561.P13553651783062739901.a, A162561.P623083873253464604.a] [A143647, A143647.P14834715568352761673.a, A163471, A163471.P5787975317206011047.a]

end A162561

/-! ## A162561.P2991640336186462234

`A143647(n+1)-A143647(n)`
-/

namespace A162561.P2991640336186462234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143647 (n + 1) - A143647 n

end

end A162561.P2991640336186462234

namespace A162561

/-- `A143647(n+1)-A143647(n)` -/
def P2991640336186462234.Spec : Prop :=
  ∀ n, P2991640336186462234.a n = A162561 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2991640336186462234.correct : P2991640336186462234.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162561] [A162561.P2991640336186462234.a, A162561.P623083873253464604.a] [A143647, A143647.P14834715568352761673.a]

end A162561

/-! ## A162561.P107841034826114920

`A162275(n)+2*A143647(n)`
-/

namespace A162561.P107841034826114920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162275 n + 2 * A143647 n

end

end A162561.P107841034826114920

namespace A162561

/-- `A162275(n)+2*A143647(n)` -/
def P107841034826114920.Spec : Prop :=
  ∀ n, P107841034826114920.a n = A162561 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P107841034826114920.correct : P107841034826114920.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162561] [A162561.P107841034826114920.a, A162561.P623083873253464604.a] [A143647, A143647.P14834715568352761673.a, A162275, A162275.P11378674586530654501.a]

end A162561

/-! ## A162561.P1895233952991084759

`A163471(n)+A163471(n)-A162275(n)`
-/

namespace A162561.P1895233952991084759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163471 n + (A163471 n - A162275 n)

end

end A162561.P1895233952991084759

namespace A162561

/-- `A163471(n)+A163471(n)-A162275(n)` -/
def P1895233952991084759.Spec : Prop :=
  ∀ n, P1895233952991084759.a n = A162561 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1895233952991084759.correct : P1895233952991084759.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162561] [A162561.P1895233952991084759.a, A162561.P623083873253464604.a] [A162275, A162275.P11378674586530654501.a, A163471, A163471.P5787975317206011047.a]

end A162561

/-! ## A162561.P1278565677177505886

`Δ[A162275(n)-A162272(n)]`
-/

namespace A162561.P1278565677177505886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162275 n - A162272 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162561.P1278565677177505886

namespace A162561

/-- `Δ[A162275(n)-A162272(n)]` -/
def P1278565677177505886.Spec : Prop :=
  ∀ n, P1278565677177505886.a n = A162561 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1278565677177505886.correct : P1278565677177505886.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162561] [A162561.P1278565677177505886.f1, A162561.P1278565677177505886.a, A162561.P623083873253464604.a] [A162272, A162272.P8909762715163668265.a, A162275, A162275.P11378674586530654501.a]

end A162561

/-! ## A162561.P2526232257597771051

`2*A163471(n)-A162275(n)`
-/

namespace A162561.P2526232257597771051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A163471 n - A162275 n

end

end A162561.P2526232257597771051

namespace A162561

/-- `2*A163471(n)-A162275(n)` -/
def P2526232257597771051.Spec : Prop :=
  ∀ n, P2526232257597771051.a n = A162561 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2526232257597771051.correct : P2526232257597771051.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162561] [A162561.P2526232257597771051.a, A162561.P623083873253464604.a] [A162275, A162275.P11378674586530654501.a, A163471, A163471.P5787975317206011047.a]

end A162561

/-!
# A162562: a(n) = ((5+sqrt(3))*(1+sqrt(3))^n + (5-sqrt(3))*(1-sqrt(3))^n)/2.

The programs for A162562, the canonical program `A162562.P16966530252697892828` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162562 has offset 0).

The definition of A162562 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162562.P13298664194870318005

`ogf((5-2x)/(1-2x-2x^2))`
-/

namespace A162562.P13298664194870318005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -2] [1, -2, -2] n

end

end A162562.P13298664194870318005

namespace A162562

/-- `ogf((5-2x)/(1-2x-2x^2))` -/
def P13298664194870318005.Spec : Prop :=
  ∀ n, P13298664194870318005.a n = A162562 n

/-- Found by the tactic `generating_function`. -/
theorem P13298664194870318005.correct : P13298664194870318005.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A162562, Nat.add_sub_cancel, A162562.P13298664194870318005.a, A162562.P16966530252697892828.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A162562

/-! ## A162562.P16966530252697892828

`2*a(n-1)+2*a(n-2)` with `a(0)=5, a(1)=8`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A162562

/-- `2*a(n-1)+2*a(n-2)` -/
def P16966530252697892828.Spec : Prop :=
  ∀ n, (P16966530252697892828.a n : ℤ) = A162562 n

theorem P16966530252697892828.correct : P16966530252697892828.Spec := by
  intro n
  simp only [A162562]

end A162562

/-! ## A162562.P4295131229689469457

`2*(a(n-1)+a(n-2))` with `a(0)=5, a(1)=8`
-/

namespace A162562.P4295131229689469457
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5, 8] fun n a =>
  2 * (a (n - 1) + a (n - 2))

end

end A162562.P4295131229689469457

namespace A162562

/-- `2*(a(n-1)+a(n-2))` -/
def P4295131229689469457.Spec : Prop :=
  ∀ n, (P4295131229689469457.a n : ℤ) = A162562 n

/-- Found by the tactic `unfold_ring`. -/
theorem P4295131229689469457.correct : P4295131229689469457.Spec := by
  intro n
  simp only [A162562, Nat.add_sub_cancel, A162562.P4295131229689469457.a, A162562.P16966530252697892828.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A162562

/-! ## A162562.P15193810950774674861

`2*(a(n-1)-ceil(-a(n-2)))` with `a(0)=5, a(1)=8`

`ceil` is left out, it is the identity on integers.
-/

namespace A162562.P15193810950774674861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 8] fun n a =>
  2 * (a (n - 1) - (-a (n - 2)))

end

end A162562.P15193810950774674861

namespace A162562

/-- `2*(a(n-1)-ceil(-a(n-2)))` -/
def P15193810950774674861.Spec : Prop :=
  ∀ n, P15193810950774674861.a n = A162562 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15193810950774674861.correct : P15193810950774674861.Spec := by
  sequence_tactic Tactics.keepers_merged [A162562] [A162562.P15193810950774674861.a, A162562.P16966530252697892828.a] []

end A162562

/-! ## A162562.P18347249516038271169

`2-2*(1-a(n-1)-a(n-2))` with `a(0)=5, a(1)=8`
-/

namespace A162562.P18347249516038271169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 8] fun n a =>
  2 - 2 * (1 - a (n - 1) - a (n - 2))

end

end A162562.P18347249516038271169

namespace A162562

/-- `2-2*(1-a(n-1)-a(n-2))` -/
def P18347249516038271169.Spec : Prop :=
  ∀ n, P18347249516038271169.a n = A162562 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18347249516038271169.correct : P18347249516038271169.Spec := by
  sequence_tactic Tactics.keepers_merged [A162562] [A162562.P18347249516038271169.a, A162562.P16966530252697892828.a] []

end A162562

/-! ## A162562.P11416692195786903254

`a(n-1)+a(n-2)+a(n-1)+a(n-2)` with `a(0)=5, a(1)=8`
-/

namespace A162562.P11416692195786903254
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5, 8] fun n a =>
  a (n - 1) + (a (n - 2) + (a (n - 1) + a (n - 2)))

end

end A162562.P11416692195786903254

namespace A162562

/-- `a(n-1)+a(n-2)+a(n-1)+a(n-2)` -/
def P11416692195786903254.Spec : Prop :=
  ∀ n, (P11416692195786903254.a n : ℤ) = A162562 n

/-- Found by the tactic `unfold_ring`. -/
theorem P11416692195786903254.correct : P11416692195786903254.Spec := by
  intro n
  simp only [A162562, Nat.add_sub_cancel, A162562.P11416692195786903254.a, A162562.P16966530252697892828.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A162562

/-! ## A162562.P15147021519437235747

`((5+sqrt(3))*(1+sqrt(3))^n+(5-sqrt(3))*(1-sqrt(3))^n)/2`
-/

namespace A162562.P15147021519437235747
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((5 + Real.sqrt (3 : ℝ)) * (1 + Real.sqrt (3 : ℝ)) ^ n + (5 - Real.sqrt (3 : ℝ)) * (1 - Real.sqrt (3 : ℝ)) ^ n) / 2

end

end A162562.P15147021519437235747

namespace A162562

/-- `((5+sqrt(3))*(1+sqrt(3))^n+(5-sqrt(3))*(1-sqrt(3))^n)/2` -/
def P15147021519437235747.Spec : Prop :=
  ∀ n, P15147021519437235747.a n = (A162562 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P15147021519437235747.correct : P15147021519437235747.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A162562, Nat.add_sub_cancel, A162562.P15147021519437235747.a, A162562.P16966530252697892828.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A162562, Nat.add_sub_cancel, A162562.P15147021519437235747.a, A162562.P16966530252697892828.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A162562

/-! ## A162562.P9771359661193909566

`∑{#}[n, C(n, #)*A162813(#+1)]`
-/

namespace A162562.P9771359661193909566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A162813 (k + 1)

end

end A162562.P9771359661193909566

namespace A162562

/-- `∑{#}[n, C(n, #)*A162813(#+1)]` -/
def P9771359661193909566.Spec : Prop :=
  ∀ n, P9771359661193909566.a n = A162562 n

end A162562

/-! ## A162562.P13487037250229142879

`A162559(n)+A026150(n)`
-/

namespace A162562.P13487037250229142879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162559 n + A026150 n

end

end A162562.P13487037250229142879

namespace A162562

/-- `A162559(n)+A026150(n)` -/
def P13487037250229142879.Spec : Prop :=
  ∀ n, P13487037250229142879.a n = A162562 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13487037250229142879.correct : P13487037250229142879.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162562] [A162562.P13487037250229142879.a, A162562.P16966530252697892828.a] [A026150, A026150.P9924932656140297593.a, A162559, A162559.P14391144251727932533.a]

end A162562

/-! ## A162562.P13869123825502838031

`Δ[A083337(n)+A028859(n)]`
-/

namespace A162562.P13869123825502838031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083337 n + A028859 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162562.P13869123825502838031

namespace A162562

/-- `Δ[A083337(n)+A028859(n)]` -/
def P13869123825502838031.Spec : Prop :=
  ∀ n, P13869123825502838031.a n = A162562 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13869123825502838031.correct : P13869123825502838031.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162562] [A162562.P13869123825502838031.f1, A162562.P13869123825502838031.a, A162562.P16966530252697892828.a] [A028859, A028859.P2844454633362135006.a, A083337, A083337.P3424264278947881640.a]

end A162562

/-! ## A162562.P9392268733015538300

`A162559(n)+Δ[A002605(n)]`
-/

namespace A162562.P9392268733015538300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002605 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162559 n + (f1 (n + 1) - f1 n)

end

end A162562.P9392268733015538300

namespace A162562

/-- `A162559(n)+Δ[A002605(n)]` -/
def P9392268733015538300.Spec : Prop :=
  ∀ n, P9392268733015538300.a n = A162562 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9392268733015538300.correct : P9392268733015538300.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162562] [A162562.P9392268733015538300.f1, A162562.P9392268733015538300.a, A162562.P16966530252697892828.a] [A002605, A002605.P4908228614026404610.a, A162559, A162559.P14391144251727932533.a]

end A162562

/-! ## A162562.P615307132520180646

`A083337(n+1)+A080040(n)`
-/

namespace A162562.P615307132520180646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083337 (n + 1) + A080040 n

end

end A162562.P615307132520180646

namespace A162562

/-- `A083337(n+1)+A080040(n)` -/
def P615307132520180646.Spec : Prop :=
  ∀ n, P615307132520180646.a n = A162562 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P615307132520180646.correct : P615307132520180646.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162562] [A162562.P615307132520180646.a, A162562.P16966530252697892828.a] [A080040, A080040.P13554563392356567984.a, A083337, A083337.P3424264278947881640.a]

end A162562

/-! ## A162562.P191298698527430850

`A162559(n)+A080040(n)/2`
-/

namespace A162562.P191298698527430850
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162559 n : ℚ) + (A080040 n : ℚ) / 2

end

end A162562.P191298698527430850

namespace A162562

/-- `A162559(n)+A080040(n)/2` -/
def P191298698527430850.Spec : Prop :=
  ∀ n, P191298698527430850.a n = (A162562 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P191298698527430850.correct : P191298698527430850.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162562] [A162562.P191298698527430850.a, A162562.P16966530252697892828.a] [A080040, A080040.P13554563392356567984.a, A162559, A162559.P14391144251727932533.a]

end A162562

/-! ## A162562.P14327091086882262226

`A083337(n)+5*A026150(n)`
-/

namespace A162562.P14327091086882262226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083337 n + 5 * A026150 n

end

end A162562.P14327091086882262226

namespace A162562

/-- `A083337(n)+5*A026150(n)` -/
def P14327091086882262226.Spec : Prop :=
  ∀ n, P14327091086882262226.a n = A162562 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14327091086882262226.correct : P14327091086882262226.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162562] [A162562.P14327091086882262226.a, A162562.P16966530252697892828.a] [A026150, A026150.P9924932656140297593.a, A083337, A083337.P3424264278947881640.a]

end A162562

/-! ## A162562.P8082310350251372499

`A080040(n)+Δ[A026150(n+1)]`
-/

namespace A162562.P8082310350251372499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026150 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080040 n + (f1 (n + 1) - f1 n)

end

end A162562.P8082310350251372499

namespace A162562

/-- `A080040(n)+Δ[A026150(n+1)]` -/
def P8082310350251372499.Spec : Prop :=
  ∀ n, P8082310350251372499.a n = A162562 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8082310350251372499.correct : P8082310350251372499.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162562] [A162562.P8082310350251372499.f1, A162562.P8082310350251372499.a, A162562.P16966530252697892828.a] [A026150, A026150.P9924932656140297593.a, A080040, A080040.P13554563392356567984.a]

end A162562

/-! ## A162562.P15499690183691734111

`Δ[A028859(n+1)-A080040(n)]`
-/

namespace A162562.P15499690183691734111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028859 (n + 1) - A080040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A162562.P15499690183691734111

namespace A162562

/-- `Δ[A028859(n+1)-A080040(n)]` -/
def P15499690183691734111.Spec : Prop :=
  ∀ n, P15499690183691734111.a n = A162562 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15499690183691734111.correct : P15499690183691734111.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162562] [A162562.P15499690183691734111.f1, A162562.P15499690183691734111.a, A162562.P16966530252697892828.a] [A028859, A028859.P2844454633362135006.a, A080040, A080040.P13554563392356567984.a]

end A162562

/-! ## A162562.P18288484501885567339

`A116556(n+1)+A028860(n+1)`
-/

namespace A162562.P18288484501885567339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116556 (n + 1) + A028860 (n + 1)

end

end A162562.P18288484501885567339

namespace A162562

/-- `A116556(n+1)+A028860(n+1)` -/
def P18288484501885567339.Spec : Prop :=
  ∀ n, P18288484501885567339.a n = A162562 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18288484501885567339.correct : P18288484501885567339.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162562] [A162562.P18288484501885567339.a, A162562.P16966530252697892828.a] [A028860, A028860.P5485938680263245250.a, A116556, A116556.P7066645122254844129.a]

end A162562

/-! ## A162562.P18030307996933999932

`Δ[A026150(n+1)]+2*A026150(n)`
-/

namespace A162562.P18030307996933999932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026150 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 2 * A026150 n

end

end A162562.P18030307996933999932

namespace A162562

/-- `Δ[A026150(n+1)]+2*A026150(n)` -/
def P18030307996933999932.Spec : Prop :=
  ∀ n, P18030307996933999932.a n = A162562 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18030307996933999932.correct : P18030307996933999932.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162562] [A162562.P18030307996933999932.f1, A162562.P18030307996933999932.a, A162562.P16966530252697892828.a] [A026150, A026150.P9924932656140297593.a]

end A162562

/-! ## A162562.P6220235217973295044

`A028859(n+1)+2*A028860(n+1)`
-/

namespace A162562.P6220235217973295044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028859 (n + 1) + 2 * A028860 (n + 1)

end

end A162562.P6220235217973295044

namespace A162562

/-- `A028859(n+1)+2*A028860(n+1)` -/
def P6220235217973295044.Spec : Prop :=
  ∀ n, P6220235217973295044.a n = A162562 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6220235217973295044.correct : P6220235217973295044.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162562] [A162562.P6220235217973295044.a, A162562.P16966530252697892828.a] [A028859, A028859.P2844454633362135006.a, A028860, A028860.P5485938680263245250.a]

end A162562

/-! ## A162562.P7982472967718854036

`A028860(n+1)+2*A152035(n+1)`
-/

namespace A162562.P7982472967718854036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028860 (n + 1) + 2 * A152035 (n + 1)

end

end A162562.P7982472967718854036

namespace A162562

/-- `A028860(n+1)+2*A152035(n+1)` -/
def P7982472967718854036.Spec : Prop :=
  ∀ n, P7982472967718854036.a n = A162562 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7982472967718854036.correct : P7982472967718854036.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162562] [A162562.P7982472967718854036.a, A162562.P16966530252697892828.a] [A028860, A028860.P5485938680263245250.a, A152035, A152035.P4361442551587740597.a]

end A162562

/-!
# A162563: a(n) = ((5+sqrt(3))*(2+sqrt(3))^n + (5-sqrt(3))*(2-sqrt(3))^n)/2.

The programs for A162563, the canonical program `A162563.P7324718677832304946` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162563 has offset 0).

The definition of A162563 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A162563.P3665607867925811452

`ogf((5-7x)/(1-4x+x^2))`
-/

namespace A162563.P3665607867925811452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -7] [1, -4, 1] n

end

end A162563.P3665607867925811452

namespace A162563

/-- `ogf((5-7x)/(1-4x+x^2))` -/
def P3665607867925811452.Spec : Prop :=
  ∀ n, P3665607867925811452.a n = A162563 n

/-- Found by the tactic `generating_function`. -/
theorem P3665607867925811452.correct : P3665607867925811452.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A162563, Nat.add_sub_cancel, A162563.P3665607867925811452.a, A162563.P7324718677832304946.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A162563

/-! ## A162563.P7324718677832304946

`4*a(n-1)-a(n-2)` with `a(0)=5, a(1)=13`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A162563

/-- `4*a(n-1)-a(n-2)` -/
def P7324718677832304946.Spec : Prop :=
  ∀ n, P7324718677832304946.a n = A162563 n

theorem P7324718677832304946.correct : P7324718677832304946.Spec := by
  intro n
  simp only [A162563]

end A162563

/-! ## A162563.P6651366962791456614

`lcm(4, a(n-1))-a(n-2)` with `a(0)=5, a(1)=13`
-/

namespace A162563.P6651366962791456614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 13] fun n a =>
  (Int.lcm 4 (a (n - 1)) : ℤ) - a (n - 2)

end

end A162563.P6651366962791456614

namespace A162563

/-- `lcm(4, a(n-1))-a(n-2)` -/
def P6651366962791456614.Spec : Prop :=
  ∀ n, P6651366962791456614.a n = A162563 n

end A162563

/-! ## A162563.P17289386077947625371

`a(n-1)/(1/2)²-a(n-2)` with `a(0)=5, a(1)=13`
-/

namespace A162563.P17289386077947625371
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [5, 13] fun n a =>
  a (n - 1) / ((1 : ℚ) / 2) ^ 2 - a (n - 2)

end

end A162563.P17289386077947625371

namespace A162563

/-- `a(n-1)/(1/2)²-a(n-2)` -/
def P17289386077947625371.Spec : Prop :=
  ∀ n, P17289386077947625371.a n = (A162563 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P17289386077947625371.correct : P17289386077947625371.Spec := by
  sequence_tactic Tactics.offset_window_closers [A162563] [A162563.P17289386077947625371.a, A162563.P7324718677832304946.a] []

end A162563

/-! ## A162563.P3502301054516100197

`((5+sqrt(3))*(2+sqrt(3))^n+(5-sqrt(3))*(2-sqrt(3))^n)/2`
-/

namespace A162563.P3502301054516100197
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((5 + Real.sqrt (3 : ℝ)) * (2 + Real.sqrt (3 : ℝ)) ^ n + (5 - Real.sqrt (3 : ℝ)) * (2 - Real.sqrt (3 : ℝ)) ^ n) / 2

end

end A162563.P3502301054516100197

namespace A162563

/-- `((5+sqrt(3))*(2+sqrt(3))^n+(5-sqrt(3))*(2-sqrt(3))^n)/2` -/
def P3502301054516100197.Spec : Prop :=
  ∀ n, P3502301054516100197.a n = (A162563 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P3502301054516100197.correct : P3502301054516100197.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A162563, Nat.add_sub_cancel, A162563.P3502301054516100197.a, A162563.P7324718677832304946.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A162563, Nat.add_sub_cancel, A162563.P3502301054516100197.a, A162563.P7324718677832304946.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A162563

/-! ## A162563.P12215416101979565674

`∑{#}[n, C(n, #)*A162562(#)]`
-/

namespace A162563.P12215416101979565674
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A162562 k

end

end A162563.P12215416101979565674

namespace A162563

/-- `∑{#}[n, C(n, #)*A162562(#)]` -/
def P12215416101979565674.Spec : Prop :=
  ∀ n, P12215416101979565674.a n = A162563 n

end A162563

/-! ## A162563.P17906408687602223120

`A077236(n)+A001075(n)`
-/

namespace A162563.P17906408687602223120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077236 n + A001075 n

end

end A162563.P17906408687602223120

namespace A162563

/-- `A077236(n)+A001075(n)` -/
def P17906408687602223120.Spec : Prop :=
  ∀ n, P17906408687602223120.a n = A162563 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17906408687602223120.correct : P17906408687602223120.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162563] [A162563.P17906408687602223120.a, A162563.P7324718677832304946.a] [A001075, A001075.P11337327749206570882.a, A077236, A077236.P12637168139624556619.a]

end A162563

/-! ## A162563.P4057516886769529532

`A082841(n)+A003500(n)`
-/

namespace A162563.P4057516886769529532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082841 n + A003500 n

end

end A162563.P4057516886769529532

namespace A162563

/-- `A082841(n)+A003500(n)` -/
def P4057516886769529532.Spec : Prop :=
  ∀ n, P4057516886769529532.a n = A162563 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4057516886769529532.correct : P4057516886769529532.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162563] [A162563.P4057516886769529532.a, A162563.P7324718677832304946.a] [A003500, A003500.P8204487719202750174.a, A082841, A082841.P4312559891400620708.a]

end A162563

/-! ## A162563.P9856325874180344097

`A077235(n)-A005320(n)`
-/

namespace A162563.P9856325874180344097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077235 n - A005320 n

end

end A162563.P9856325874180344097

namespace A162563

/-- `A077235(n)-A005320(n)` -/
def P9856325874180344097.Spec : Prop :=
  ∀ n, P9856325874180344097.a n = A162563 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9856325874180344097.correct : P9856325874180344097.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162563] [A162563.P9856325874180344097.a, A162563.P7324718677832304946.a] [A005320, A005320.P13982231631067851633.a, A077235, A077235.P6251290856030080088.a]

end A162563

/-! ## A162563.P7983710737740090937

`A003500(n)+Δ[A005320(n)]`
-/

namespace A162563.P7983710737740090937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005320 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003500 n + (f1 (n + 1) - f1 n)

end

end A162563.P7983710737740090937

namespace A162563

/-- `A003500(n)+Δ[A005320(n)]` -/
def P7983710737740090937.Spec : Prop :=
  ∀ n, P7983710737740090937.a n = A162563 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7983710737740090937.correct : P7983710737740090937.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162563] [A162563.P7983710737740090937.f1, A162563.P7983710737740090937.a, A162563.P7324718677832304946.a] [A003500, A003500.P8204487719202750174.a, A005320, A005320.P13982231631067851633.a]

end A162563

/-! ## A162563.P5194211825387374841

`Δ[A054485(n)]-A054485(n)`
-/

namespace A162563.P5194211825387374841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054485 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A054485 n

end

end A162563.P5194211825387374841

namespace A162563

/-- `Δ[A054485(n)]-A054485(n)` -/
def P5194211825387374841.Spec : Prop :=
  ∀ n, P5194211825387374841.a n = A162563 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5194211825387374841.correct : P5194211825387374841.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162563] [A162563.P5194211825387374841.f1, A162563.P5194211825387374841.a, A162563.P7324718677832304946.a] [A054485, A054485.P7681277805820408975.a]

end A162563

/-! ## A162563.P13581373057350985350

`A144720(n+1)+A144720(n)`
-/

namespace A162563.P13581373057350985350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144720 (n + 1) + A144720 n

end

end A162563.P13581373057350985350

namespace A162563

/-- `A144720(n+1)+A144720(n)` -/
def P13581373057350985350.Spec : Prop :=
  ∀ n, P13581373057350985350.a n = A162563 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13581373057350985350.correct : P13581373057350985350.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162563] [A162563.P13581373057350985350.a, A162563.P7324718677832304946.a] [A144720, A144720.P16312110491340689107.a]

end A162563

/-! ## A162563.P2327194803446161072

`A257487(n)+A082840(n+1)`
-/

namespace A162563.P2327194803446161072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257487 n + A082840 (n + 1)

end

end A162563.P2327194803446161072

namespace A162563

/-- `A257487(n)+A082840(n+1)` -/
def P2327194803446161072.Spec : Prop :=
  ∀ n, P2327194803446161072.a n = A162563 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2327194803446161072.correct : P2327194803446161072.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162563] [A162563.P2327194803446161072.a, A162563.P7324718677832304946.a] [A082840, A082840.P18327822922524373484.a, A257487, A257487.P7311523091005935837.a]

end A162563

/-! ## A162563.P16791893464337362986

`A077236(n)+A121401(n)-1`
-/

namespace A162563.P16791893464337362986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077236 n + (A121401 n - 1)

end

end A162563.P16791893464337362986

namespace A162563

/-- `A077236(n)+A121401(n)-1` -/
def P16791893464337362986.Spec : Prop :=
  ∀ n, P16791893464337362986.a n = A162563 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16791893464337362986.correct : P16791893464337362986.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162563] [A162563.P16791893464337362986.a, A162563.P7324718677832304946.a] [A077236, A077236.P12637168139624556619.a, A121401, A121401.P16705120384378547019.a]

end A162563

/-! ## A162563.P12300680895754239701

`A001834(n)+2*A003500(n)`
-/

namespace A162563.P12300680895754239701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001834 n + 2 * A003500 n

end

end A162563.P12300680895754239701

namespace A162563

/-- `A001834(n)+2*A003500(n)` -/
def P12300680895754239701.Spec : Prop :=
  ∀ n, P12300680895754239701.a n = A162563 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12300680895754239701.correct : P12300680895754239701.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162563] [A162563.P12300680895754239701.a, A162563.P7324718677832304946.a] [A001834, A001834.P9583742377851660408.a, A003500, A003500.P8204487719202750174.a]

end A162563

/-! ## A162563.P3394989791893620110

`A077238(2*n)+A001075(n)`
-/

namespace A162563.P3394989791893620110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077238 (2 * n) + A001075 n

end

end A162563.P3394989791893620110

namespace A162563

/-- `A077238(2*n)+A001075(n)` -/
def P3394989791893620110.Spec : Prop :=
  ∀ n, P3394989791893620110.a n = A162563 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3394989791893620110.correct : P3394989791893620110.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162563] [A162563.P3394989791893620110.a, A162563.P7324718677832304946.a] [A001075, A001075.P11337327749206570882.a, A077238, A077238.P5403254022117692508.a]

end A162563

/-! ## A162563.P10624860228167546981

`A077236(n)+A002531(2*n)`
-/

namespace A162563.P10624860228167546981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077236 n + A002531 (2 * n)

end

end A162563.P10624860228167546981

namespace A162563

/-- `A077236(n)+A002531(2*n)` -/
def P10624860228167546981.Spec : Prop :=
  ∀ n, P10624860228167546981.a n = A162563 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10624860228167546981.correct : P10624860228167546981.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162563] [A162563.P10624860228167546981.a, A162563.P7324718677832304946.a] [A002531, A002531.P4762918667796212619.a, A077236, A077236.P12637168139624556619.a]

end A162563

/-! ## A162563.P12552061598428856506

`A082841(n)+2*A001075(n)`
-/

namespace A162563.P12552061598428856506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082841 n + 2 * A001075 n

end

end A162563.P12552061598428856506

namespace A162563

/-- `A082841(n)+2*A001075(n)` -/
def P12552061598428856506.Spec : Prop :=
  ∀ n, P12552061598428856506.a n = A162563 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12552061598428856506.correct : P12552061598428856506.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162563] [A162563.P12552061598428856506.a, A162563.P7324718677832304946.a] [A001075, A001075.P11337327749206570882.a, A082841, A082841.P4312559891400620708.a]

end A162563

/-! ## A162563.P10349790976768314944

`A083336(2*n)+A003500(n)`
-/

namespace A162563.P10349790976768314944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083336 (2 * n) + A003500 n

end

end A162563.P10349790976768314944

namespace A162563

/-- `A083336(2*n)+A003500(n)` -/
def P10349790976768314944.Spec : Prop :=
  ∀ n, P10349790976768314944.a n = A162563 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10349790976768314944.correct : P10349790976768314944.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162563] [A162563.P10349790976768314944.a, A162563.P7324718677832304946.a] [A003500, A003500.P8204487719202750174.a, A083336, A083336.P17290330661510506022.a]

end A162563

/-! ## A162563.P18141511763855052179

`A321119(2*n)+A001834(n)`
-/

namespace A162563.P18141511763855052179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321119 (2 * n) + A001834 n

end

end A162563.P18141511763855052179

namespace A162563

/-- `A321119(2*n)+A001834(n)` -/
def P18141511763855052179.Spec : Prop :=
  ∀ n, P18141511763855052179.a n = A162563 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18141511763855052179.correct : P18141511763855052179.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162563] [A162563.P18141511763855052179.a, A162563.P7324718677832304946.a] [A001834, A001834.P9583742377851660408.a, A321119, A321119.P4966666294206585193.a]

end A162563

/-!
# A162565: Those primes p such that (p-q) divides (p-1), where q is the greatest prime < p.

The programs for A162565, the canonical program `A162565.P9584183037973617797` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162565 has offset 1).

The definition of A162565 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A162565.P2965965696267966241

`A151800(A275697(1+n))`
-/

namespace A162565.P2965965696267966241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A275697 (1 + n)).toNat

end

end A162565.P2965965696267966241

namespace A162565

/-- `A151800(A275697(1+n))` -/
def P2965965696267966241.Spec : Prop :=
  ∀ n, P2965965696267966241.a n = A162565 (n + 1)

end A162565

/-! ## A162565.P9584183037973617797

`p?[A006093(n+1)+A058263(n+1)+1]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A162565

/-- `p?[A006093(n+1)+A058263(n+1)+1]` -/
def P9584183037973617797.Spec : Prop :=
  ∀ n, P9584183037973617797.a n = A162565 (n + 1)

theorem P9584183037973617797.correct : P9584183037973617797.Spec := by
  intro n
  simp only [A162565, Nat.add_sub_cancel]

end A162565

/-! ## A162565.P10730782161904706048

`A000040(record[gcd(n+1, 1-A060234(n+1))]+1)`
-/

namespace A162565.P10730782161904706048
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (1 - A060234 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1)

end

end A162565.P10730782161904706048

namespace A162565

/-- `A000040(record[gcd(n+1, 1-A060234(n+1))]+1)` -/
def P10730782161904706048.Spec : Prop :=
  ∀ n, P10730782161904706048.a n = A162565 (n + 1)

end A162565

/-! ## A162565.P12717388432983612912

`p?[A058263(n+1)+p?[A069782(n+1)]]`
-/

namespace A162565.P12717388432983612912
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069782 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058263 (n + 1) + f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162565.P12717388432983612912

namespace A162565

/-- `p?[A058263(n+1)+p?[A069782(n+1)]]` -/
def P12717388432983612912.Spec : Prop :=
  ∀ n, P12717388432983612912.a n = A162565 (n + 1)

end A162565

/-! ## A162565.P15008499430531181403

`A003961(A275697(n+1))`
-/

namespace A162565.P15008499430531181403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A275697 (n + 1)).toNat

end

end A162565.P15008499430531181403

namespace A162565

/-- `A003961(A275697(n+1))` -/
def P15008499430531181403.Spec : Prop :=
  ∀ n, P15008499430531181403.a n = A162565 (n + 1)

end A162565

/-! ## A162565.P5227426397342410083

`A007918(A275697(n+1)+1)`
-/

namespace A162565.P5227426397342410083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007918 (A275697 (n + 1) + 1).toNat

end

end A162565.P5227426397342410083

namespace A162565

/-- `A007918(A275697(n+1)+1)` -/
def P5227426397342410083.Spec : Prop :=
  ∀ n, P5227426397342410083.a n = A162565 (n + 1)

end A162565

/-! ## A162565.P8205648275079309336

`p?[(n+1)*A165824(n%A166597(n)+1)]`
-/

namespace A162565.P8205648275079309336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A165824 (Int.tmod (n : ℤ) (A166597 n) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162565.P8205648275079309336

namespace A162565

/-- `p?[(n+1)*A165824(n%A166597(n)+1)]` -/
def P8205648275079309336.Spec : Prop :=
  ∀ n, P8205648275079309336.a n = A162565 (n + 1)

end A162565

/-!
# A162566: Those primes p where (q-p) divides (p+1), where q is the least prime > p.

The programs for A162566, the canonical program `A162566.P5236588116513518554` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162566 has offset 1).

The definition of A162566 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A162566.P5236588116513518554

`p?[A065091(n+1)-A063086(n+1)]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A162566

/-- `p?[A065091(n+1)-A063086(n+1)]` -/
def P5236588116513518554.Spec : Prop :=
  ∀ n, P5236588116513518554.a n = A162566 (n + 1)

theorem P5236588116513518554.correct : P5236588116513518554.Spec := by
  intro n
  simp only [A162566, Nat.add_sub_cancel]

end A162566

/-! ## A162566.P15913479565415681948

`record[A020639(A065091(n+1)-A063086(n+1))]`
-/

namespace A162566.P15913479565415681948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A065091 (n + 1) - A063086 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162566.P15913479565415681948

namespace A162566

/-- `record[A020639(A065091(n+1)-A063086(n+1))]` -/
def P15913479565415681948.Spec : Prop :=
  ∀ n, P15913479565415681948.a n = A162566 (n + 1)

end A162566

/-! ## A162566.P18268899708760583924

`p?[(n+1-A342670(n+1))*A001222(n+1)]`
-/

namespace A162566.P18268899708760583924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) - A342670 (n + 1)) * A001222 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162566.P18268899708760583924

namespace A162566

/-- `p?[(n+1-A342670(n+1))*A001222(n+1)]` -/
def P18268899708760583924.Spec : Prop :=
  ∀ n, P18268899708760583924.a n = A162566 (n + 1)

end A162566

/-! ## A162566.P16632978834152572611

`p?[A008578(n+1)-A342670(A008578(n+1))]`
-/

namespace A162566.P16632978834152572611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1) - A342670 (A008578 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162566.P16632978834152572611

namespace A162566

/-- `p?[A008578(n+1)-A342670(A008578(n+1))]` -/
def P16632978834152572611.Spec : Prop :=
  ∀ n, P16632978834152572611.a n = A162566 (n + 1)

end A162566

/-! ## A162566.P20497126554450021

`p?[(n+1)%(A007920(n+1)+1)+n]`
-/

namespace A162566.P20497126554450021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A007920 (n + 1) + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162566.P20497126554450021

namespace A162566

/-- `p?[(n+1)%(A007920(n+1)+1)+n]` -/
def P20497126554450021.Spec : Prop :=
  ∀ n, P20497126554450021.a n = A162566 (n + 1)

end A162566

/-! ## A162566.P8327490455279063418

`p?[A061397(n+1)-A342670(n+1)]`
-/

namespace A162566.P8327490455279063418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061397 (n + 1) - A342670 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162566.P8327490455279063418

namespace A162566

/-- `p?[A061397(n+1)-A342670(n+1)]` -/
def P8327490455279063418.Spec : Prop :=
  ∀ n, P8327490455279063418.a n = A162566 (n + 1)

end A162566

/-!
# A162567: Primes p such that pi(p) divides p-1 and/or p+1, where pi(p) is the number of primes <= p.

The programs for A162567, there is no canonical definition to state claims against.
-/

/-! ## A162567.P9096083735371492918

`A000040(A078931(n+1))`
-/

namespace A162567.P9096083735371492918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A078931 (n + 1)).toNat

end

end A162567.P9096083735371492918

/-! ## A162567.P14710469873162249521

`∪[A048891(n+1), A052013(n+1)]`
-/

namespace A162567.P14710469873162249521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048891 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052013 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A162567.P14710469873162249521

/-! ## A162567.P2132219729199905340

`A008578(A078931(n+1)+1)`
-/

namespace A162567.P2132219729199905340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A078931 (n + 1) + 1).toNat

end

end A162567.P2132219729199905340

/-! ## A162567.P13109971194164288132

`∪[A000040(A023143(n+1)), A052013(n+1)]`
-/

namespace A162567.P13109971194164288132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A023143 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052013 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A162567.P13109971194164288132

/-! ## A162567.P1995423715779705463

`A360924(A246349(n+1))`
-/

namespace A162567.P1995423715779705463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360924 (A246349 (n + 1)).toNat

end

end A162567.P1995423715779705463

/-!
# A162568: Primes of the form prime(k)+prime(k+1)+3.

The programs for A162568, the canonical program `A162568.P12841247606361069732` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162568 has offset 1).

The definition of A162568 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2340 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A162568.P12841247606361069732

`p?[A323139(n+1)+3]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A162568

/-- `p?[A323139(n+1)+3]` -/
def P12841247606361069732.Spec : Prop :=
  ∀ n, P12841247606361069732.a n = A162568 (n + 1)

theorem P12841247606361069732.correct : P12841247606361069732.Spec := by
  intro n
  simp only [A162568, Nat.add_sub_cancel]

end A162568

/-! ## A162568.P11053933510498354049

`p?[A092949(n+1)+2]`
-/

namespace A162568.P11053933510498354049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092949 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162568.P11053933510498354049

namespace A162568

/-- `p?[A092949(n+1)+2]` -/
def P11053933510498354049.Spec : Prop :=
  ∀ n, P11053933510498354049.a n = A162568 (n + 1)

end A162568

/-! ## A162568.P13851479210951655750

`p?[A001043(n+1)+3]`
-/

namespace A162568.P13851479210951655750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (n + 1) + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162568.P13851479210951655750

namespace A162568

/-- `p?[A001043(n+1)+3]` -/
def P13851479210951655750.Spec : Prop :=
  ∀ n, P13851479210951655750.a n = A162568 (n + 1)

end A162568

/-! ## A162568.P2483076387808073203

`p?[A000040(n+1)+A028815(n)+2]`
-/

namespace A162568.P2483076387808073203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + (A028815 n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162568.P2483076387808073203

namespace A162568

/-- `p?[A000040(n+1)+A028815(n)+2]` -/
def P2483076387808073203.Spec : Prop :=
  ∀ n, P2483076387808073203.a n = A162568 (n + 1)

end A162568

/-! ## A162568.P14573637951729474886

`p?[A158611(n+1)+A028815(n)+2]`
-/

namespace A162568.P14573637951729474886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (n + 1) + (A028815 n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162568.P14573637951729474886

namespace A162568

/-- `p?[A158611(n+1)+A028815(n)+2]` -/
def P14573637951729474886.Spec : Prop :=
  ∀ n, P14573637951729474886.a n = A162568 (n + 1)

end A162568

/-! ## A162568.P17195986934195416985

`p?[A008578(n+1)+A008864(n+1)+2]`
-/

namespace A162568.P17195986934195416985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1) + (A008864 (n + 1) + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162568.P17195986934195416985

namespace A162568

/-- `p?[A008578(n+1)+A008864(n+1)+2]` -/
def P17195986934195416985.Spec : Prop :=
  ∀ n, P17195986934195416985.a n = A162568 (n + 1)

end A162568

/-! ## A162568.P4396110259764816486

`p?[A008864(n+2)+A008864(n+1)+1]`
-/

namespace A162568.P4396110259764816486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 2) + (A008864 (n + 1) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162568.P4396110259764816486

namespace A162568

/-- `p?[A008864(n+2)+A008864(n+1)+1]` -/
def P4396110259764816486.Spec : Prop :=
  ∀ n, P4396110259764816486.a n = A162568 (n + 1)

end A162568

/-! ## A162568.P15443154598410968813

`p?[A175221(n+1)+A181428(n+1)-1]`
-/

namespace A162568.P15443154598410968813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175221 (n + 1) + (A181428 (n + 1) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162568.P15443154598410968813

namespace A162568

/-- `p?[A175221(n+1)+A181428(n+1)-1]` -/
def P15443154598410968813.Spec : Prop :=
  ∀ n, P15443154598410968813.a n = A162568 (n + 1)

end A162568

/-! ## A162568.P8921853940726928912

`p?[A024675(n+1)+A024675(n+1)+3]`
-/

namespace A162568.P8921853940726928912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024675 (n + 1) + (A024675 (n + 1) + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162568.P8921853940726928912

namespace A162568

/-- `p?[A024675(n+1)+A024675(n+1)+3]` -/
def P8921853940726928912.Spec : Prop :=
  ∀ n, P8921853940726928912.a n = A162568 (n + 1)

end A162568

/-! ## A162568.P3949214227705134891

`p?[A000040(n+1)+A000040(n+2)+3]`
-/

namespace A162568.P3949214227705134891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + A000040 (n + 2) + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162568.P3949214227705134891

namespace A162568

/-- `p?[A000040(n+1)+A000040(n+2)+3]` -/
def P3949214227705134891.Spec : Prop :=
  ∀ n, P3949214227705134891.a n = A162568 (n + 1)

end A162568

/-! ## A162568.P12527459021053551472

`p?[A008578(n+2)+A008578(n+1)+3]`
-/

namespace A162568.P12527459021053551472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 2) + (A008578 (n + 1) + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162568.P12527459021053551472

namespace A162568

/-- `p?[A008578(n+2)+A008578(n+1)+3]` -/
def P12527459021053551472.Spec : Prop :=
  ∀ n, P12527459021053551472.a n = A162568 (n + 1)

end A162568

/-! ## A162568.P5284927264817880153

`∩[A034849(n+1), A092949(n+1)+2]`
-/

namespace A162568.P5284927264817880153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034849 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092949 (n + 1) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162568.P5284927264817880153

namespace A162568

/-- `∩[A034849(n+1), A092949(n+1)+2]` -/
def P5284927264817880153.Spec : Prop :=
  ∀ n, (P5284927264817880153.a n : ℤ) = A162568 (n + 1)

end A162568

/-! ## A162568.P14056764728158933476

`∩[A092949(n+1)+2, A176897(n+1)]`
-/

namespace A162568.P14056764728158933476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092949 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176897 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162568.P14056764728158933476

namespace A162568

/-- `∩[A092949(n+1)+2, A176897(n+1)]` -/
def P14056764728158933476.Spec : Prop :=
  ∀ n, (P14056764728158933476.a n : ℤ) = A162568 (n + 1)

end A162568

/-! ## A162568.P1107945346776355800

`∩[A000040(n+1), A092949(n+1)+2]`
-/

namespace A162568.P1107945346776355800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092949 (n + 1) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162568.P1107945346776355800

namespace A162568

/-- `∩[A000040(n+1), A092949(n+1)+2]` -/
def P1107945346776355800.Spec : Prop :=
  ∀ n, (P1107945346776355800.a n : ℤ) = A162568 (n + 1)

end A162568

/-! ## A162568.P1371694670284672375

`∩[A004139(n+1), A092949(n+1)+2]`
-/

namespace A162568.P1371694670284672375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092949 (n + 1) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162568.P1371694670284672375

namespace A162568

/-- `∩[A004139(n+1), A092949(n+1)+2]` -/
def P1371694670284672375.Spec : Prop :=
  ∀ n, (P1371694670284672375.a n : ℤ) = A162568 (n + 1)

end A162568

/-! ## A162568.P15833959070999294279

`∩[A006005(n+1), A092949(n+1)+2]`
-/

namespace A162568.P15833959070999294279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092949 (n + 1) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162568.P15833959070999294279

namespace A162568

/-- `∩[A006005(n+1), A092949(n+1)+2]` -/
def P15833959070999294279.Spec : Prop :=
  ∀ n, (P15833959070999294279.a n : ℤ) = A162568 (n + 1)

end A162568

/-! ## A162568.P15355508105962491515

`∩[A008578(n+1), A092949(n+1)+2]`
-/

namespace A162568.P15355508105962491515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092949 (n + 1) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162568.P15355508105962491515

namespace A162568

/-- `∩[A008578(n+1), A092949(n+1)+2]` -/
def P15355508105962491515.Spec : Prop :=
  ∀ n, (P15355508105962491515.a n : ℤ) = A162568 (n + 1)

end A162568

/-! ## A162568.P8567614748272477028

`∩[A045319(n+1), A092949(n+1)+2]`
-/

namespace A162568.P8567614748272477028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092949 (n + 1) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162568.P8567614748272477028

namespace A162568

/-- `∩[A045319(n+1), A092949(n+1)+2]` -/
def P8567614748272477028.Spec : Prop :=
  ∀ n, (P8567614748272477028.a n : ℤ) = A162568 (n + 1)

end A162568

/-! ## A162568.P10696444282650555555

`∩[A045344(n+1), A092949(n+1)+2]`
-/

namespace A162568.P10696444282650555555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092949 (n + 1) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162568.P10696444282650555555

namespace A162568

/-- `∩[A045344(n+1), A092949(n+1)+2]` -/
def P10696444282650555555.Spec : Prop :=
  ∀ n, (P10696444282650555555.a n : ℤ) = A162568 (n + 1)

end A162568

/-! ## A162568.P9486279149025167469

`∩[A046022(n+1), A092949(n+1)+2]`
-/

namespace A162568.P9486279149025167469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092949 (n + 1) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162568.P9486279149025167469

namespace A162568

/-- `∩[A046022(n+1), A092949(n+1)+2]` -/
def P9486279149025167469.Spec : Prop :=
  ∀ n, (P9486279149025167469.a n : ℤ) = A162568 (n + 1)

end A162568

/-!
# A162569: Primes of the form A001043(j)-3.

The programs for A162569, the canonical program `A162569.P4146132423405660050` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162569 has offset 1).

The definition of A162569 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2370 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A162569.P4146132423405660050

`p?[A323139(n+1)-3]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A162569

/-- `p?[A323139(n+1)-3]` -/
def P4146132423405660050.Spec : Prop :=
  ∀ n, P4146132423405660050.a n = A162569 (n + 1)

theorem P4146132423405660050.correct : P4146132423405660050.Spec := by
  intro n
  simp only [A162569, Nat.add_sub_cancel]

end A162569

/-! ## A162569.P11141741825006577945

`p?[∑[A075527(n)]]`
-/

namespace A162569.P11141741825006577945
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075527 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162569.P11141741825006577945

namespace A162569

/-- `p?[∑[A075527(n)]]` -/
def P11141741825006577945.Spec : Prop :=
  ∀ n, P11141741825006577945.a n = A162569 (n + 1)

end A162569

/-! ## A162569.P18088183717136362775

`p?[A001043(n+1)-3]`
-/

namespace A162569.P18088183717136362775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (n + 1) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162569.P18088183717136362775

namespace A162569

/-- `p?[A001043(n+1)-3]` -/
def P18088183717136362775.Spec : Prop :=
  ∀ n, P18088183717136362775.a n = A162569 (n + 1)

end A162569

/-! ## A162569.P8959222334271822090

`p?[A011974(n+1)-3]`
-/

namespace A162569.P8959222334271822090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011974 (n + 1) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162569.P8959222334271822090

namespace A162569

/-- `p?[A011974(n+1)-3]` -/
def P8959222334271822090.Spec : Prop :=
  ∀ n, P8959222334271822090.a n = A162569 (n + 1)

end A162569

/-! ## A162569.P13376114552153799307

`p?[∑[A159461(n+1)+2]]`
-/

namespace A162569.P13376114552153799307
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159461 (n + 1) + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162569.P13376114552153799307

namespace A162569

/-- `p?[∑[A159461(n+1)+2]]` -/
def P13376114552153799307.Spec : Prop :=
  ∀ n, P13376114552153799307.a n = A162569 (n + 1)

end A162569

/-! ## A162569.P17907472493659580379

`p?[A086801(n+1)+A008578(n+1)]`
-/

namespace A162569.P17907472493659580379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086801 (n + 1) + A008578 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162569.P17907472493659580379

namespace A162569

/-- `p?[A086801(n+1)+A008578(n+1)]` -/
def P17907472493659580379.Spec : Prop :=
  ∀ n, P17907472493659580379.a n = A162569 (n + 1)

end A162569

/-! ## A162569.P2179593203009564776

`p?[A131426(n+1)+A001223(n+1)]`
-/

namespace A162569.P2179593203009564776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131426 (n + 1) + A001223 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162569.P2179593203009564776

namespace A162569

/-- `p?[A131426(n+1)+A001223(n+1)]` -/
def P2179593203009564776.Spec : Prop :=
  ∀ n, P2179593203009564776.a n = A162569 (n + 1)

end A162569

/-! ## A162569.P1113001203280882254

`p?[A040976(n+1)+A006093(n+2)]`
-/

namespace A162569.P1113001203280882254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 1) + A006093 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162569.P1113001203280882254

namespace A162569

/-- `p?[A040976(n+1)+A006093(n+2)]` -/
def P1113001203280882254.Spec : Prop :=
  ∀ n, P1113001203280882254.a n = A162569 (n + 1)

end A162569

/-! ## A162569.P12307247318333145711

`p?[A071148(n+1)-(A007504(n)+1)]`
-/

namespace A162569.P12307247318333145711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071148 (n + 1) - (A007504 n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162569.P12307247318333145711

namespace A162569

/-- `p?[A071148(n+1)-(A007504(n)+1)]` -/
def P12307247318333145711.Spec : Prop :=
  ∀ n, P12307247318333145711.a n = A162569 (n + 1)

end A162569

/-! ## A162569.P2315149638008332330

`p?[A040976(n+1)+A028815(n)-2]`
-/

namespace A162569.P2315149638008332330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 1) + (A028815 n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162569.P2315149638008332330

namespace A162569

/-- `p?[A040976(n+1)+A028815(n)-2]` -/
def P2315149638008332330.Spec : Prop :=
  ∀ n, P2315149638008332330.a n = A162569 (n + 1)

end A162569

/-! ## A162569.P14862896248750598709

`p?[A040976(n+2)+A040976(n+1)+1]`
-/

namespace A162569.P14862896248750598709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 2) + (A040976 (n + 1) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162569.P14862896248750598709

namespace A162569

/-- `p?[A040976(n+2)+A040976(n+1)+1]` -/
def P14862896248750598709.Spec : Prop :=
  ∀ n, P14862896248750598709.a n = A162569 (n + 1)

end A162569

/-! ## A162569.P4875023641298302262

`p?[A006093(n+2)+A006093(n+1)-1]`
-/

namespace A162569.P4875023641298302262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 2) + (A006093 (n + 1) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162569.P4875023641298302262

namespace A162569

/-- `p?[A006093(n+2)+A006093(n+1)-1]` -/
def P4875023641298302262.Spec : Prop :=
  ∀ n, P4875023641298302262.a n = A162569 (n + 1)

end A162569

/-! ## A162569.P16224767148957212759

`p?[A000040(n+1)+A000040(n+2)-3]`
-/

namespace A162569.P16224767148957212759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + A000040 (n + 2) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162569.P16224767148957212759

namespace A162569

/-- `p?[A000040(n+1)+A000040(n+2)-3]` -/
def P16224767148957212759.Spec : Prop :=
  ∀ n, P16224767148957212759.a n = A162569 (n + 1)

end A162569

/-! ## A162569.P572543071996784963

`p?[A076273(n)-2]`
-/

namespace A162569.P572543071996784963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076273 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162569.P572543071996784963

namespace A162569

/-- `p?[A076273(n)-2]` -/
def P572543071996784963.Spec : Prop :=
  ∀ n, P572543071996784963.a n = A162569 (n + 1)

end A162569

/-! ## A162569.P14790563981627554982

`p?[A347137(A000040(n+1))-2]`
-/

namespace A162569.P14790563981627554982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347137 (A000040 (n + 1)).toNat - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162569.P14790563981627554982

namespace A162569

/-- `p?[A347137(A000040(n+1))-2]` -/
def P14790563981627554982.Spec : Prop :=
  ∀ n, P14790563981627554982.a n = A162569 (n + 1)

end A162569

/-! ## A162569.P17306213205985210557

`p?[p?[A352844(n)]+A000040(n+2)-3]`
-/

namespace A162569.P17306213205985210557
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352844 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) + A000040 (n + 2) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162569.P17306213205985210557

namespace A162569

/-- `p?[p?[A352844(n)]+A000040(n+2)-3]` -/
def P17306213205985210557.Spec : Prop :=
  ∀ n, P17306213205985210557.a n = A162569 (n + 1)

end A162569

/-! ## A162569.P16360197918358632890

`p?[A246165(A000040(n+2))-2]`
-/

namespace A162569.P16360197918358632890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246165 (A000040 (n + 2)).toNat - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162569.P16360197918358632890

namespace A162569

/-- `p?[A246165(A000040(n+2))-2]` -/
def P16360197918358632890.Spec : Prop :=
  ∀ n, P16360197918358632890.a n = A162569 (n + 1)

end A162569

/-!
# A162571: Palindromes which are sums of two consecutive primes.

The programs for A162571, there is no canonical definition to state claims against.
-/

/-! ## A162571.P397241804917025494

`∩[A002113(n+1), A357117(n+1)]`
-/

namespace A162571.P397241804917025494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357117 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162571.P397241804917025494

/-! ## A162571.P14559054942318874938

`∩[A083158(n+1), A357117(n+1)]`
-/

namespace A162571.P14559054942318874938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083158 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357117 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162571.P14559054942318874938

/-! ## A162571.P7905318197714408674

`∩[A084991(n+1), A357117(n+1)]`
-/

namespace A162571.P7905318197714408674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084991 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357117 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162571.P7905318197714408674

/-! ## A162571.P16950749344977343372

`∩[A002113(n+1), A007504(n+2)-A007504(n)]`
-/

namespace A162571.P16950749344977343372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (n + 2) - A007504 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162571.P16950749344977343372

/-! ## A162571.P8867397045962264448

`∩[A131207(n+1), A357117(n+1)]`
-/

namespace A162571.P8867397045962264448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131207 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357117 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162571.P8867397045962264448

/-! ## A162571.P10783402449767673619

`∩[A001043(n+1), A002113(n+1)]`
-/

namespace A162571.P10783402449767673619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162571.P10783402449767673619

/-! ## A162571.P16065423296388605206

`∩[A001043(n+1), A083158(n+1)]`
-/

namespace A162571.P16065423296388605206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083158 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162571.P16065423296388605206

/-! ## A162571.P15127512607049571751

`∩[A001043(n+1), A084991(n+1)]`
-/

namespace A162571.P15127512607049571751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084991 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162571.P15127512607049571751

/-! ## A162571.P27392443410796022

`∩[A011974(n+1), A084991(n+1)]`
-/

namespace A162571.P27392443410796022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011974 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084991 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162571.P27392443410796022

/-! ## A162571.P13222590090911027389

`∩[A084991(n+1), A164653(n+1)]`
-/

namespace A162571.P13222590090911027389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084991 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164653 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162571.P13222590090911027389

/-!
# A162572: Decimal numbers n which, when converted to a lower number base, show the reversed digits of n.

The programs for A162572, there is no canonical definition to state claims against.
-/

/-! ## A162572.P2300675520002604857

`∩[A034294(n+1), A090144(n+1)]`
-/

namespace A162572.P2300675520002604857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034294 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090144 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162572.P2300675520002604857

/-! ## A162572.P3096606104034949832

`A090144(A061497(n+1)%A050587(n+1))`
-/

namespace A162572.P3096606104034949832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090144 (Int.tmod (A061497 (n + 1)) (A050587 (n + 1))).toNat

end

end A162572.P3096606104034949832

/-!
# A162573: Primes of the form 2^x+x*y+2^y, with x and y integers of any sign.

The programs for A162573, there is no canonical definition to state claims against.
-/

/-! ## A162573.P14558634256186645096

`p?[A030603(A000837(n))]`
-/

namespace A162573.P14558634256186645096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030603 (A000837 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162573.P14558634256186645096

/-! ## A162573.P14829937232709905103

`p?[∑[A134484(A029578(n))]]`
-/

namespace A162573.P14829937232709905103
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134484 (A029578 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162573.P14829937232709905103

/-! ## A162573.P4310651921498464661

`p?[∑[A332311(A054336(n))]]`
-/

namespace A162573.P4310651921498464661
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332311 (A054336 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162573.P4310651921498464661

/-!
# A162574: Primes of the form 2^x+x+y+2^y, with x and y integers of any sign.

The programs for A162574, there is no canonical definition to state claims against.
-/

/-! ## A162574.P14379510090854275577

`p?[A173786(n)+A051162(n)]`
-/

namespace A162574.P14379510090854275577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173786 n + A051162 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162574.P14379510090854275577

/-! ## A162574.P11031163880711537366

`p?[A051162(n)+A099627(n)+1]`
-/

namespace A162574.P11031163880711537366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051162 n + (A099627 n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162574.P11031163880711537366

/-! ## A162574.P11554868010079853633

`p?[A099627(n)+A094727(n+1)]`
-/

namespace A162574.P11554868010079853633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099627 n + A094727 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162574.P11554868010079853633

/-! ## A162574.P4671965601382306358

`p?[A051162(n)+A048645(n+2)]`
-/

namespace A162574.P4671965601382306358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051162 n + A048645 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162574.P4671965601382306358

/-! ## A162574.P14892980617654919319

`p?[A173786(n)+A053186(A061885(n))]`
-/

namespace A162574.P14892980617654919319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173786 n + A053186 (A061885 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162574.P14892980617654919319

/-!
# A162575: Primes of the form 2^x+2*x+y+2^y, with x and y integers of any sign.

The programs for A162575, there is no canonical definition to state claims against.
-/

/-! ## A162575.P15659148767119061240

`p?[A230631(n)*A340811(n)]`
-/

namespace A162575.P15659148767119061240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230631 n * A340811 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162575.P15659148767119061240

/-! ## A162575.P33426878085732619

`p?[A230631(n)*A340812(n)]`
-/

namespace A162575.P33426878085732619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230631 n * A340812 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162575.P33426878085732619

/-! ## A162575.P11225199145260123126

`p?[∑[A167413(4*(n+1)-n)]+1]`
-/

namespace A162575.P11225199145260123126
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167413 (4 * (n + 1) - n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162575.P11225199145260123126

/-! ## A162575.P16769451334993536395

`p?[∑[A325391(A120025(n))]]`
-/

namespace A162575.P16769451334993536395
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325391 (A120025 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162575.P16769451334993536395

/-! ## A162575.P10007938354054689921

`eq[A001285(A375403(n+1)), A003415(n)]`
-/

namespace A162575.P10007938354054689921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 (A375403 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A162575.P10007938354054689921

/-!
# A162576: Primes of the form x^2+2^x+y^2+2^y, with x and y nonnegative.

The programs for A162576, there is no canonical definition to state claims against.
-/

/-! ## A162576.P4381654602093808360

`A116641(A270339(2*n+3)+A099563(n))`
-/

namespace A162576.P4381654602093808360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116641 (A270339 (2 * n + 3) + A099563 n).toNat

end

end A162576.P4381654602093808360

/-!
# A162577: Primes of the form (x+y)^2+2^x+2^y, with x and y nonnegative.

The programs for A162577, there is no canonical definition to state claims against.
-/

/-! ## A162577.P5008372291610151641

`p?[A173786(n)+A051162(n)²]`
-/

namespace A162577.P5008372291610151641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173786 n + A051162 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162577.P5008372291610151641

/-! ## A162577.P5649122394142402402

`p?[A173786(n)+A053186(A061885(n))²]`
-/

namespace A162577.P5649122394142402402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173786 n + A053186 (A061885 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162577.P5649122394142402402

/-!
# A162578: Partial sums of A002322.

The programs for A162578, there is no canonical definition to state claims against.
-/

/-! ## A162578.P6362968817272490318

`∑[A002322(1+n)]`
-/

namespace A162578.P6362968817272490318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002322 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162578.P6362968817272490318

/-! ## A162578.P16404476071372325077

`∑[A263027(1+n)-1]`
-/

namespace A162578.P16404476071372325077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263027 (1 + n) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162578.P16404476071372325077

/-! ## A162578.P12415603044069586049

`∑[∑{d}[1+n, A369700(#)]]`
-/

namespace A162578.P12415603044069586049
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A369700 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162578.P12415603044069586049

/-! ## A162578.P7411793522501951859

`∑[1-A277127(1+n)+n]`
-/

namespace A162578.P7411793522501951859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A277127 (1 + n) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162578.P7411793522501951859

/-! ## A162578.P4725610936093735635

`A002322(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A162578.P4725610936093735635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002322 (n + 1) + a (n - 1)

end

end A162578.P4725610936093735635

/-! ## A162578.P3238330646061557264

`∑[(n+1)*∏{p}[n+1, #-1/#]*(n+1)/∏{p}[n+1, #]/A220345(n+1)]`
-/

namespace A162578.P3238330646061557264
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * (∏ p ∈ Nat.primeFactors (f2 n), ((p : ℚ) - 1 / (p : ℚ))) * ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f3 n), p : ℕ) : ℚ)) / (A220345 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162578.P3238330646061557264

/-! ## A162578.P779948508735617093

`∑[A023443(A263027(n+1))]`
-/

namespace A162578.P779948508735617093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A263027 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162578.P779948508735617093

/-! ## A162578.P4818985034876517369

`∑[A000010(n+1)-A104194(n+1)]`
-/

namespace A162578.P4818985034876517369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) - A104194 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162578.P4818985034876517369

/-! ## A162578.P11506942422991378156

`∑[A000040(n+1)-A104193(n+1)]`
-/

namespace A162578.P11506942422991378156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A104193 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162578.P11506942422991378156

/-! ## A162578.P11383675231638511279

`∑[A134198(n+1)-A051903(n+1)]`
-/

namespace A162578.P11383675231638511279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134198 (n + 1) - A051903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162578.P11383675231638511279

/-! ## A162578.P12136415469863788366

`∑[A104192(n+1)-A104195(n+1)]`
-/

namespace A162578.P12136415469863788366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104192 (n + 1) - A104195 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162578.P12136415469863788366

/-! ## A162578.P16377167650152472278

`∑[A000010(n+1)/A034380(n+1)]`
-/

namespace A162578.P16377167650152472278
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) : ℚ) / (A034380 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162578.P16377167650152472278

/-! ## A162578.P6836877713909747765

`∑[A007434(n+1)/A220345(n+1)]`
-/

namespace A162578.P6836877713909747765
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007434 (n + 1) : ℚ) / (A220345 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162578.P6836877713909747765

/-! ## A162578.P14494690108381416214

`∑[(A109606(n+1)+1)/A034380(n+1)]`
-/

namespace A162578.P14494690108381416214
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109606 (n + 1) + 1 : ℚ) / (A034380 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162578.P14494690108381416214

/-! ## A162578.P8643826233997834168

`∑[(A039649(n+1)-1)/A034380(n+1)]`
-/

namespace A162578.P8643826233997834168
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A039649 (n + 1) - 1 : ℚ) / (A034380 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162578.P8643826233997834168

/-! ## A162578.P17925861071061438557

`∑[(n-A219428(n+1))/A034380(n+1)]`
-/

namespace A162578.P17925861071061438557
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - A219428 (n + 1) : ℚ) / (A034380 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162578.P17925861071061438557

/-! ## A162578.P717824646719531799

`∑[(1-A051953(n+1)+n)/A034380(n+1)]`
-/

namespace A162578.P717824646719531799
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 - A051953 (n + 1) + (n : ℤ) : ℚ) / (A034380 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162578.P717824646719531799

/-! ## A162578.P8288221675713266678

`∑[(n+1)/∏{p}[n+1, #]*A173557(n+1)/A034380(n+1)]`
-/

namespace A162578.P8288221675713266678
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ) * (A173557 (n + 1) : ℚ) / (A034380 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162578.P8288221675713266678

/-! ## A162578.P11501564134900224391

`∑[(A048865(n+1)+A048864(n+1))/A034380(n+1)]`
-/

namespace A162578.P11501564134900224391
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048865 (n + 1) + A048864 (n + 1) : ℚ) / (A034380 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162578.P11501564134900224391

/-! ## A162578.P8090217650283202760

`eq[A019425(n), A252911(n+1)]`
-/

namespace A162578.P8090217650283202760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019425 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252911 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A162578.P8090217650283202760

/-!
# A162579: Primes of the form x^2 +y^2 +z^2 +x*y*z, with x, y, and z >0.

The programs for A162579, there is no canonical definition to state claims against.
-/

/-! ## A162579.P5490928722878845563

`p?[A010816(A039289(n+1))]`
-/

namespace A162579.P5490928722878845563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010816 (A039289 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162579.P5490928722878845563

/-! ## A162579.P6383806193110992066

`A055025(lt[A094503(2*n+5), A354010(2*n)])`
-/

namespace A162579.P6383806193110992066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094503 (2 * n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354010 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055025 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A162579.P6383806193110992066

/-! ## A162579.P14811271550559771276

`p?[A010816(A045252(n+1))]`
-/

namespace A162579.P14811271550559771276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010816 (A045252 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A162579.P14811271550559771276

/-! ## A162579.P7101270232468631954

`A191218(lt[A396998(3*n+4), A396999(2*(n+2))])`
-/

namespace A162579.P7101270232468631954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396998 (3 * n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396999 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191218 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A162579.P7101270232468631954

/-!
# A162580: G.f.: A(x) = exp( 2*Sum_{n>=1} 2^[A007814(n)^2] * x^n/n ), where A007814(n) = exponent of highest power of 2 dividing n.

The programs for A162580, there is no canonical definition to state claims against.
-/

/-! ## A162580.P4461818103292259648

`∑[A180591(floor(n/2))]`
-/

namespace A162580.P4461818103292259648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180591 ⌊(n : ℚ) / 2⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162580.P4461818103292259648

/-! ## A162580.P7229991395872547408

`∑[A180591(A123108(n))]-1`
-/

namespace A162580.P7229991395872547408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180591 (A123108 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A162580.P7229991395872547408

/-! ## A162580.P13945759909078683313

`A180591(floor(n/2))+a(A181440(n+2)-3)` with `a(0)=1`
-/

namespace A162580.P13945759909078683313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A180591 ⌊(n : ℚ) / 2⌋.toNat + a (A181440 (n + 2) - 3).toNat

end

end A162580.P13945759909078683313

/-! ## A162580.P1761980187678277876

`a(n-1)+A180591(A123108(n))^A014963(4*n+2)` with `a(0)=1`
-/

namespace A162580.P1761980187678277876
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A180591 (A123108 n).toNat : ℚ) ^ (A014963 (4 * n + 2) : ℤ)

end

end A162580.P1761980187678277876

/-!
# A162581: G.f.: A(x) = exp( 2*Sum_{n>=1} A006519(n)^2 * x^n/n ), where A006519(n) = highest power of 2 dividing n.

The programs for A162581, there is no canonical definition to state claims against.
-/

/-! ## A162581.P7733273647126249372

`∑[A217553(floor(n/2))]`
-/

namespace A162581.P7733273647126249372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217553 ⌊(n : ℚ) / 2⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162581.P7733273647126249372

/-! ## A162581.P9143177826031706838

`A217553(floor(A028310(n)/2))+a(n-1)` with `a(0)=1`
-/

namespace A162581.P9143177826031706838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A217553 ⌊(A028310 n : ℚ) / 2⌋.toNat + a (n - 1)

end

end A162581.P9143177826031706838

/-! ## A162581.P12412433436308093456

`∑[A158356(p?[floor(n/2)])]`
-/

namespace A162581.P12412433436308093456
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158356 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162581.P12412433436308093456

/-! ## A162581.P7721497261351760156

`∑[A319159(A008805(n))]`
-/

namespace A162581.P7721497261351760156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319159 (A008805 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162581.P7721497261351760156

/-!
# A162582: G.f.: A(x) = exp( 2*Sum_{n>=1} A006519(n)^n * x^n/n ), where A006519(n) = highest power of 2 dividing n.

The programs for A162582, there is no canonical definition to state claims against.
-/

/-! ## A162582.P11061751076799709087

`∑[A172004((2^floor(n/2))²)]`
-/

namespace A162582.P11061751076799709087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172004 (SequenceMachineLib.roundAway (((2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)) ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162582.P11061751076799709087

/-! ## A162582.P15477758860384590963

`∑[A347295((2^floor(n/2))²)]`
-/

namespace A162582.P15477758860384590963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347295 (SequenceMachineLib.roundAway (((2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)) ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162582.P15477758860384590963

/-!
# A162583: G.f.: A(x) = exp( 6*Sum_{n>=1} A006519(n)*A038500(n) * x^n/n ).

The programs for A162583, there is no canonical definition to state claims against.
-/

/-! ## A162583.P12592834064024060718

`A109497(∑[A213574(n+1)-1])`
-/

namespace A162583.P12592834064024060718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213574 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109497 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A162583.P12592834064024060718

/-! ## A162583.P7299960269050876720

`A259662(n)-A259846(A259839(n))`
-/

namespace A162583.P7299960269050876720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259662 n - A259846 (A259839 n).toNat

end

end A162583.P7299960269050876720

/-!
# A162584: G.f.: A(x) = exp( 2*Sum_{n>=1} sigma(n)*A006519(n) * x^n/n ), where A006519(n) = highest power of 2 dividing n.

The programs for A162584, there is no canonical definition to state claims against.
-/

/-! ## A162584.P10926028466958169481

`∪[A163229(n+1), A163228(n)]`
-/

namespace A162584.P10926028466958169481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163229 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163228 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A162584.P10926028466958169481

/-! ## A162584.P5305209120249368354

`∑[A325834(n)+A090935(n)]`
-/

namespace A162584.P5305209120249368354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325834 n + A090935 (n + 10)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162584.P5305209120249368354

/-!
# A162585: G.f.: A(x) = exp( Sum_{n>=1} C(2n,n)*A006519(n) * x^n/n ), where A006519(n) = highest power of 2 dividing n.

The programs for A162585, there is no canonical definition to state claims against.
-/

/-! ## A162585.P9672822849233808867

`A005250(A302545(n)+A007494(n))`
-/

namespace A162585.P9672822849233808867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005250 (A302545 n + A007494 n).toNat

end

end A162585.P9672822849233808867

/-! ## A162585.P540793490820771161

`A002131(n+1)*A361314(A000088(n))`
-/

namespace A162585.P540793490820771161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002131 (n + 1) * A361314 (A000088 n).toNat

end

end A162585.P540793490820771161

/-!
# A162586: Integers k for which (7 * (256^k - 16^k) + k^2) / (k * (8k + 7)) is an integer.

The programs for A162586, there is no canonical definition to state claims against.
-/

/-! ## A162586.P15649564323435644980

`floor(A162587(1+n)/8)`
-/

namespace A162586.P15649564323435644980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A162587 (1 + n) : ℚ) / 8⌋

end

end A162586.P15649564323435644980

/-! ## A162586.P9912499989791061373

`ceil(A162587(n+1)/8)-1`
-/

namespace A162586.P9912499989791061373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A162587 (n + 1) : ℚ) / 8⌉ - 1

end

end A162586.P9912499989791061373

/-! ## A162586.P8859314613711720254

`round(A162587(C(-xor(n, -1), n))/8)-1`
-/

namespace A162586.P8859314613711720254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A162587 (Nat.choose (-Int.xor (n : ℤ) (-1)).toNat n) : ℚ) / 8) - 1

end

end A162586.P8859314613711720254

/-! ## A162586.P7550339889748799275

`A110658(A162587(n+1))`
-/

namespace A162586.P7550339889748799275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110658 (A162587 (n + 1)).toNat

end

end A162586.P7550339889748799275

/-! ## A162586.P8680004470109326724

`A101279(A162587(n+1)-3)`
-/

namespace A162586.P8680004470109326724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101279 (A162587 (n + 1) - 3).toNat

end

end A162586.P8680004470109326724

/-!
# A162587: Prime numbers p = 8n + 7 for which k = (7 * (256^n - 16^n) + n^2) / (n * p) is an integer.

The programs for A162587, there is no canonical definition to state claims against.
-/

/-! ## A162587.P6082605604458719511

`8*A162586(n+1)+7`
-/

namespace A162587.P6082605604458719511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A162586 (n + 1) + 7

end

end A162587.P6082605604458719511

/-! ## A162587.P2845055251919238695

`A004771(A162586(1+n))`
-/

namespace A162587.P2845055251919238695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004771 (A162586 (1 + n)).toNat

end

end A162587.P2845055251919238695

/-! ## A162587.P15143087627533471405

`∑{p}[A125169(A162586(n+1))-1, A000010(#)]`
-/

namespace A162587.P15143087627533471405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125169 (A162586 (n + 1)).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A000010 p

end

end A162587.P15143087627533471405

/-! ## A162587.P16608773633583220443

`A006530(A125169(A162586(n+1))-1)`
-/

namespace A162587.P16608773633583220443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A125169 (A162586 (n + 1)).toNat - 1).toNat

end

end A162587.P16608773633583220443

/-! ## A162587.P4622177269628087857

`A020742(4*A162586(n+1))`
-/

namespace A162587.P4622177269628087857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020742 (4 * A162586 (n + 1)).toNat

end

end A162587.P4622177269628087857

/-! ## A162587.P9390880589938608999

`A020719(8*A162586(n+1))`
-/

namespace A162587.P9390880589938608999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020719 (8 * A162586 (n + 1)).toNat

end

end A162587.P9390880589938608999

/-! ## A162587.P1832305517235246620

`∑{p}[A125169(A162586(n+1))-1, A060681(#)]`
-/

namespace A162587.P1832305517235246620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125169 (A162586 (n + 1)).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A060681 p

end

end A162587.P1832305517235246620

/-!
# A162588: G.f.: A(x) = exp( 2*Sum_{n>=1} 2^n/A006519(n) * x^n/n ), where A006519(n) = highest power of 2 dividing n.

The programs for A162588, there is no canonical definition to state claims against.
-/

/-! ## A162588.P18372986565379240911

`A111297(n+1)-A349127(A038110(n+1))`
-/

namespace A162588.P18372986565379240911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111297 (n + 1) - A349127 (A038110 (n + 1)).toNat

end

end A162588.P18372986565379240911

/-! ## A162588.P13835364867994915572

`A111297(n+1)-A000035(A004523(n)!²)`
-/

namespace A162588.P13835364867994915572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111297 (n + 1) - A000035 (Nat.factorial (A004523 n).toNat ^ 2)

end

end A162588.P13835364867994915572

/-! ## A162588.P17527572026065066586

`A111297(n+1)-A010054(A053643(3*n+4))`
-/

namespace A162588.P17527572026065066586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111297 (n + 1) - A010054 (A053643 (3 * n + 4)).toNat

end

end A162588.P17527572026065066586

/-!
# A162589: G.f.: A(x) = exp( Sum_{n>=1} 2^n*A006519(n) * x^n/n ), where A006519(n) = highest power of 2 dividing n.

The programs for A162589, there is no canonical definition to state claims against.
-/

/-! ## A162589.P6625969372770065856

`A066345(n+1)+A004526(A018418(n+1))`
-/

namespace A162589.P6625969372770065856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066345 (n + 1) + A004526 (A018418 (n + 1)).toNat

end

end A162589.P6625969372770065856

/-! ## A162589.P9277525504043331922

`A053645(A018402(n+1))+A018418(n+1)`
-/

namespace A162589.P9277525504043331922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053645 (A018402 (n + 1)).toNat + A018418 (n + 1)

end

end A162589.P9277525504043331922

/-! ## A162589.P17347346192881459987

`A004526(A018418(n+1))+A166920(n+1)-A171647(n+1)`
-/

namespace A162589.P17347346192881459987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A018418 (n + 1)).toNat + (A166920 (n + 1) - A171647 (n + 1))

end

end A162589.P17347346192881459987

/-! ## A162589.P5445853255651919876

`A004526(A018418(n+1))+A016116(n)*A147678(n+1)-n%2`
-/

namespace A162589.P5445853255651919876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A018418 (n + 1)).toNat + (A016116 n * A147678 (n + 1) - ((n % 2 : ℕ) : ℤ))

end

end A162589.P5445853255651919876

/-!
# A162590: Polynomials with e.g.f. exp(x*t)/csch(t), triangle of coefficients read by rows.

The programs for A162590, there is no canonical definition to state claims against.
-/

/-! ## A162590.P8645764351431172928

`2*T(n-1,k-1)+C(row(n)-1, col(n))-(T(n-1,k)+T(n-1,k-1))` with `a(0)=0`
-/

namespace A162590.P8645764351431172928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 * SequenceMachineLib.triUpLeft a n + (Nat.choose ((SequenceMachineLib.triRow n : ℤ) - 1).toNat (SequenceMachineLib.triCol n) : ℤ) - (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A162590.P8645764351431172928

/-! ## A162590.P8445442237923123419

`C(row(n), col(n))*(1-(-1)^(row(n)-col(n)))/2`
-/

namespace A162590.P8445442237923123419
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℚ) * (1 - (-1 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ)) / 2

end

end A162590.P8445442237923123419

/-! ## A162590.P12353584844113083507

`C(row(n), row(n)+1-(-1)^(row(n)-(col(n)+1))*(col(n)+1))`
-/

namespace A162590.P12353584844113083507
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.roundAway ((SequenceMachineLib.triRow n + 1 : ℚ) - (-1 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n + 1 : ℤ) : ℤ) * (SequenceMachineLib.triCol n + 1 : ℚ))).toNat

end

end A162590.P12353584844113083507

/-! ## A162590.P12710756571936418159

`A071919(n)-(T(n-1,k)-T(n-1,k-1))` with `a(0)=0`
-/

namespace A162590.P12710756571936418159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A071919 n - (SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n)

end

end A162590.P12710756571936418159

/-! ## A162590.P17370450136029469871

`(row(n)-col(n))%2*A007318(n)`
-/

namespace A162590.P17370450136029469871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) 2 * A007318 n

end

end A162590.P17370450136029469871

/-! ## A162590.P15436775467392301282

`A025581(n)%2*C(row(n), col(n))`
-/

namespace A162590.P15436775467392301282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A025581 n) 2 * (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ)

end

end A162590.P15436775467392301282

/-! ## A162590.P772823200235632656

`and(-(-1)^comp[∑[4*n]], A028326(n))/2`
-/

namespace A162590.P772823200235632656
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (-((-1) ^ SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)) (A028326 n) : ℚ) / 2

end

end A162590.P772823200235632656

/-! ## A162590.P14281925061178656773

`(A131060(n)+2)/3*(C(comp[∑[n]]-n, 2)-n+1)%2`
-/

namespace A162590.P14281925061178656773
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131060 n + 2 : ℚ) / 3 * (Int.tmod ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ) + 1) 2 : ℚ)

end

end A162590.P14281925061178656773

/-! ## A162590.P10114179196608408785

`A142150(A131087(n))`
-/

namespace A162590.P10114179196608408785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 (A131087 n).toNat

end

end A162590.P10114179196608408785

/-! ## A162590.P4950380364822198742

`A007318(n)-A119467(n)`
-/

namespace A162590.P4950380364822198742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n - A119467 n

end

end A162590.P4950380364822198742

/-!
# A162591: Primes in A007781.

The programs for A162591, there is no canonical definition to state claims against.
-/

/-! ## A162591.P11245709950032297212

`record[A068954(n+2)]`
-/

namespace A162591.P11245709950032297212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068954 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A162591.P11245709950032297212

/-!
# A162592: Hypotenuse numbers A009003 which cannot be represented as sum of 2 distinct nonzero squares.

The programs for A162592, the canonical program `A162592.P15902241657585501438` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162592 has offset 1).

The definition of A162592 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5340 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A162592.P5196112472021365109

`A267967(1+n)/2`
-/

namespace A162592.P5196112472021365109
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A267967 (1 + n) : ℚ) / 2

end

end A162592.P5196112472021365109

namespace A162592

/-- `A267967(1+n)/2` -/
def P5196112472021365109.Spec : Prop :=
  ∀ n, P5196112472021365109.a n = (A162592 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5196112472021365109.correct : P5196112472021365109.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A162592] [A162592.P5196112472021365109.a, A162592.P15902241657585501438.f1, A162592.P15902241657585501438.f2, A162592.P15902241657585501438.a] [A009003, A009003.P4153996351455582682.f1, A009003.P4153996351455582682.a, A022544, A022544.P10438858882280228119.f1, A022544.P10438858882280228119.f2, A022544.P10438858882280228119.a, A267967, A267967.P2800686296504970354.a, A004144, A004144.P913922460274700359.a, A229062, A229062.P3765704353507649483.f1, A229062.P3765704353507649483.a, A050804, A050804.P602634809057237247.a, A069011, A069011.P12730965949212328677.a, A081324, A081324.P12063373289040437378.f1, A081324.P12063373289040437378.f2, A081324.P12063373289040437378.a]

end A162592

/-! ## A162592.P15902241657585501438

`∩[A009003(n+1), A022544(n+1)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A162592

/-- `∩[A009003(n+1), A022544(n+1)]` -/
def P15902241657585501438.Spec : Prop :=
  ∀ n, (P15902241657585501438.a n : ℤ) = A162592 (n + 1)

theorem P15902241657585501438.correct : P15902241657585501438.Spec := by
  intro n
  simp only [A162592, Nat.add_sub_cancel]

end A162592

/-! ## A162592.P2388474576809000285

`∩[A022544(n+1), A341329(n+1)]`
-/

namespace A162592.P2388474576809000285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022544 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341329 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162592.P2388474576809000285

namespace A162592

/-- `∩[A022544(n+1), A341329(n+1)]` -/
def P2388474576809000285.Spec : Prop :=
  ∀ n, (P2388474576809000285.a n : ℤ) = A162592 (n + 1)

end A162592

/-! ## A162592.P6451255831303689031

`∩[A004435(n+1), A009003(n+1)]`
-/

namespace A162592.P6451255831303689031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004435 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009003 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162592.P6451255831303689031

namespace A162592

/-- `∩[A004435(n+1), A009003(n+1)]` -/
def P6451255831303689031.Spec : Prop :=
  ∀ n, (P6451255831303689031.a n : ℤ) = A162592 (n + 1)

end A162592

/-! ## A162592.P4053585084930758213

`∩[A004435(n+1), A341329(n+1)]`
-/

namespace A162592.P4053585084930758213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004435 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341329 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162592.P4053585084930758213

namespace A162592

/-- `∩[A004435(n+1), A341329(n+1)]` -/
def P4053585084930758213.Spec : Prop :=
  ∀ n, (P4053585084930758213.a n : ℤ) = A162592 (n + 1)

end A162592

/-! ## A162592.P1051140502564471775

`∩[A009003(n+1), A018825(n+1)]`
-/

namespace A162592.P1051140502564471775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009003 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018825 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162592.P1051140502564471775

namespace A162592

/-- `∩[A009003(n+1), A018825(n+1)]` -/
def P1051140502564471775.Spec : Prop :=
  ∀ n, (P1051140502564471775.a n : ℤ) = A162592 (n + 1)

end A162592

/-! ## A162592.P8524327561535206981

`∩[A018825(n+1), A341329(n+1)]`
-/

namespace A162592.P8524327561535206981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018825 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341329 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162592.P8524327561535206981

namespace A162592

/-- `∩[A018825(n+1), A341329(n+1)]` -/
def P8524327561535206981.Spec : Prop :=
  ∀ n, (P8524327561535206981.a n : ℤ) = A162592 (n + 1)

end A162592

/-! ## A162592.P1089701376617883019

`∩[A004439(n+1), A009003(n+1)]`
-/

namespace A162592.P1089701376617883019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004439 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009003 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162592.P1089701376617883019

namespace A162592

/-- `∩[A004439(n+1), A009003(n+1)]` -/
def P1089701376617883019.Spec : Prop :=
  ∀ n, (P1089701376617883019.a n : ℤ) = A162592 (n + 1)

end A162592

/-! ## A162592.P17667360955990433215

`∩[A004439(n+1), A341329(n+1)]`
-/

namespace A162592.P17667360955990433215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004439 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341329 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162592.P17667360955990433215

namespace A162592

/-- `∩[A004439(n+1), A341329(n+1)]` -/
def P17667360955990433215.Spec : Prop :=
  ∀ n, (P17667360955990433215.a n : ℤ) = A162592 (n + 1)

end A162592

/-! ## A162592.P1474219371385697964

`∩[A072592(n+1), A103826(n+1)]/2`
-/

namespace A162592.P1474219371385697964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072592 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103826 (n + 1)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A162592.P1474219371385697964

namespace A162592

/-- `∩[A072592(n+1), A103826(n+1)]/2` -/
def P1474219371385697964.Spec : Prop :=
  ∀ n, P1474219371385697964.a n = (A162592 (n + 1) : ℚ)

end A162592

/-! ## A162592.P449722818935495091

`A001281(A267967(n+1))`
-/

namespace A162592.P449722818935495091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A267967 (n + 1)).toNat

end

end A162592.P449722818935495091

namespace A162592

/-- `A001281(A267967(n+1))` -/
def P449722818935495091.Spec : Prop :=
  ∀ n, P449722818935495091.a n = A162592 (n + 1)

end A162592

/-! ## A162592.P631010591388522880

`A004524(A267967(n+1)+1)`
-/

namespace A162592.P631010591388522880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A267967 (n + 1) + 1).toNat

end

end A162592.P631010591388522880

namespace A162592

/-- `A004524(A267967(n+1)+1)` -/
def P631010591388522880.Spec : Prop :=
  ∀ n, P631010591388522880.a n = A162592 (n + 1)

end A162592

/-! ## A162592.P15160914241843122361

`A004526(A267967(n+1)+1)`
-/

namespace A162592.P15160914241843122361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A267967 (n + 1) + 1).toNat

end

end A162592.P15160914241843122361

namespace A162592

/-- `A004526(A267967(n+1)+1)` -/
def P15160914241843122361.Spec : Prop :=
  ∀ n, P15160914241843122361.a n = A162592 (n + 1)

end A162592

/-! ## A162592.P6223006040422533597

`A028242(A267967(n+1)+1)`
-/

namespace A162592.P6223006040422533597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (A267967 (n + 1) + 1).toNat

end

end A162592.P6223006040422533597

namespace A162592

/-- `A028242(A267967(n+1)+1)` -/
def P6223006040422533597.Spec : Prop :=
  ∀ n, P6223006040422533597.a n = A162592 (n + 1)

end A162592

/-! ## A162592.P11186779596621978203

`A057979(A267967(n+1)+1)`
-/

namespace A162592.P11186779596621978203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 (A267967 (n + 1) + 1).toNat

end

end A162592.P11186779596621978203

namespace A162592

/-- `A057979(A267967(n+1)+1)` -/
def P11186779596621978203.Spec : Prop :=
  ∀ n, P11186779596621978203.a n = A162592 (n + 1)

end A162592

/-!
# A162593: Differences of squares: T(n,n) = n^2, T(n,k) = T(n,k+1) - T(n-1,k), 0 <= k < n, triangle read by rows.

The programs for A162593, the canonical program `A162593.P6514331018183371477` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A162593 has offset 0).

The definition of A162593 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5050 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A162593.P6514331018183371477

`T(n,k-1)+T(n-1,k-1)` with `a(0)=0, a(1)=1, a(2)=1, a(3)=2`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A162593

/-- `T(n,k-1)+T(n-1,k-1)` -/
def P6514331018183371477.Spec : Prop :=
  ∀ n, (P6514331018183371477.a n : ℤ) = A162593 n

theorem P6514331018183371477.correct : P6514331018183371477.Spec := by
  intro n
  simp only [A162593]

end A162593

/-!
# A162595: G.f. is the polynomial (1-x^3) * (1-x^6) * (1-x^9) * (1-x^12) * (1-x^15) * (1-x^18) * (1-x^21) / (1-x)^7.

The programs for A162595, there is no canonical definition to state claims against.
-/

/-! ## A162595.P3782762505107839963

`∑[A328371(2*∑[∑[n]]+1)]`
-/

namespace A162595.P3782762505107839963
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328371 (2 * (∑ j ∈ Finset.range (n + 1), f2 j) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162595.P3782762505107839963

/-!
# A162596: G.f. is the polynomial (1-x^3) * (1-x^6) * (1-x^9) * (1-x^12) * (1-x^15) * (1-x^18) * (1-x^21) * (1-x^24) / (1-x)^8.

The programs for A162596, there is no canonical definition to state claims against.
-/

/-! ## A162596.P3373092854654473264

`∑[∑[A296339(A064322(n+1))]]`
-/

namespace A162596.P3373092854654473264
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296339 (A064322 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A162596.P3373092854654473264

/-!
# A162597: Ordered hypotenuses of primitive Pythagorean triangles, A008846, which are not hypotenuses of non-primitive Pythagorean triangles with any shorter legs.

The programs for A162597, there is no canonical definition to state claims against.
-/

/-! ## A162597.P8039767934630559822

`A008846(lt[A331509(2*(n+1)), A301917(n+1)])`
-/

namespace A162597.P8039767934630559822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331509 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301917 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008846 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A162597.P8039767934630559822

/-! ## A162597.P7698534759310093258

`A008846(lt[A048994(n), A267699(n)])`
-/

namespace A162597.P7698534759310093258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048994 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267699 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008846 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A162597.P7698534759310093258

/-! ## A162597.P15533668261314106818

`∩[A008846(n+1), A359544(n+1)]`
-/

namespace A162597.P15533668261314106818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008846 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359544 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162597.P15533668261314106818

/-! ## A162597.P10673445432345398123

`∩[A097268(n+1), A359544(n+1)]`
-/

namespace A162597.P10673445432345398123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097268 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359544 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162597.P10673445432345398123

/-! ## A162597.P15114332613489563331

`∩[A309812(n+1), A359544(n+1)]`
-/

namespace A162597.P15114332613489563331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309812 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359544 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A162597.P15114332613489563331

/-!
# A162598: Ordinal transform of A265332.

The programs for A162598, there is no canonical definition to state claims against.
-/

/-! ## A162598.P5403249773045415846

`col(A267102(n+1)-1)+1`
-/

namespace A162598.P5403249773045415846
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (A267102 (n + 1) - 1).toNat + 1

end

end A162598.P5403249773045415846

/-! ## A162598.P45714059221005627

`A265332(n+1)+A267102(n+1)-A267104(n+1)`
-/

namespace A162598.P45714059221005627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265332 (n + 1) + (A267102 (n + 1) - A267104 (n + 1))

end

end A162598.P45714059221005627

/-! ## A162598.P5687677703398291550

`A002260(A267102(1+n))`
-/

namespace A162598.P5687677703398291550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A267102 (1 + n)).toNat

end

end A162598.P5687677703398291550

/-! ## A162598.P10792349755831028205

`A004736(A267104(1+n))`
-/

namespace A162598.P10792349755831028205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (A267104 (1 + n)).toNat

end

end A162598.P10792349755831028205

/-! ## A162598.P1295652540005909376

`A002262(A267102(n+1)-1)+1`
-/

namespace A162598.P1295652540005909376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (A267102 (n + 1) - 1).toNat + 1

end

end A162598.P1295652540005909376

/-! ## A162598.P10974872715515052114

`A057555(2*A267104(n+1))`
-/

namespace A162598.P10974872715515052114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057555 (2 * A267104 (n + 1)).toNat

end

end A162598.P10974872715515052114

/-!
# A162599: Sum of digits (bits) in base two representation of 3^(2^n).

The programs for A162599, there is no canonical definition to state claims against.
-/

/-! ## A162599.P7050907339396832239

`A011754(2^n)`
-/

namespace A162599.P7050907339396832239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011754 (2 ^ n)

end

end A162599.P7050907339396832239

