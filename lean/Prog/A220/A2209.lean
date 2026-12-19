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
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C015
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C042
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
import Seq.B001.C009
import Seq.B001.C010
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C001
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
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A220900: A restricted class of multiple edge-free maps on n edges.

The programs for A220900, there is no canonical definition to state claims against.
-/

/-! ## A220900.P15743587969823083322

`A008616(lcm(A149262(n), A352194(n+1)))`
-/

namespace A220900.P15743587969823083322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008616 (Int.lcm (A149262 n) (A352194 (n + 1)))

end

end A220900.P15743587969823083322

/-!
# A220902: a(n) = Catalan(n) - A000245(n-2).

The programs for A220902, the canonical program `A220902.P12084001508437350051` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220902 has offset 2).

The definition of A220902 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A220902.P12084001508437350051

`A000108(n+2)-A000245(n)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A220902

/-- `A000108(n+2)-A000245(n)` -/
def P12084001508437350051.Spec : Prop :=
  ∀ n, P12084001508437350051.a n = A220902 (n + 2)

theorem P12084001508437350051.correct : P12084001508437350051.Spec := by
  intro n
  simp only [A220902, Nat.add_sub_cancel]

end A220902

/-! ## A220902.P17679342657461546619

`A000108(n+2)-A000108(n+1)+A000108(n)`
-/

namespace A220902.P17679342657461546619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (n + 2) - A000108 (n + 1) + A000108 n

end

end A220902.P17679342657461546619

namespace A220902

/-- `A000108(n+2)-A000108(n+1)+A000108(n)` -/
def P17679342657461546619.Spec : Prop :=
  ∀ n, P17679342657461546619.a n = A220902 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P17679342657461546619.correct : P17679342657461546619.Spec := by
  intro n
  simp only [A220902, Nat.add_sub_cancel, A220902.P17679342657461546619.a, A220902.P12084001508437350051.a, A000108, A000108.P17551949696095299361.a, A000245, A000245.P15461013057778681831.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A220902

/-! ## A220902.P12112382929117047222

`A208355(2*n+3)-Δ[(4-6/(n+1))*a(n-1)]` with `a(0)=1`
-/

namespace A220902.P12112382929117047222
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (4 - 6 / (n + 1 : ℚ)) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208355 (2 * n + 3) : ℚ) - (f1 (n + 1) - f1 n)

end

end A220902.P12112382929117047222

namespace A220902

/-- `A208355(2*n+3)-Δ[(4-6/(n+1))*a(n-1)]` -/
def P12112382929117047222.Spec : Prop :=
  ∀ n, P12112382929117047222.a n = (A220902 (n + 2) : ℚ)

end A220902

/-! ## A220902.P9397525949046414963

`A099376(n)+A005807(n)`
-/

namespace A220902.P9397525949046414963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099376 n + A005807 n

end

end A220902.P9397525949046414963

namespace A220902

/-- `A099376(n)+A005807(n)` -/
def P9397525949046414963.Spec : Prop :=
  ∀ n, P9397525949046414963.a n = A220902 (n + 2)

end A220902

/-! ## A220902.P9253909913504959991

`A071739(n)+A071721(n)`
-/

namespace A220902.P9253909913504959991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071739 n + A071721 n

end

end A220902.P9253909913504959991

namespace A220902

/-- `A071739(n)+A071721(n)` -/
def P9253909913504959991.Spec : Prop :=
  ∀ n, P9253909913504959991.a n = A220902 (n + 2)

end A220902

/-! ## A220902.P3944862129018652945

`A228343(n)+A134635(n)`
-/

namespace A220902.P3944862129018652945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228343 n + A134635 n

end

end A220902.P3944862129018652945

namespace A220902

/-- `A228343(n)+A134635(n)` -/
def P3944862129018652945.Spec : Prop :=
  ∀ n, P3944862129018652945.a n = A220902 (n + 2)

end A220902

/-! ## A220902.P18092812813089241644

`A000108(n)+∑[A026012(n)]`
-/

namespace A220902.P18092812813089241644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026012 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220902.P18092812813089241644

namespace A220902

/-- `A000108(n)+∑[A026012(n)]` -/
def P18092812813089241644.Spec : Prop :=
  ∀ n, P18092812813089241644.a n = A220902 (n + 2)

end A220902

/-! ## A220902.P15802440516611899855

`A026012(n)+∑[A071724(n)]`
-/

namespace A220902.P15802440516611899855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071724 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026012 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220902.P15802440516611899855

namespace A220902

/-- `A026012(n)+∑[A071724(n)]` -/
def P15802440516611899855.Spec : Prop :=
  ∀ n, P15802440516611899855.a n = A220902 (n + 2)

end A220902

/-! ## A220902.P11487514886637379744

`Δ[A014137(n)+A000245(n)]`
-/

namespace A220902.P11487514886637379744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014137 n + A000245 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220902.P11487514886637379744

namespace A220902

/-- `Δ[A014137(n)+A000245(n)]` -/
def P11487514886637379744.Spec : Prop :=
  ∀ n, P11487514886637379744.a n = A220902 (n + 2)

end A220902

/-! ## A220902.P2939522299117939929

`Δ[A014138(n)+A000245(n)]`
-/

namespace A220902.P2939522299117939929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014138 n + A000245 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220902.P2939522299117939929

namespace A220902

/-- `Δ[A014138(n)+A000245(n)]` -/
def P2939522299117939929.Spec : Prop :=
  ∀ n, P2939522299117939929.a n = A220902 (n + 2)

end A220902

/-! ## A220902.P13385290107506182963

`A026012(n)+Δ[A014137(n)]`
-/

namespace A220902.P13385290107506182963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014137 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026012 n + (f1 (n + 1) - f1 n)

end

end A220902.P13385290107506182963

namespace A220902

/-- `A026012(n)+Δ[A014137(n)]` -/
def P13385290107506182963.Spec : Prop :=
  ∀ n, P13385290107506182963.a n = A220902 (n + 2)

end A220902

/-! ## A220902.P17351489205510635108

`A026012(n)+Δ[A014138(n)]`
-/

namespace A220902.P17351489205510635108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014138 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026012 n + (f1 (n + 1) - f1 n)

end

end A220902.P17351489205510635108

namespace A220902

/-- `A026012(n)+Δ[A014138(n)]` -/
def P17351489205510635108.Spec : Prop :=
  ∀ n, P17351489205510635108.a n = A220902 (n + 2)

end A220902

/-! ## A220902.P16202449283994396935

`record[A115142(n)+A000108(n)]`
-/

namespace A220902.P16202449283994396935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115142 n + A000108 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220902.P16202449283994396935

namespace A220902

/-- `record[A115142(n)+A000108(n)]` -/
def P16202449283994396935.Spec : Prop :=
  ∀ n, P16202449283994396935.a n = A220902 (n + 2)

end A220902

/-! ## A220902.P13223230066828870046

`A026012(n)+record[A097331(n)]`
-/

namespace A220902.P13223230066828870046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097331 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026012 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220902.P13223230066828870046

namespace A220902

/-- `A026012(n)+record[A097331(n)]` -/
def P13223230066828870046.Spec : Prop :=
  ∀ n, P13223230066828870046.a n = A220902 (n + 2)

end A220902

/-! ## A220902.P9212975889612223677

`A000245(n+1)+A000108(n)`
-/

namespace A220902.P9212975889612223677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000245 (n + 1) + A000108 n

end

end A220902.P9212975889612223677

namespace A220902

/-- `A000245(n+1)+A000108(n)` -/
def P9212975889612223677.Spec : Prop :=
  ∀ n, P9212975889612223677.a n = A220902 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P9212975889612223677.correct : P9212975889612223677.Spec := by
  intro n
  simp only [A220902, Nat.add_sub_cancel, A220902.P9212975889612223677.a, A220902.P12084001508437350051.a, A000108, A000108.P17551949696095299361.a, A000245, A000245.P15461013057778681831.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A220902

/-! ## A220902.P9631998987111275033

`A026012(n)+A000108(n+1)`
-/

namespace A220902.P9631998987111275033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026012 n + A000108 (n + 1)

end

end A220902.P9631998987111275033

namespace A220902

/-- `A026012(n)+A000108(n+1)` -/
def P9631998987111275033.Spec : Prop :=
  ∀ n, P9631998987111275033.a n = A220902 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P9631998987111275033.correct : P9631998987111275033.Spec := by
  intro n
  simp only [A220902, Nat.add_sub_cancel, A220902.P9631998987111275033.a, A220902.P12084001508437350051.a, A000108, A000108.P17551949696095299361.a, A000245, A000245.P15461013057778681831.a, A026012, A026012.P8146518293460492297.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A220902

/-! ## A220902.P15106659191512546148

`A071724(n+1)+A000108(n)`
-/

namespace A220902.P15106659191512546148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071724 (n + 1) + A000108 n

end

end A220902.P15106659191512546148

namespace A220902

/-- `A071724(n+1)+A000108(n)` -/
def P15106659191512546148.Spec : Prop :=
  ∀ n, P15106659191512546148.a n = A220902 (n + 2)

end A220902

/-! ## A220902.P15946978438086563569

`A071725(n)+A000782(n+1)`
-/

namespace A220902.P15946978438086563569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071725 n + A000782 (n + 1)

end

end A220902.P15946978438086563569

namespace A220902

/-- `A071725(n)+A000782(n+1)` -/
def P15946978438086563569.Spec : Prop :=
  ∀ n, P15946978438086563569.a n = A220902 (n + 2)

end A220902

/-! ## A220902.P13943646095277069009

`A120009(n+1)+A071722(n)`
-/

namespace A220902.P13943646095277069009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120009 (n + 1) + A071722 n

end

end A220902.P13943646095277069009

namespace A220902

/-- `A120009(n+1)+A071722(n)` -/
def P13943646095277069009.Spec : Prop :=
  ∀ n, P13943646095277069009.a n = A220902 (n + 2)

end A220902

/-! ## A220902.P1154849270066914572

`A230585(n+1)-A071724(n)`
-/

namespace A220902.P1154849270066914572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230585 (n + 1) - A071724 n

end

end A220902.P1154849270066914572

namespace A220902

/-- `A230585(n+1)-A071724(n)` -/
def P1154849270066914572.Spec : Prop :=
  ∀ n, P1154849270066914572.a n = A220902 (n + 2)

end A220902

/-! ## A220902.P3752629081943776837

`2*C(2*n, n)-C(2*n+1, n+3)`
-/

namespace A220902.P3752629081943776837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * Nat.choose (2 * n) n : ℤ) - (Nat.choose (2 * n + 1) (n + 3) : ℤ)

end

end A220902.P3752629081943776837

namespace A220902

/-- `2*C(2*n, n)-C(2*n+1, n+3)` -/
def P3752629081943776837.Spec : Prop :=
  ∀ n, P3752629081943776837.a n = A220902 (n + 2)

end A220902

/-!
# A220904: Number of equivalence classes of perfect matchings in the n-cube.

The programs for A220904, there is no canonical definition to state claims against.
-/

/-! ## A220904.P8895993975363015166

`∏{p}[∏[∑[5*n-2]+3], #-1]`
-/

namespace A220904.P8895993975363015166
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * n : ℤ) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, ((p : ℤ) - 1)

end

end A220904.P8895993975363015166

/-!
# A220905: Triangle read by rows: rook numbers of certain "probleme des rencontres" boards of the second kind of size n X k (0 <= k <= n).

The programs for A220905, there is no canonical definition to state claims against.
-/

/-! ## A220905.P12175680388822625785

`lcm(A167040(n)!, A334014(n))`
-/

namespace A220905.P12175680388822625785
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (Nat.factorial (A167040 n).toNat : ℤ) (A334014 n)

end

end A220905.P12175680388822625785

/-! ## A220905.P17931466801934559534

`A209697(n+1)!%p?[A208922(n+1)]`
-/

namespace A220905.P17931466801934559534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208922 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Nat.factorial (A209697 (n + 1)).toNat : ℤ) (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A220905.P17931466801934559534

/-! ## A220905.P3031866270625328186

`A264954(lcm(A050205(n+2), A157243(n)))`
-/

namespace A220905.P3031866270625328186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264954 (Int.lcm (A050205 (n + 2)) (A157243 n))

end

end A220905.P3031866270625328186

/-! ## A220905.P6752924934132028805

`A335452(A049610(n)+A003146(2*n+5))`
-/

namespace A220905.P6752924934132028805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335452 (A049610 n + A003146 (2 * n + 5)).toNat

end

end A220905.P6752924934132028805

/-!
# A220906: Thue-Morse sequence (A010060) with 0 replaced by 2 and 1 replaced by 3,1.

The programs for A220906, the canonical program `A220906.P5907792260730034554` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220906 has offset 0).

The definition of A220906 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A220906.P13360038510377838997

`Δ[char[comp[xor(n, 2*n)]+1+n]]+2`
-/

namespace A220906.P13360038510377838997
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n + 1 + n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + 2

end

end A220906.P13360038510377838997

namespace A220906

/-- `Δ[char[comp[xor(n, 2*n)]+1+n]]+2` -/
def P13360038510377838997.Spec : Prop :=
  ∀ n, P13360038510377838997.a n = A220906 n

end A220906

/-! ## A220906.P9364282252426542888

`2-Δ[char[A026430(n)]]`
-/

namespace A220906.P9364282252426542888
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026430 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A220906.P9364282252426542888

namespace A220906

/-- `2-Δ[char[A026430(n)]]` -/
def P9364282252426542888.Spec : Prop :=
  ∀ n, P9364282252426542888.a n = A220906 n

end A220906

/-! ## A220906.P5839338476639474692

`2-Δ[A285952(n+1)]`
-/

namespace A220906.P5839338476639474692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285952 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (f1 (n + 1) - f1 n)

end

end A220906.P5839338476639474692

namespace A220906

/-- `2-Δ[A285952(n+1)]` -/
def P5839338476639474692.Spec : Prop :=
  ∀ n, P5839338476639474692.a n = A220906 n

end A220906

/-! ## A220906.P17595278752655018520

`Δ[char[A356133(n+1)]]+2`
-/

namespace A220906.P17595278752655018520
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356133 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + 2

end

end A220906.P17595278752655018520

namespace A220906

/-- `Δ[char[A356133(n+1)]]+2` -/
def P17595278752655018520.Spec : Prop :=
  ∀ n, P17595278752655018520.a n = A220906 n

end A220906

/-! ## A220906.P17650590036927597863

`Δ[A230709(n+1)%2]+2`
-/

namespace A220906.P17650590036927597863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A230709 (n + 1)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 2

end

end A220906.P17650590036927597863

namespace A220906

/-- `Δ[A230709(n+1)%2]+2` -/
def P17650590036927597863.Spec : Prop :=
  ∀ n, P17650590036927597863.a n = A220906 n

end A220906

/-! ## A220906.P5907792260730034554

`(A214210(n)+1+n)%3+1`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A220906

/-- `(A214210(n)+1+n)%3+1` -/
def P5907792260730034554.Spec : Prop :=
  ∀ n, P5907792260730034554.a n = A220906 n

theorem P5907792260730034554.correct : P5907792260730034554.Spec := by
  intro n
  simp only [A220906]

end A220906

/-! ## A220906.P542086999328699663

`A101673(record[A143579(n)])+1`
-/

namespace A220906.P542086999328699663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143579 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101673 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat + 1

end

end A220906.P542086999328699663

namespace A220906

/-- `A101673(record[A143579(n)])+1` -/
def P542086999328699663.Spec : Prop :=
  ∀ n, P542086999328699663.a n = A220906 n

end A220906

/-! ## A220906.P9151818840459898615

`A055881(record[A004488(or(1, n))])`
-/

namespace A220906.P9151818840459898615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004488 (Nat.lor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055881 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A220906.P9151818840459898615

namespace A220906

/-- `A055881(record[A004488(or(1, n))])` -/
def P9151818840459898615.Spec : Prop :=
  ∀ n, P9151818840459898615.a n = A220906 n

end A220906

/-! ## A220906.P14353876688592429958

`A277822(record[or(2, A143579(n))])`
-/

namespace A220906.P14353876688592429958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (A143579 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277822 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A220906.P14353876688592429958

namespace A220906

/-- `A277822(record[or(2, A143579(n))])` -/
def P14353876688592429958.Spec : Prop :=
  ∀ n, P14353876688592429958.a n = A220906 n

end A220906

/-! ## A220906.P8014850952937080073

`2-Δ[A254377(A047477(n+1))]`
-/

namespace A220906.P8014850952937080073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254377 (A047477 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (f1 (n + 1) - f1 n)

end

end A220906.P8014850952937080073

namespace A220906

/-- `2-Δ[A254377(A047477(n+1))]` -/
def P8014850952937080073.Spec : Prop :=
  ∀ n, P8014850952937080073.a n = A220906 n

end A220906

/-! ## A220906.P9707744203691612362

`A055874(record[A004488(2*n+1)])`
-/

namespace A220906.P9707744203691612362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004488 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055874 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A220906.P9707744203691612362

namespace A220906

/-- `A055874(record[A004488(2*n+1)])` -/
def P9707744203691612362.Spec : Prop :=
  ∀ n, P9707744203691612362.a n = A220906 n

end A220906

/-! ## A220906.P2630529462354911632

`2-Δ[A010060(A230709(n+2)-1)]`
-/

namespace A220906.P2630529462354911632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A230709 (n + 2) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (f1 (n + 1) - f1 n)

end

end A220906.P2630529462354911632

namespace A220906

/-- `2-Δ[A010060(A230709(n+2)-1)]` -/
def P2630529462354911632.Spec : Prop :=
  ∀ n, P2630529462354911632.a n = A220906 n

end A220906

/-! ## A220906.P12813164633932701393

`A006530(Δ[A014601(A230709(n+1))])`
-/

namespace A220906.P12813164633932701393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014601 (A230709 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (f1 (n + 1) - f1 n).toNat

end

end A220906.P12813164633932701393

namespace A220906

/-- `A006530(Δ[A014601(A230709(n+1))])` -/
def P12813164633932701393.Spec : Prop :=
  ∀ n, P12813164633932701393.a n = A220906 n

end A220906

/-! ## A220906.P9999900669479913423

`A014963(Δ[A014601(A230709(n+1))])`
-/

namespace A220906.P9999900669479913423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014601 (A230709 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (f1 (n + 1) - f1 n).toNat

end

end A220906.P9999900669479913423

namespace A220906

/-- `A014963(Δ[A014601(A230709(n+1))])` -/
def P9999900669479913423.Spec : Prop :=
  ∀ n, P9999900669479913423.a n = A220906 n

end A220906

/-! ## A220906.P17050605141851562825

`A020639(Δ[A014601(A230709(n+1))])`
-/

namespace A220906.P17050605141851562825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014601 (A230709 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (f1 (n + 1) - f1 n).toNat

end

end A220906.P17050605141851562825

namespace A220906

/-- `A020639(Δ[A014601(A230709(n+1))])` -/
def P17050605141851562825.Spec : Prop :=
  ∀ n, P17050605141851562825.a n = A220906 n

end A220906

/-!
# A220907: a(n) = n*p(n)-spt(n) (= n*A000041(n) - A092269(n)).

The programs for A220907, there is no canonical definition to state claims against.
-/

/-! ## A220907.P3231498292705383769

`A066186(n+1)-A092269(n+1)`
-/

namespace A220907.P3231498292705383769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066186 (n + 1) - A092269 (n + 1)

end

end A220907.P3231498292705383769

/-! ## A220907.P16029071693541366611

`(n+1)*A000041(n+1)-A092269(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A220907.P16029071693541366611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000041 (n + 1) - A092269 (n + 1)

end

end A220907.P16029071693541366611

/-! ## A220907.P13899658572884453128

`A220908(n+1)/2`
-/

namespace A220907.P13899658572884453128
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220908 (n + 1) : ℚ) / 2

end

end A220907.P13899658572884453128

/-! ## A220907.P15933599849914366844

`A182724(n+1)-A215513(n+1)`
-/

namespace A220907.P15933599849914366844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182724 (n + 1) - A215513 (n + 1)

end

end A220907.P15933599849914366844

/-! ## A220907.P17806157539194567575

`A162329(n+1)-A268191(n+1)`
-/

namespace A220907.P17806157539194567575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162329 (n + 1) - A268191 (n + 1)

end

end A220907.P17806157539194567575

/-! ## A220907.P12510629230123648082

`A194552(n+1)-A195820(n+1)`
-/

namespace A220907.P12510629230123648082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194552 (n + 1) - A195820 (n + 1)

end

end A220907.P12510629230123648082

/-! ## A220907.P1504462411077084141

`A066186(n+1)-(A195820(n+1)+A000070(n))`
-/

namespace A220907.P1504462411077084141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066186 (n + 1) - (A195820 (n + 1) + A000070 n)

end

end A220907.P1504462411077084141

/-! ## A220907.P11420727833468228835

`A092309(n+1)+A213359(n+1)-A092269(n+1)`
-/

namespace A220907.P11420727833468228835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092309 (n + 1) + (A213359 (n + 1) - A092269 (n + 1))

end

end A220907.P11420727833468228835

/-! ## A220907.P4991081218810044819

`A066186(n+1)+A182629(n+1)-A182978(n+1)`
-/

namespace A220907.P4991081218810044819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066186 (n + 1) + (A182629 (n + 1) - A182978 (n + 1))

end

end A220907.P4991081218810044819

/-! ## A220907.P6863441522826952075

`A194552(n+1)+A195821(n+1)-A138135(n+1)`
-/

namespace A220907.P6863441522826952075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194552 (n + 1) + (A195821 (n + 1) - A138135 (n + 1))

end

end A220907.P6863441522826952075

/-!
# A220908: The second rank moment function N_2(n).

The programs for A220908, there is no canonical definition to state claims against.
-/

/-! ## A220908.P12171794817427814047

`2*(A066186(n+1)-A092269(n+1))`
-/

namespace A220908.P12171794817427814047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A066186 (n + 1) - A092269 (n + 1))

end

end A220908.P12171794817427814047

/-! ## A220908.P3551127013027410049

`2*((n+1)*A000041(n+1)-A092269(n+1))`
-/

namespace A220908.P3551127013027410049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n + 1 : ℤ) * A000041 (n + 1) - A092269 (n + 1))

end

end A220908.P3551127013027410049

/-! ## A220908.P681113662745232282

`2*A220907(n+1)`
-/

namespace A220908.P681113662745232282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A220907 (n + 1)

end

end A220908.P681113662745232282

/-! ## A220908.P14117173146577527809

`A220909(n+1)-A211982(n+1)`
-/

namespace A220908.P14117173146577527809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220909 (n + 1) - A211982 (n + 1)

end

end A220908.P14117173146577527809

/-! ## A220908.P7689790837015732542

`A220909(n+1)-2*A092269(n+1)`
-/

namespace A220908.P7689790837015732542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220909 (n + 1) - 2 * A092269 (n + 1)

end

end A220908.P7689790837015732542

/-! ## A220908.P17320406001593003691

`2*(A182724(n+1)-A215513(n+1))`
-/

namespace A220908.P17320406001593003691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A182724 (n + 1) - A215513 (n + 1))

end

end A220908.P17320406001593003691

/-! ## A220908.P2252381448867316081

`A220907(n+1)+A220907(1+n)`
-/

namespace A220908.P2252381448867316081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220907 (n + 1) + A220907 (1 + n)

end

end A220908.P2252381448867316081

/-! ## A220908.P1842962676505174377

`A066186(n+1)+A066186(n+1)-A211982(n+1)`
-/

namespace A220908.P1842962676505174377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066186 (n + 1) + (A066186 (n + 1) - A211982 (n + 1))

end

end A220908.P1842962676505174377

/-! ## A220908.P6672084273328196749

`2*(A162329(n+1)-A268191(n+1))`
-/

namespace A220908.P6672084273328196749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A162329 (n + 1) - A268191 (n + 1))

end

end A220908.P6672084273328196749

/-! ## A220908.P12037506616452829196

`2*(A194552(n+1)-A195820(n+1))`
-/

namespace A220908.P12037506616452829196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A194552 (n + 1) - A195820 (n + 1))

end

end A220908.P12037506616452829196

/-!
# A220909: The second crank moment function M_2(n).

The programs for A220909, there is no canonical definition to state claims against.
-/

/-! ## A220909.P9076937269635605644

`2*A066186(n)`
-/

namespace A220909.P9076937269635605644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A066186 n

end

end A220909.P9076937269635605644

/-! ## A220909.P16977080046997918081

`n*A139582(n)`
-/

namespace A220909.P16977080046997918081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A139582 n

end

end A220909.P16977080046997918081

/-! ## A220909.P17000600276185842427

`2*n*A000041(n)`
-/

namespace A220909.P17000600276185842427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) * A000041 n

end

end A220909.P17000600276185842427

/-! ## A220909.P10743592348383913503

`2*n*A000041(n)`
-/

namespace A220909.P10743592348383913503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℤ) * A000041 n)

end

end A220909.P10743592348383913503

/-! ## A220909.P759172028308611405

`n/2*A299474(n)`
-/

namespace A220909.P759172028308611405
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A299474 n : ℚ)

end

end A220909.P759172028308611405

/-! ## A220909.P12872318732799314330

`2*n*∑[A002865(n)]`
-/

namespace A220909.P12872318732799314330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A220909.P12872318732799314330

/-! ## A220909.P5971348208792298971

`2*n*∑[A085811(n+3)]`
-/

namespace A220909.P5971348208792298971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085811 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A220909.P5971348208792298971

/-! ## A220909.P8352925960613296840

`A000041(n)*A005843(n)`
-/

namespace A220909.P8352925960613296840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n * A005843 n

end

end A220909.P8352925960613296840

/-! ## A220909.P306880272310721894

`∑[A002865(n)]*A005843(n)`
-/

namespace A220909.P306880272310721894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A005843 n

end

end A220909.P306880272310721894

/-! ## A220909.P5729680692073533118

`(A052810(n)-1)*A004277(n)`
-/

namespace A220909.P5729680692073533118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A052810 n - 1) * A004277 n

end

end A220909.P5729680692073533118

/-! ## A220909.P140555375360233725

`2*(A194544(n)+A103628(n))`
-/

namespace A220909.P140555375360233725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A194544 n + A103628 n)

end

end A220909.P140555375360233725

/-! ## A220909.P3149823336869193100

`2*(A163986(n)+A163985(n))`
-/

namespace A220909.P3149823336869193100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A163986 n + A163985 n)

end

end A220909.P3149823336869193100

/-! ## A220909.P10334677824106154444

`n*(A084376(n)+A002865(n))`
-/

namespace A220909.P10334677824106154444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A084376 n + A002865 n)

end

end A220909.P10334677824106154444

/-! ## A220909.P17243163138819102994

`n*(A000070(n)-A058884(n))`
-/

namespace A220909.P17243163138819102994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A000070 n - A058884 n)

end

end A220909.P17243163138819102994

/-! ## A220909.P5709443432343187313

`n*(A096967(n)-A282893(n))`
-/

namespace A220909.P5709443432343187313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A096967 n - A282893 n)

end

end A220909.P5709443432343187313

/-! ## A220909.P13270891333773499422

`(A000094(n+1)+n)*A004277(n)`
-/

namespace A220909.P13270891333773499422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000094 (n + 1) + (n : ℤ)) * A004277 n

end

end A220909.P13270891333773499422

/-! ## A220909.P2048319078378389174

`2*n*(A018783(n)+A000837(n))`
-/

namespace A220909.P2048319078378389174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℤ) * (A018783 n + A000837 n))

end

end A220909.P2048319078378389174

/-! ## A220909.P12596098421047699713

`2*n*(A039900(n)+A003106(n))`
-/

namespace A220909.P12596098421047699713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℤ) * (A039900 n + A003106 n))

end

end A220909.P12596098421047699713

/-! ## A220909.P15308677703526221987

`2*n*(A295341(n)+A000726(n))`
-/

namespace A220909.P15308677703526221987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℤ) * (A295341 n + A000726 n))

end

end A220909.P15308677703526221987

/-! ## A220909.P7661879243114774254

`2*(A182707(n+1)-A182709(n+1))`
-/

namespace A220909.P7661879243114774254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A182707 (n + 1) - A182709 (n + 1))

end

end A220909.P7661879243114774254

/-!
# A220910: Matchings avoiding the pattern 231.

The programs for A220910, there is no canonical definition to state claims against.
-/

/-! ## A220910.P8353066947028907294

`A246322(∑[n])`
-/

namespace A220910.P8353066947028907294
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246322 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A220910.P8353066947028907294

/-!
# A220911: Matchings avoiding the pattern 132.

The programs for A220911, there is no canonical definition to state claims against.
-/

/-! ## A220911.P16478274541703753990

`∑[∑[A120450(A065097(n))]]+1`
-/

namespace A220911.P16478274541703753990
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120450 (A065097 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A220911.P16478274541703753990

/-! ## A220911.P17705600605301616201

`or(A005700(n), A213719(floor(10^((n+1)/2)/3)))`
-/

namespace A220911.P17705600605301616201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A005700 n) (A213719 ⌊(10 : ℝ) ^ ((n + 1 : ℚ) / 2 : ℝ) / 3⌋.toNat)

end

end A220911.P17705600605301616201

/-!
# A220912: Number of partitions of [n] avoiding the pattern 231.

The programs for A220912, there is no canonical definition to state claims against.
-/

/-! ## A220912.P1907498789742554621

`A108304(n)-A028303(A309861(n))`
-/

namespace A220912.P1907498789742554621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108304 n - A028303 (A309861 n).toNat

end

end A220912.P1907498789742554621

/-! ## A220912.P6734753129970630017

`A220913(n)-A028303(A309861(n))`
-/

namespace A220912.P6734753129970630017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220913 n - A028303 (A309861 n).toNat

end

end A220912.P6734753129970630017

/-! ## A220912.P16903042064636169664

`A108304(n)-A120659(A120646(n+1))`
-/

namespace A220912.P16903042064636169664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108304 n - A120659 (A120646 (n + 1)).toNat

end

end A220912.P16903042064636169664

/-! ## A220912.P10901728548816350243

`A220913(n)-A120659(A120646(n+1))`
-/

namespace A220912.P10901728548816350243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220913 n - A120659 (A120646 (n + 1)).toNat

end

end A220912.P10901728548816350243

/-!
# A220913: Number of partitions of [n] avoiding the pattern 132.

The programs for A220913, there is no canonical definition to state claims against.
-/

/-! ## A220913.P12710217222898144508

`A210717(A091232(n))+A108304(n)`
-/

namespace A220913.P12710217222898144508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210717 (A091232 n).toNat + A108304 n

end

end A220913.P12710217222898144508

/-! ## A220913.P13235026409168861250

`A108304(A002998(n))+A035041(n)`
-/

namespace A220913.P13235026409168861250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108304 (A002998 n).toNat + A035041 n

end

end A220913.P13235026409168861250

/-! ## A220913.P16990827454111417561

`A108304(A002998(n))+A036640(n)`
-/

namespace A220913.P16990827454111417561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108304 (A002998 n).toNat + A036640 n

end

end A220913.P16990827454111417561

/-! ## A220913.P11599359287928951920

`A108304(A002998(n))+A102683(n)`
-/

namespace A220913.P11599359287928951920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108304 (A002998 n).toNat + A102683 n

end

end A220913.P11599359287928951920

/-! ## A220913.P7565795027227630237

`A108304(n)+A085974(A080938(n))`
-/

namespace A220913.P7565795027227630237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108304 n + A085974 (A080938 n).toNat

end

end A220913.P7565795027227630237

/-!
# A220914: Equals one maps: number of nX3 binary arrays indicating the locations of corresponding elements equal to exactly one of their horizontal, diagonal and antidiagonal neighbors in a random 0..2 nX3 array.

The programs for A220914, there is no canonical definition to state claims against.
-/

/-! ## A220914.P17394135912740328786

`A220916(∑[n+3]+1)`
-/

namespace A220914.P17394135912740328786
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220916 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A220914.P17394135912740328786

/-!
# A220915: Equals one maps: number of nX4 binary arrays indicating the locations of corresponding elements equal to exactly one of their horizontal, diagonal and antidiagonal neighbors in a random 0..2 nX4 array.

The programs for A220915, there is no canonical definition to state claims against.
-/

/-! ## A220915.P16233488764903553401

`A220916(∑[n+4]+3)`
-/

namespace A220915.P16233488764903553401
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220916 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A220915.P16233488764903553401

/-!
# A220916: T(n,k)=Equals one maps: number of nXk binary arrays indicating the locations of corresponding elements equal to exactly one of their horizontal, diagonal and antidiagonal neighbors in a random 0..2 nXk array.

The programs for A220916, there is no canonical definition to state claims against.
-/

/-! ## A220916.P7926384132622051957

`A221632(n+1)-A046665(A157221(n))`
-/

namespace A220916.P7926384132622051957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221632 (n + 1) - A046665 (A157221 n).toNat

end

end A220916.P7926384132622051957

/-! ## A220916.P10899815590448897206

`A221632(∏{p}[n+1, lcm(#, n+1)])`
-/

namespace A220916.P10899815590448897206
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221632 (∏ p ∈ Nat.primeFactors (f1 n), Nat.lcm p (n + 1))

end

end A220916.P10899815590448897206

/-!
# A220917: Equals one maps: number of 2Xn binary arrays indicating the locations of corresponding elements equal to exactly one of their horizontal, diagonal and antidiagonal neighbors in a random 0..2 2Xn array.

The programs for A220917, there is no canonical definition to state claims against.
-/

/-! ## A220917.P3268483318362745996

`A220916(∑[n+1]+2)`
-/

namespace A220917.P3268483318362745996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220916 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A220917.P3268483318362745996

/-! ## A220917.P5511104428868867271

`record[A220916(A133263(∑{e}[n, #]))]`
-/

namespace A220917.P5511104428868867271
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220916 (A133263 (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220917.P5511104428868867271

/-! ## A220917.P2712968480134835191

`record[A220916(A133263(∑{digits}[n, #]))]`
-/

namespace A220917.P2712968480134835191
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220916 (A133263 ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).sum).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220917.P2712968480134835191

/-! ## A220917.P10313960335498958595

`record[gcd(A097230(n), A220916(n+1))]`
-/

namespace A220917.P10313960335498958595
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A097230 n) (A220916 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220917.P10313960335498958595

/-! ## A220917.P1110935247812006601

`record[gcd(A061199(n), A220916(n+2))]`
-/

namespace A220917.P1110935247812006601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A061199 n) (A220916 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220917.P1110935247812006601

/-!
# A220918: Equals one maps: number of 3Xn binary arrays indicating the locations of corresponding elements equal to exactly one of their horizontal, diagonal and antidiagonal neighbors in a random 0..2 3Xn array.

The programs for A220918, there is no canonical definition to state claims against.
-/

/-! ## A220918.P6997346955414316759

`A220916(∑[n+2]+4)`
-/

namespace A220918.P6997346955414316759
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220916 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A220918.P6997346955414316759

/-! ## A220918.P15635369970298756136

`record[gcd(A220916(n+1), A303913(n))]`
-/

namespace A220918.P15635369970298756136
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A220916 (n + 1)) (A303913 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220918.P15635369970298756136

/-! ## A220918.P1012684053252962468

`record[gcd(A220916(n+2), A290317(n))]`
-/

namespace A220918.P1012684053252962468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A220916 (n + 2)) (A290317 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220918.P1012684053252962468

/-! ## A220918.P17490680203641428276

`record[gcd(A145878(n), A220916(n+5))]`
-/

namespace A220918.P17490680203641428276
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A145878 n) (A220916 (n + 5))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220918.P17490680203641428276

/-!
# A220919: Equals one maps: number of 4Xn binary arrays indicating the locations of corresponding elements equal to exactly one of their horizontal, diagonal and antidiagonal neighbors in a random 0..2 4Xn array.

The programs for A220919, there is no canonical definition to state claims against.
-/

/-! ## A220919.P15049203049491555300

`A220916(∑[n+3]+7)`
-/

namespace A220919.P15049203049491555300
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220916 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A220919.P15049203049491555300

/-!
# A220920: Majority value maps: number of nX3 binary arrays indicating the locations of corresponding elements equal to at least half of their horizontal, diagonal and antidiagonal neighbors in a random 0..2 nX3 array.

The programs for A220920, there is no canonical definition to state claims against.
-/

/-! ## A220920.P3235771936642531721

`A220922(∑[n+3]+1)`
-/

namespace A220920.P3235771936642531721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220922 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A220920.P3235771936642531721

/-! ## A220920.P3241603104002042855

`A220993(∑[n+3]+1)`
-/

namespace A220920.P3241603104002042855
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220993 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A220920.P3241603104002042855

/-! ## A220920.P385380456041737550

`record[A220922(A198464(n+1))]`
-/

namespace A220920.P385380456041737550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220922 (A198464 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220920.P385380456041737550

/-!
# A220921: Majority value maps: number of nX4 binary arrays indicating the locations of corresponding elements equal to at least half of their horizontal, diagonal and antidiagonal neighbors in a random 0..2 nX4 array.

The programs for A220921, there is no canonical definition to state claims against.
-/

/-! ## A220921.P15075387539434689824

`A220922(∑[n+4]+3)`
-/

namespace A220921.P15075387539434689824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220922 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A220921.P15075387539434689824

/-!
# A220922: T(n,k)=Majority value maps: number of nXk binary arrays indicating the locations of corresponding elements equal to at least half of their horizontal, diagonal and antidiagonal neighbors in a random 0..2 nXk array.

The programs for A220922, there is no canonical definition to state claims against.
-/

/-! ## A220922.P16837693038033970771

`A220993(n+1)-A080224(A316261(3*(n+1)))`
-/

namespace A220922.P16837693038033970771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220993 (n + 1) - A080224 (A316261 (3 * (n + 1))).toNat

end

end A220922.P16837693038033970771

/-! ## A220922.P18386733658580559297

`A220993(n+1)-A002262(A083961(n+1))`
-/

namespace A220922.P18386733658580559297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220993 (n + 1) - A002262 (A083961 (n + 1)).toNat

end

end A220922.P18386733658580559297

/-! ## A220922.P7278478231713017409

`A220993(n+1)-A347635(A001987(n+1))`
-/

namespace A220922.P7278478231713017409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220993 (n + 1) - A347635 (A001987 (n + 1)).toNat

end

end A220922.P7278478231713017409

/-! ## A220922.P4980459544039643777

`xor(A220993(n+1), A343380(A090452(n+1)))`
-/

namespace A220922.P4980459544039643777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A220993 (n + 1)) (A343380 (A090452 (n + 1)).toNat)

end

end A220922.P4980459544039643777

/-! ## A220922.P3832141890103899711

`xor(A055010(A185037(2*n+3)), A220993(n+1))`
-/

namespace A220922.P3832141890103899711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A055010 (A185037 (2 * n + 3)).toNat) (A220993 (n + 1))

end

end A220922.P3832141890103899711

/-!
# A220923: Majority value maps: number of 2Xn binary arrays indicating the locations of corresponding elements equal to at least half of their horizontal, diagonal and antidiagonal neighbors in a random 0..2 2Xn array.

The programs for A220923, there is no canonical definition to state claims against.
-/

/-! ## A220923.P11628182091252425466

`A220922(∑[n+1]+2)`
-/

namespace A220923.P11628182091252425466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220922 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A220923.P11628182091252425466

/-! ## A220923.P4394111580157881203

`record[ratio[A220922(A080036(n))]]`
-/

namespace A220923.P4394111580157881203
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220922 (A080036 n).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220923.P4394111580157881203

/-! ## A220923.P11921291485249321016

`record[A220922(gcd(n, A303913(n)))]`
-/

namespace A220923.P11921291485249321016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220922 (Int.gcd (n : ℤ) (A303913 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220923.P11921291485249321016

/-! ## A220923.P10450890861602695129

`record[A220922(n+1)/A036073(n)]`
-/

namespace A220923.P10450890861602695129
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220922 (n + 1) : ℚ) / (A036073 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220923.P10450890861602695129

/-! ## A220923.P3159967349013178943

`record[gcd(A078924(n), A220922(n+1))]`
-/

namespace A220923.P3159967349013178943
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A078924 n) (A220922 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220923.P3159967349013178943

/-!
# A220924: Majority value maps: number of 3 X n binary arrays indicating the locations of corresponding elements equal to at least half of their horizontal, diagonal and antidiagonal neighbors in a random 0..2 3 X n array.

The programs for A220924, there is no canonical definition to state claims against.
-/

/-! ## A220924.P2023190793353949039

`A220922(∑[n+2]+4)`
-/

namespace A220924.P2023190793353949039
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220922 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A220924.P2023190793353949039

/-! ## A220924.P18242917258115178651

`record[gcd(A220922(n+1), A303913(n))]`
-/

namespace A220924.P18242917258115178651
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A220922 (n + 1)) (A303913 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220924.P18242917258115178651

/-! ## A220924.P12449376585670105583

`record[gcd(A220922(n+4), A265609(n))]`
-/

namespace A220924.P12449376585670105583
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A220922 (n + 4)) (A265609 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220924.P12449376585670105583

/-!
# A220925: Majority value maps: number of 4Xn binary arrays indicating the locations of corresponding elements equal to at least half of their horizontal, diagonal and antidiagonal neighbors in a random 0..2 4Xn array.

The programs for A220925, there is no canonical definition to state claims against.
-/

/-! ## A220925.P10440384160572185043

`A220922(∑[n+3]+7)`
-/

namespace A220925.P10440384160572185043
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220922 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A220925.P10440384160572185043

/-!
# A220926: Number of n X 2 arrays of the minimum value of corresponding elements and their horizontal, vertical or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 n X 2 array.

The programs for A220926, the canonical program `A220926.P2175641901744482087` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220926 has offset 1).

The definition of A220926 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A220926.P2175641901744482087

`ogf((4-23x+68x^2-123x^3+122x^4-x^5-153x^6+172x^7-65x^8-8x^9+11x^10-2x^11)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220926

/-- `ogf((4-23x+68x^2-123x^3+122x^4-x^5-153x^6+172x^7-65x^8-8x^9+11x^10-2x^11)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P2175641901744482087.Spec : Prop :=
  ∀ n, P2175641901744482087.a n = A220926 (n + 1)

theorem P2175641901744482087.correct : P2175641901744482087.Spec := by
  intro n
  simp only [A220926, Nat.add_sub_cancel]

end A220926

/-! ## A220926.P16359563354441480495

`A220931(2+∑[n+1])`
-/

namespace A220926.P16359563354441480495
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220931 (2 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A220926.P16359563354441480495

namespace A220926

/-- `A220931(2+∑[n+1])` -/
def P16359563354441480495.Spec : Prop :=
  ∀ n, P16359563354441480495.a n = A220926 (n + 1)

end A220926

/-! ## A220926.P7360834521473031649

`record[A220931(n+1)/A156366(n)]`
-/

namespace A220926.P7360834521473031649
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220931 (n + 1) : ℚ) / (A156366 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220926.P7360834521473031649

namespace A220926

/-- `record[A220931(n+1)/A156366(n)]` -/
def P7360834521473031649.Spec : Prop :=
  ∀ n, P7360834521473031649.a n = (A220926 (n + 1) : ℚ)

end A220926

/-! ## A220926.P12553925581316475217

`record[A220931(n+1)/A162975(n)]`
-/

namespace A220926.P12553925581316475217
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220931 (n + 1) : ℚ) / (A162975 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220926.P12553925581316475217

namespace A220926

/-- `record[A220931(n+1)/A162975(n)]` -/
def P12553925581316475217.Spec : Prop :=
  ∀ n, P12553925581316475217.a n = (A220926 (n + 1) : ℚ)

end A220926

/-! ## A220926.P12522025925942659852

`record[A115359(n)*A220931(n+3)]`
-/

namespace A220926.P12522025925942659852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115359 n * A220931 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220926.P12522025925942659852

namespace A220926

/-- `record[A115359(n)*A220931(n+3)]` -/
def P12522025925942659852.Spec : Prop :=
  ∀ n, P12522025925942659852.a n = A220926 (n + 1)

end A220926

/-!
# A220927: Number of nX3 arrays of the minimum value of corresponding elements and their horizontal, vertical or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 nX3 array.

The programs for A220927, there is no canonical definition to state claims against.
-/

/-! ## A220927.P9545125105821675659

`A220931(∑[n+2]+4)`
-/

namespace A220927.P9545125105821675659
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220931 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A220927.P9545125105821675659

/-!
# A220928: Number of nX4 arrays of the minimum value of corresponding elements and their horizontal, vertical or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 nX4 array.

The programs for A220928, there is no canonical definition to state claims against.
-/

/-! ## A220928.P3459740386813801636

`A220931(∑[n+3]+7)`
-/

namespace A220928.P3459740386813801636
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220931 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A220928.P3459740386813801636

/-!
# A220929: Number of nX5 arrays of the minimum value of corresponding elements and their horizontal, vertical or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 nX5 array.

The programs for A220929, there is no canonical definition to state claims against.
-/

/-! ## A220929.P5883896539683504676

`A220931(eq[2, col(n)-2]+1)`
-/

namespace A220929.P5883896539683504676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220931 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A220929.P5883896539683504676

/-!
# A220930: Number of nX6 arrays of the minimum value of corresponding elements and their horizontal, vertical or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 nX6 array.

The programs for A220930, there is no canonical definition to state claims against.
-/

/-! ## A220930.P4214052922203452340

`A220931(A374007(n+1))`
-/

namespace A220930.P4214052922203452340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220931 (A374007 (n + 1)).toNat

end

end A220930.P4214052922203452340

/-!
# A220931: T(n,k)=Number of nXk arrays of the minimum value of corresponding elements and their horizontal, vertical or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..3 nXk array.

The programs for A220931, there is no canonical definition to state claims against.
-/

/-! ## A220931.P2228396296539535539

`A072089(A219373(n+1))`
-/

namespace A220931.P2228396296539535539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072089 (A219373 (n + 1)).toNat

end

end A220931.P2228396296539535539

/-! ## A220931.P14076215385702864563

`A072088(A221828(n+1)+A220204(n+1))`
-/

namespace A220931.P14076215385702864563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072088 (A221828 (n + 1) + A220204 (n + 1)).toNat

end

end A220931.P14076215385702864563

/-!
# A220932: Equals two maps: number of n X 3 binary arrays indicating the locations of corresponding elements equal to exactly two of their horizontal and antidiagonal neighbors in a random 0..2 n X 3 array.

The programs for A220932, the canonical program `A220932.P14935077308771509124` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220932 has offset 1).

The definition of A220932 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 128 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A220932.P17815845867331120655

`ogf((2+6x)/(1-5x-6x^2))`
-/

namespace A220932.P17815845867331120655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 6] [1, -5, -6] n

end

end A220932.P17815845867331120655

namespace A220932

/-- `ogf((2+6x)/(1-5x-6x^2))` -/
def P17815845867331120655.Spec : Prop :=
  ∀ n, P17815845867331120655.a n = A220932 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17815845867331120655.correct : P17815845867331120655.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A220932, Nat.add_sub_cancel, A220932.P17815845867331120655.a, A220932.P14935077308771509124.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A220932

/-! ## A220932.P8959029185424938244

`5*a(n-1)+6*a(n-2)` with `a(0)=2, a(1)=16`
-/

namespace A220932.P8959029185424938244
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 16] fun n a =>
  5 * a (n - 1) + 6 * a (n - 2)

end

end A220932.P8959029185424938244

namespace A220932

/-- `5*a(n-1)+6*a(n-2)` -/
def P8959029185424938244.Spec : Prop :=
  ∀ n, (P8959029185424938244.a n : ℤ) = A220932 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8959029185424938244.correct : P8959029185424938244.Spec := by
  sequence_tactic Tactics.keepers_merged [A220932] [A220932.P8959029185424938244.a, A220932.P14935077308771509124.a] []

end A220932

/-! ## A220932.P14935077308771509124

`3*6^n-a(n-1)` with `a(0)=2`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220932

/-- `3*6^n-a(n-1)` -/
def P14935077308771509124.Spec : Prop :=
  ∀ n, P14935077308771509124.a n = A220932 (n + 1)

theorem P14935077308771509124.correct : P14935077308771509124.Spec := by
  intro n
  simp only [A220932, Nat.add_sub_cancel]

end A220932

/-! ## A220932.P17984163111388056016

`floor(6^(n+1)/2-a(n-1))` with `a(0)=2`
-/

namespace A220932.P17984163111388056016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  ⌊(6 ^ (n + 1) : ℚ) / 2 - (a (n - 1) : ℚ)⌋

end

end A220932.P17984163111388056016

namespace A220932

/-- `floor(6^(n+1)/2-a(n-1))` -/
def P17984163111388056016.Spec : Prop :=
  ∀ n, P17984163111388056016.a n = A220932 (n + 1)

end A220932

/-! ## A220932.P14574835898062805204

`Δ[∑[6^n]+1-a(n-1)]/2` with `a(0)=2`
-/

namespace A220932.P14574835898062805204
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  ((∑ j ∈ Finset.range (n + 1), f2 j + 1 : ℕ) : ℤ) - f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / 2

end

end A220932.P14574835898062805204

namespace A220932

/-- `Δ[∑[6^n]+1-a(n-1)]/2` -/
def P14574835898062805204.Spec : Prop :=
  ∀ n, P14574835898062805204.a n = (A220932 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P14574835898062805204.correct : P14574835898062805204.Spec := by
  sequence_tactic Tactics.offset_window_closers [A220932] [A220932.P14574835898062805204.f2, A220932.P14574835898062805204.f1, A220932.P14574835898062805204.a, A220932.P14935077308771509124.a] []

end A220932

/-! ## A220932.P608109835483983565

`A215878(2*n+1)/5`
-/

namespace A220932.P608109835483983565
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A215878 (2 * n + 1) : ℚ) / 5

end

end A220932.P608109835483983565

namespace A220932

/-- `A215878(2*n+1)/5` -/
def P608109835483983565.Spec : Prop :=
  ∀ n, P608109835483983565.a n = (A220932 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P608109835483983565.correct : P608109835483983565.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220932] [A220932.P608109835483983565.a, A220932.P14935077308771509124.a] [A215878, A215878.P4546710471104201795.a]

end A220932

/-! ## A220932.P6071765722122652636

`abs(1-3*A014987(n+1))`
-/

namespace A220932.P6071765722122652636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - 3 * A014987 (n + 1)|

end

end A220932.P6071765722122652636

namespace A220932

/-- `abs(1-3*A014987(n+1))` -/
def P6071765722122652636.Spec : Prop :=
  ∀ n, P6071765722122652636.a n = A220932 (n + 1)

end A220932

/-! ## A220932.P1535115795404349733

`A092167(n+1)-lcm(2, ∑[(-6)^n])`
-/

namespace A220932.P1535115795404349733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-6) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092167 (n + 1) - (Int.lcm 2 (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ)

end

end A220932.P1535115795404349733

namespace A220932

/-- `A092167(n+1)-lcm(2, ∑[(-6)^n])` -/
def P1535115795404349733.Spec : Prop :=
  ∀ n, P1535115795404349733.a n = A220932 (n + 1)

end A220932

/-! ## A220932.P10593895466702216576

`∑{#}[n+1, C(n+1, #)*A320469(#)]`
-/

namespace A220932.P10593895466702216576
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A320469 k

end

end A220932.P10593895466702216576

namespace A220932

/-- `∑{#}[n+1, C(n+1, #)*A320469(#)]` -/
def P10593895466702216576.Spec : Prop :=
  ∀ n, P10593895466702216576.a n = A220932 (n + 1)

end A220932

/-! ## A220932.P2017459753611291952

`Δ[Δ[A015540(n)]]-A000400(n)`
-/

namespace A220932.P2017459753611291952
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015540 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A000400 n

end

end A220932.P2017459753611291952

namespace A220932

/-- `Δ[Δ[A015540(n)]]-A000400(n)` -/
def P2017459753611291952.Spec : Prop :=
  ∀ n, P2017459753611291952.a n = A220932 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2017459753611291952.correct : P2017459753611291952.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220932] [A220932.P2017459753611291952.f2, A220932.P2017459753611291952.f1, A220932.P2017459753611291952.a, A220932.P14935077308771509124.a] [A000400, A000400.P10889281521385558416.a, A015540, A015540.P6424508890208897512.a]

end A220932

/-! ## A220932.P10846324219268459723

`Δ[Δ[A015540(n)]-A003464(n)]`
-/

namespace A220932.P10846324219268459723
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015540 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A003464 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220932.P10846324219268459723

namespace A220932

/-- `Δ[Δ[A015540(n)]-A003464(n)]` -/
def P10846324219268459723.Spec : Prop :=
  ∀ n, P10846324219268459723.a n = A220932 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10846324219268459723.correct : P10846324219268459723.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220932] [A220932.P10846324219268459723.f2, A220932.P10846324219268459723.f1, A220932.P10846324219268459723.a, A220932.P14935077308771509124.a] [A003464, A003464.P5796604965084250752.a, A015540, A015540.P6424508890208897512.a]

end A220932

/-! ## A220932.P11180804140526506985

`Δ[Δ[A015540(n)]-A047851(n)]`
-/

namespace A220932.P11180804140526506985
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015540 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A047851 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220932.P11180804140526506985

namespace A220932

/-- `Δ[Δ[A015540(n)]-A047851(n)]` -/
def P11180804140526506985.Spec : Prop :=
  ∀ n, P11180804140526506985.a n = A220932 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11180804140526506985.correct : P11180804140526506985.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220932] [A220932.P11180804140526506985.f2, A220932.P11180804140526506985.f1, A220932.P11180804140526506985.a, A220932.P14935077308771509124.a] [A015540, A015540.P6424508890208897512.a, A047851, A047851.P1255527301914215621.a]

end A220932

/-! ## A220932.P18012642584913549154

`A109501(n+1)+2*A015540(n+1)`
-/

namespace A220932.P18012642584913549154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109501 (n + 1) + 2 * A015540 (n + 1)

end

end A220932.P18012642584913549154

namespace A220932

/-- `A109501(n+1)+2*A015540(n+1)` -/
def P18012642584913549154.Spec : Prop :=
  ∀ n, P18012642584913549154.a n = A220932 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18012642584913549154.correct : P18012642584913549154.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220932] [A220932.P18012642584913549154.a, A220932.P14935077308771509124.a] [A015540, A015540.P6424508890208897512.a, A109501, A109501.P642477870986599064.a]

end A220932

/-!
# A220933: Equals two maps: number of nX4 binary arrays indicating the locations of corresponding elements equal to exactly two of their horizontal and antidiagonal neighbors in a random 0..2 nX4 array.

The programs for A220933, there is no canonical definition to state claims against.
-/

/-! ## A220933.P11078418709021693719

`A221290(∑[n+4]+3)`
-/

namespace A220933.P11078418709021693719
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221290 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A220933.P11078418709021693719

/-! ## A220933.P14594165050380469486

`A220935(A141214(n+1))`
-/

namespace A220933.P14594165050380469486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220935 (A141214 (n + 1)).toNat

end

end A220933.P14594165050380469486

/-!
# A220934: Equals two maps: number of nX5 binary arrays indicating the locations of corresponding elements equal to exactly two of their horizontal and antidiagonal neighbors in a random 0..2 nX5 array.

The programs for A220934, there is no canonical definition to state claims against.
-/

/-! ## A220934.P3658145001453800556

`A220935(Δ[A264443(n)])`
-/

namespace A220934.P3658145001453800556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220935 (f1 (n + 1) - f1 n).toNat

end

end A220934.P3658145001453800556

/-!
# A220936: Equals two maps: number of 2 X n binary arrays indicating the locations of corresponding elements equal to exactly two of their horizontal and antidiagonal neighbors in a random 0..2 2 X n array.

The programs for A220936, there is no canonical definition to state claims against.
-/

/-! ## A220936.P16384050577915196270

`A221290(∑[n+1]+2)`
-/

namespace A220936.P16384050577915196270
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221290 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A220936.P16384050577915196270

/-! ## A220936.P2071847166173661252

`record[A010054(n)*A221290(n+2)]`
-/

namespace A220936.P2071847166173661252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A221290 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220936.P2071847166173661252

/-! ## A220936.P4558297387955356881

`record[A221290(n+1)/A047921(n)]`
-/

namespace A220936.P4558297387955356881
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A221290 (n + 1) : ℚ) / (A047921 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220936.P4558297387955356881

/-! ## A220936.P6445913479497542217

`record[A221290(n+2)*A306629(n)]`
-/

namespace A220936.P6445913479497542217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221290 (n + 2) * A306629 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220936.P6445913479497542217

/-! ## A220936.P2925350363610700300

`record[A023531(n)*A221290(n+3)]`
-/

namespace A220936.P2925350363610700300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 n * A221290 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220936.P2925350363610700300

/-!
# A220937: Equals two maps: number of 3Xn binary arrays indicating the locations of corresponding elements equal to exactly two of their horizontal and antidiagonal neighbors in a random 0..2 3Xn array.

The programs for A220937, there is no canonical definition to state claims against.
-/

/-! ## A220937.P14628676481549835232

`A220935(∑[n+2]+4)`
-/

namespace A220937.P14628676481549835232
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220935 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A220937.P14628676481549835232

/-! ## A220937.P13273101258134405038

`record[gcd(A220935(n+1), A303913(n))]`
-/

namespace A220937.P13273101258134405038
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A220935 (n + 1)) (A303913 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220937.P13273101258134405038

/-!
# A220938: Equals two maps: number of 4Xn binary arrays indicating the locations of corresponding elements equal to exactly two of their horizontal and antidiagonal neighbors in a random 0..2 4Xn array.

The programs for A220938, there is no canonical definition to state claims against.
-/

/-! ## A220938.P15044734901979352605

`A220935(A141214(n)+7)`
-/

namespace A220938.P15044734901979352605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220935 (A141214 n + 7).toNat

end

end A220938.P15044734901979352605

/-! ## A220938.P11797640905612843059

`A220935(A020752(n+1))`
-/

namespace A220938.P11797640905612843059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220935 (A020752 (n + 1)).toNat

end

end A220938.P11797640905612843059

/-!
# A220939: Number of n X 2 arrays of occupancy after each element moves to some horizontal, vertical or antidiagonal neighbor.

The programs for A220939, the canonical program `A220939.P9434066832859757801` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220939 has offset 1).

The definition of A220939 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A220939.P9434066832859757801

`ogf((1+7x-20x^2-30x^3+33x^4-10x^5+x^6)/(1-13x+32x^2-22x^3+62x^4-92x^5+33x^6-x^7))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220939

/-- `ogf((1+7x-20x^2-30x^3+33x^4-10x^5+x^6)/(1-13x+32x^2-22x^3+62x^4-92x^5+33x^6-x^7))` -/
def P9434066832859757801.Spec : Prop :=
  ∀ n, P9434066832859757801.a n = A220939 (n + 1)

theorem P9434066832859757801.correct : P9434066832859757801.Spec := by
  intro n
  simp only [A220939, Nat.add_sub_cancel]

end A220939

/-! ## A220939.P4505513388825128597

`record[gcd(val(n+2, 2), A222549(n+1))]`
-/

namespace A220939.P4505513388825128597
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.valuation (n + 2) 2 : ℤ) (A222549 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220939.P4505513388825128597

namespace A220939

/-- `record[gcd(val(n+2, 2), A222549(n+1))]` -/
def P4505513388825128597.Spec : Prop :=
  ∀ n, (P4505513388825128597.a n : ℤ) = A220939 (n + 1)

end A220939

/-! ## A220939.P13945153949621747897

`record[gcd(A035457(n), A222549(n+1))]`
-/

namespace A220939.P13945153949621747897
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A035457 n) (A222549 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220939.P13945153949621747897

namespace A220939

/-- `record[gcd(A035457(n), A222549(n+1))]` -/
def P13945153949621747897.Spec : Prop :=
  ∀ n, (P13945153949621747897.a n : ℤ) = A220939 (n + 1)

end A220939

/-! ## A220939.P7235485419099597271

`record[and(A033999(n), A222549(n+1))]`
-/

namespace A220939.P7235485419099597271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A033999 n) (A222549 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220939.P7235485419099597271

namespace A220939

/-- `record[and(A033999(n), A222549(n+1))]` -/
def P7235485419099597271.Spec : Prop :=
  ∀ n, P7235485419099597271.a n = A220939 (n + 1)

end A220939

/-! ## A220939.P7003317395171198179

`record[and(A222549(n+1), A280193(n))]`
-/

namespace A220939.P7003317395171198179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A222549 (n + 1)) (A280193 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220939.P7003317395171198179

namespace A220939

/-- `record[and(A222549(n+1), A280193(n))]` -/
def P7003317395171198179.Spec : Prop :=
  ∀ n, P7003317395171198179.a n = A220939 (n + 1)

end A220939

/-! ## A220939.P5224598737506994915

`record[A222549(n+1)^Δ[A008619(n)]]`
-/

namespace A220939.P5224598737506994915
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A222549 (n + 1) : ℚ) ^ (f2 (n + 1) - f2 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220939.P5224598737506994915

namespace A220939

/-- `record[A222549(n+1)^Δ[A008619(n)]]` -/
def P5224598737506994915.Spec : Prop :=
  ∀ n, P5224598737506994915.a n = (A220939 (n + 1) : ℚ)

end A220939

/-! ## A220939.P17990507209923267811

`gcd(A000038(n), A222549(A004277(n)))`
-/

namespace A220939.P17990507209923267811
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A222549 (A004277 n).toNat)

end

end A220939.P17990507209923267811

namespace A220939

/-- `gcd(A000038(n), A222549(A004277(n)))` -/
def P17990507209923267811.Spec : Prop :=
  ∀ n, (P17990507209923267811.a n : ℤ) = A220939 (n + 1)

end A220939

/-!
# A220940: Number of nX3 arrays of occupancy after each element moves to some horizontal, vertical or antidiagonal neighbor.

The programs for A220940, there is no canonical definition to state claims against.
-/

/-! ## A220940.P13045871384381842817

`A220943(∑[n+2]+4)`
-/

namespace A220940.P13045871384381842817
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220943 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A220940.P13045871384381842817

/-!
# A220941: Number of n X 4 arrays of occupancy after each element moves to some horizontal, vertical or antidiagonal neighbor.

The programs for A220941, there is no canonical definition to state claims against.
-/

/-! ## A220941.P18445454019111010468

`A220943(∑[n+3]+7)`
-/

namespace A220941.P18445454019111010468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220943 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A220941.P18445454019111010468

/-!
# A220942: Number of nX5 arrays of occupancy after each element moves to some horizontal, vertical or antidiagonal neighbor.

The programs for A220942, there is no canonical definition to state claims against.
-/

/-! ## A220942.P8475347501856234217

`A220943(A374005(n+1))`
-/

namespace A220942.P8475347501856234217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220943 (A374005 (n + 1)).toNat

end

end A220942.P8475347501856234217

/-! ## A220942.P13286856792637194882

`A220943(Δ[A264443(n)])`
-/

namespace A220942.P13286856792637194882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220943 (f1 (n + 1) - f1 n).toNat

end

end A220942.P13286856792637194882

/-!
# A220944: Expansion of (1+3*x+5*x^2-x^3)/((1-x^2)*(1-3*x^2)).

The programs for A220944, the canonical program `A220944.P9188669809391013596` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220944 has offset 0).

The definition of A220944 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+3x+5x^2-x^3)/(1-4x^2+3x^4))` (program `A220944.P9188669809391013596`, by `A220944.P9188669809391013596.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A220944.P9188669809391013596

`ogf((1+3x+5x^2-x^3)/(1-4x^2+3x^4))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220944

/-- `ogf((1+3x+5x^2-x^3)/(1-4x^2+3x^4))` -/
def P9188669809391013596.Spec : Prop :=
  ∀ n, P9188669809391013596.a n = A220944 n

theorem P9188669809391013596.correct : P9188669809391013596.Spec := by
  intro n
  simp only [A220944]

end A220944

/-! ## A220944.P4143675185320238981

`4*a(n-2)-3*a(n-4)` with `a(0)=1, a(1)=3, a(2)=9, a(3)=11`
-/

namespace A220944.P4143675185320238981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 9, 11] fun n a =>
  4 * a (n - 2) - 3 * a (n - 4)

end

end A220944.P4143675185320238981

namespace A220944

/-- `4*a(n-2)-3*a(n-4)` -/
def P4143675185320238981.Spec : Prop :=
  ∀ n, P4143675185320238981.a n = A220944 n

/-- Found by the tactic `generating_function`. -/
theorem P4143675185320238981.correct : P4143675185320238981.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A220944, Nat.add_sub_cancel, A220944.P4143675185320238981.a, A220944.P9188669809391013596.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A220944

/-! ## A220944.P12996219993492074453

`or(2, a(n-1))*gcd(3, n%2)` with `a(0)=1`
-/

namespace A220944.P12996219993492074453
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor 2 (a (n - 1)) * Nat.gcd 3 (n % 2)

end

end A220944.P12996219993492074453

namespace A220944

/-- `or(2, a(n-1))*gcd(3, n%2)` -/
def P12996219993492074453.Spec : Prop :=
  ∀ n, (P12996219993492074453.a n : ℤ) = A220944 n

end A220944

/-! ## A220944.P16984409662427553642

`xor(2, 3*a(n-2)+1)+3` with `a(0)=1, a(1)=3`
-/

namespace A220944.P16984409662427553642
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  Nat.xor 2 (3 * a (n - 2) + 1) + 3

end

end A220944.P16984409662427553642

namespace A220944

/-- `xor(2, 3*a(n-2)+1)+3` -/
def P16984409662427553642.Spec : Prop :=
  ∀ n, (P16984409662427553642.a n : ℤ) = A220944 n

end A220944

/-! ## A220944.P791987835727560190

`or(4, 3*(a(n-2)+2))-4` with `a(0)=1, a(1)=3`
-/

namespace A220944.P791987835727560190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  Int.lor 4 (3 * (a (n - 2) + 2)) - 4

end

end A220944.P791987835727560190

namespace A220944

/-- `or(4, 3*(a(n-2)+2))-4` -/
def P791987835727560190.Spec : Prop :=
  ∀ n, P791987835727560190.a n = A220944 n

end A220944

/-! ## A220944.P10671364448698672712

`a(n-1)%4*or(2, a(n-1))` with `a(0)=1`
-/

namespace A220944.P10671364448698672712
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) % 4 * Nat.lor 2 (a (n - 1))

end

end A220944.P10671364448698672712

namespace A220944

/-- `a(n-1)%4*or(2, a(n-1))` -/
def P10671364448698672712.Spec : Prop :=
  ∀ n, (P10671364448698672712.a n : ℤ) = A220944 n

end A220944

/-! ## A220944.P16984466977847734256

`or(2, a(n-1))*a(and(1, 1-n))` with `a(0)=1`
-/

namespace A220944.P16984466977847734256
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor 2 (a (n - 1)) * a (Int.land 1 (1 - (n : ℤ))).toNat

end

end A220944.P16984466977847734256

namespace A220944

/-- `or(2, a(n-1))*a(and(1, 1-n))` -/
def P16984466977847734256.Spec : Prop :=
  ∀ n, (P16984466977847734256.a n : ℤ) = A220944 n

end A220944

/-! ## A220944.P18341101109725887711

`2*A062547(n)-A010684(n)`
-/

namespace A220944.P18341101109725887711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A062547 n - A010684 n

end

end A220944.P18341101109725887711

namespace A220944

/-- `2*A062547(n)-A010684(n)` -/
def P18341101109725887711.Spec : Prop :=
  ∀ n, P18341101109725887711.a n = A220944 n

end A220944

/-! ## A220944.P14531903259743831041

`2*A117855(n+1)-A176040(n)`
-/

namespace A220944.P14531903259743831041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A117855 (n + 1) - A176040 n

end

end A220944.P14531903259743831041

namespace A220944

/-- `2*A117855(n+1)-A176040(n)` -/
def P14531903259743831041.Spec : Prop :=
  ∀ n, P14531903259743831041.a n = A220944 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14531903259743831041.correct : P14531903259743831041.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220944] [A220944.P14531903259743831041.a, A220944.P9188669809391013596.a] [A117855, A117855.P1819085015410306680.a, A176040, A176040.P15364412585203840205.a]

end A220944

/-! ## A220944.P18358331897472103874

`A062547(n)+A062547(n)-A176040(n+1)`
-/

namespace A220944.P18358331897472103874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062547 n + (A062547 n - A176040 (n + 1))

end

end A220944.P18358331897472103874

namespace A220944

/-- `A062547(n)+A062547(n)-A176040(n+1)` -/
def P18358331897472103874.Spec : Prop :=
  ∀ n, P18358331897472103874.a n = A220944 n

end A220944

/-! ## A220944.P11549072117387426547

`∪[A036543(n), A171498(n)]`
-/

namespace A220944.P11549072117387426547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036543 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171498 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A220944.P11549072117387426547

namespace A220944

/-- `∪[A036543(n), A171498(n)]` -/
def P11549072117387426547.Spec : Prop :=
  ∀ n, (P11549072117387426547.a n : ℤ) = A220944 n

end A220944

/-!
# A220945: Number of partitions of n into non-consecutive distinct squares.

The programs for A220945, there is no canonical definition to state claims against.
-/

/-! ## A220945.P2538191569540156090

`A010055(A136085(3*n+1)+char[A224517(n+1)])`
-/

namespace A220945.P2538191569540156090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224517 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010055 (A136085 (3 * n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)).toNat

end

end A220945.P2538191569540156090

/-! ## A220945.P1552912955039597398

`A010057(char[A224517(n+1)]*A106829(n+1))`
-/

namespace A220945.P1552912955039597398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224517 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010057 (((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A106829 (n + 1)).toNat

end

end A220945.P1552912955039597398

/-! ## A220945.P14286023165004636318

`A117198(A139208(n+2))`
-/

namespace A220945.P14286023165004636318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117198 (A139208 (n + 2)).toNat

end

end A220945.P14286023165004636318

/-! ## A220945.P9614581498855066536

`A359377(A024631(n+1))`
-/

namespace A220945.P9614581498855066536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359377 (A024631 (n + 1)).toNat

end

end A220945.P9614581498855066536

/-!
# A220946: Expansion of (1+2*x+2*x^2-x^3)/((1-x)*(1+x)*(1-3x^2)).

The programs for A220946, the canonical program `A220946.P12238386290465146901` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220946 has offset 0).

The definition of A220946 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x+2x^2-x^3)/(1-4x^2+3x^4))` (program `A220946.P12238386290465146901`, by `A220946.P12238386290465146901.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A220946.P12238386290465146901

`ogf((1+2x+2x^2-x^3)/(1-4x^2+3x^4))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220946

/-- `ogf((1+2x+2x^2-x^3)/(1-4x^2+3x^4))` -/
def P12238386290465146901.Spec : Prop :=
  ∀ n, P12238386290465146901.a n = A220946 n

theorem P12238386290465146901.correct : P12238386290465146901.Spec := by
  intro n
  simp only [A220946]

end A220946

/-! ## A220946.P12774254431532417092

`4*a(n-2)-3*a(n-4)` with `a(0)=1, a(1)=2, a(2)=6, a(3)=7`
-/

namespace A220946.P12774254431532417092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 6, 7] fun n a =>
  4 * a (n - 2) - 3 * a (n - 4)

end

end A220946.P12774254431532417092

namespace A220946

/-- `4*a(n-2)-3*a(n-4)` -/
def P12774254431532417092.Spec : Prop :=
  ∀ n, P12774254431532417092.a n = A220946 n

/-- Found by the tactic `generating_function`. -/
theorem P12774254431532417092.correct : P12774254431532417092.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A220946, Nat.add_sub_cancel, A220946.P12774254431532417092.a, A220946.P12238386290465146901.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A220946

/-! ## A220946.P9410639547623858540

`lcm(3, a(n-1))+n%2` with `a(0)=1, a(1)=2`
-/

namespace A220946.P9410639547623858540
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  Nat.lcm 3 (a (n - 1)) + n % 2

end

end A220946.P9410639547623858540

namespace A220946

/-- `lcm(3, a(n-1))+n%2` -/
def P9410639547623858540.Spec : Prop :=
  ∀ n, (P9410639547623858540.a n : ℤ) = A220946 n

end A220946

/-! ## A220946.P10845955032239512284

`(-1)^n+3*a(n-2)+2` with `a(0)=1, a(1)=2`
-/

namespace A220946.P10845955032239512284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (-1) ^ n + (3 * a (n - 2) + 2)

end

end A220946.P10845955032239512284

namespace A220946

/-- `(-1)^n+3*a(n-2)+2` -/
def P10845955032239512284.Spec : Prop :=
  ∀ n, P10845955032239512284.a n = A220946 n

/-- Found by the tactic `generating_function`. -/
theorem P10845955032239512284.correct : P10845955032239512284.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A220946, Nat.add_sub_cancel, A220946.P10845955032239512284.a, A220946.P12238386290465146901.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A220946

/-! ## A220946.P17591049264471593244

`3%xor(n, -n)+3*a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A220946.P17591049264471593244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  Int.tmod 3 (Int.xor (n : ℤ) (-(n : ℤ))) + 3 * a (n - 2)

end

end A220946.P17591049264471593244

namespace A220946

/-- `3%xor(n, -n)+3*a(n-2)` -/
def P17591049264471593244.Spec : Prop :=
  ∀ n, P17591049264471593244.a n = A220946 n

end A220946

/-! ## A220946.P17291998769167876345

`3*(a(n-2)+1)-2*and(1, n)` with `a(0)=1, a(1)=2`
-/

namespace A220946.P17291998769167876345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  3 * (a (n - 2) + 1) - (2 * Nat.land 1 n : ℤ)

end

end A220946.P17291998769167876345

namespace A220946

/-- `3*(a(n-2)+1)-2*and(1, n)` -/
def P17291998769167876345.Spec : Prop :=
  ∀ n, P17291998769167876345.a n = A220946 n

end A220946

/-! ## A220946.P3215057899492627536

`A052993(n)+A030439(n)`
-/

namespace A220946.P3215057899492627536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052993 n + A030439 n

end

end A220946.P3215057899492627536

namespace A220946

/-- `A052993(n)+A030439(n)` -/
def P3215057899492627536.Spec : Prop :=
  ∀ n, P3215057899492627536.a n = A220946 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3215057899492627536.correct : P3215057899492627536.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A220946, Nat.add_sub_cancel, A220946.P3215057899492627536.a, A220946.P12238386290465146901.a, A030439, A030439.P6091865569706183357.a, A052993, A052993.P1360707438407566205.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 2, -1] [1, 0, -4, 0, 3] [1] [1, 0, -4, 0, 3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A220946

/-! ## A220946.P6353634598602392632

`Δ[A181655(n+1)]-1`
-/

namespace A220946.P6353634598602392632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181655 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A220946.P6353634598602392632

namespace A220946

/-- `Δ[A181655(n+1)]-1` -/
def P6353634598602392632.Spec : Prop :=
  ∀ n, P6353634598602392632.a n = A220946 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6353634598602392632.correct : P6353634598602392632.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A220946, Nat.add_sub_cancel, A220946.P6353634598602392632.f1, A220946.P6353634598602392632.a, A220946.P12238386290465146901.a, A181655, A181655.P2443230768199652238.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 2, -1] [1, 0, -4, 0, 3] [1] [1, 0, -4, 0, 3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 2, 0, -1, 1] [1, 0, -4, 0, 3] [1] [1, 0, -4, 0, 3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 2, 0, -1, 1] [1, 0, -4, 0, 3] [1] [1, 0, -4, 0, 3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A220946

/-! ## A220946.P12376730195019342030

`∪[A060816(n), A134931(n)]`
-/

namespace A220946.P12376730195019342030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060816 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134931 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A220946.P12376730195019342030

namespace A220946

/-- `∪[A060816(n), A134931(n)]` -/
def P12376730195019342030.Spec : Prop :=
  ∀ n, (P12376730195019342030.a n : ℤ) = A220946 n

end A220946

/-! ## A220946.P5216103904675666648

`∪[A060816(n+1)-1, A060816(n+1)]`
-/

namespace A220946.P5216103904675666648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060816 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060816 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A220946.P5216103904675666648

namespace A220946

/-- `∪[A060816(n+1)-1, A060816(n+1)]` -/
def P5216103904675666648.Spec : Prop :=
  ∀ n, (P5216103904675666648.a n : ℤ) = A220946 n

end A220946

/-!
# A220948: Expansion of (1-x)^2*(1-3*x)/(1-9*x+28*x^2-35*x^3+15*x^4-x^5).

The programs for A220948, the canonical program `A220948.P6114342175384735957` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220948 has offset 0).

The definition of A220948 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-5x+7x^2-3x^3)/(1-9x+28x^2-35x^3+15x^4-x^5))` (program `A220948.P6114342175384735957`, by `A220948.P6114342175384735957.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A220948.P6114342175384735957

`ogf((1-5x+7x^2-3x^3)/(1-9x+28x^2-35x^3+15x^4-x^5))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220948

/-- `ogf((1-5x+7x^2-3x^3)/(1-9x+28x^2-35x^3+15x^4-x^5))` -/
def P6114342175384735957.Spec : Prop :=
  ∀ n, P6114342175384735957.a n = A220948 n

theorem P6114342175384735957.correct : P6114342175384735957.Spec := by
  intro n
  simp only [A220948]

end A220948

/-! ## A220948.P11070210676378650592

`9*a(n-1)-28*a(n-2)+35*a(n-3)-15*a(n-4)+a(n-5)` with `a(0)=1, a(1)=4, a(2)=15, a(3)=55, a(4)=200`
-/

namespace A220948.P11070210676378650592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 15, 55, 200] fun n a =>
  9 * a (n - 1) - 28 * a (n - 2) + 35 * a (n - 3) - 15 * a (n - 4) + a (n - 5)

end

end A220948.P11070210676378650592

namespace A220948

/-- `9*a(n-1)-28*a(n-2)+35*a(n-3)-15*a(n-4)+a(n-5)` -/
def P11070210676378650592.Spec : Prop :=
  ∀ n, P11070210676378650592.a n = A220948 n

/-- Found by the tactic `generating_function`. -/
theorem P11070210676378650592.correct : P11070210676378650592.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A220948, Nat.add_sub_cancel, A220948.P11070210676378650592.a, A220948.P6114342175384735957.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A220948

/-! ## A220948.P1492585503054295903

`Δ[A231182(2*n+3)]`
-/

namespace A220948.P1492585503054295903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231182 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220948.P1492585503054295903

namespace A220948

/-- `Δ[A231182(2*n+3)]` -/
def P1492585503054295903.Spec : Prop :=
  ∀ n, P1492585503054295903.a n = A220948 n

end A220948

/-! ## A220948.P1198690766494856958

`A231181(2*n)-A231182(2*n+3)`
-/

namespace A220948.P1198690766494856958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231181 (2 * n) - A231182 (2 * n + 3)

end

end A220948.P1198690766494856958

namespace A220948

/-- `A231181(2*n)-A231182(2*n+3)` -/
def P1198690766494856958.Spec : Prop :=
  ∀ n, P1198690766494856958.a n = A220948 n

end A220948

/-! ## A220948.P13023461689109759995

`A224422(n)+A370074(n)-A370051(n)`
-/

namespace A220948.P13023461689109759995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224422 n + (A370074 n - A370051 n)

end

end A220948.P13023461689109759995

namespace A220948

/-- `A224422(n)+A370074(n)-A370051(n)` -/
def P13023461689109759995.Spec : Prop :=
  ∀ n, P13023461689109759995.a n = A220948 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13023461689109759995.correct : P13023461689109759995.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A220948, Nat.add_sub_cancel, A220948.P13023461689109759995.a, A220948.P6114342175384735957.a, A224422, A224422.P8756552002184330950.a, A370051, A370051.P8165503736466036002.a, A370074, A370074.P8076785003635211346.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -5, 7, -3] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -6, 10, -4] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -5, 6, -1] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -4, 3] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A220948

/-! ## A220948.P11889782514649776237

`Δ[A224509(n)]-A216710(n)`
-/

namespace A220948.P11889782514649776237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224509 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A216710 n

end

end A220948.P11889782514649776237

namespace A220948

/-- `Δ[A224509(n)]-A216710(n)` -/
def P11889782514649776237.Spec : Prop :=
  ∀ n, P11889782514649776237.a n = A220948 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11889782514649776237.correct : P11889782514649776237.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A220948, Nat.add_sub_cancel, A220948.P11889782514649776237.f1, A220948.P11889782514649776237.a, A220948.P6114342175384735957.a, A216710, A216710.P16776522567471702591.a, A224509, A224509.P935142278126888776.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -5, 7, -3] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -6, 11, -6] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -6, 11, -6] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -6, 11, -6, 1] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A220948

/-! ## A220948.P5735141550621435305

`A224509(n+1)-A224514(n+1)`
-/

namespace A220948.P5735141550621435305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224509 (n + 1) - A224514 (n + 1)

end

end A220948.P5735141550621435305

namespace A220948

/-- `A224509(n+1)-A224514(n+1)` -/
def P5735141550621435305.Spec : Prop :=
  ∀ n, P5735141550621435305.a n = A220948 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5735141550621435305.correct : P5735141550621435305.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A220948, Nat.add_sub_cancel, A220948.P5735141550621435305.a, A220948.P6114342175384735957.a, A224509, A224509.P935142278126888776.a, A224514, A224514.P17659718579249174996.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -5, 7, -3] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -7, 16, -13, 3] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -6, 11, -6] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A220948

/-! ## A220948.P1564044542415076641

`Δ[A224514(n+1)]-A216710(n+1)`
-/

namespace A220948.P1564044542415076641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224514 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A216710 (n + 1)

end

end A220948.P1564044542415076641

namespace A220948

/-- `Δ[A224514(n+1)]-A216710(n+1)` -/
def P1564044542415076641.Spec : Prop :=
  ∀ n, P1564044542415076641.a n = A220948 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1564044542415076641.correct : P1564044542415076641.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A220948, Nat.add_sub_cancel, A220948.P1564044542415076641.f1, A220948.P1564044542415076641.a, A220948.P6114342175384735957.a, A216710, A216710.P16776522567471702591.a, A224514, A224514.P17659718579249174996.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -5, 7, -3] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, -7, 16, -13, 3] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -7, 16, -13, 3] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -6, 11, -6, 1] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A220948

/-! ## A220948.P3291103126860280496

`Δ[A336675(2*(n+1))]-A216710(n+1)`
-/

namespace A220948.P3291103126860280496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336675 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A216710 (n + 1)

end

end A220948.P3291103126860280496

namespace A220948

/-- `Δ[A336675(2*(n+1))]-A216710(n+1)` -/
def P3291103126860280496.Spec : Prop :=
  ∀ n, P3291103126860280496.a n = A220948 n

end A220948

/-! ## A220948.P13228902525512606838

`A224509(n+1)-(A224509(n)+A216710(n))`
-/

namespace A220948.P13228902525512606838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224509 (n + 1) - (A224509 n + A216710 n)

end

end A220948.P13228902525512606838

namespace A220948

/-- `A224509(n+1)-(A224509(n)+A216710(n))` -/
def P13228902525512606838.Spec : Prop :=
  ∀ n, P13228902525512606838.a n = A220948 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13228902525512606838.correct : P13228902525512606838.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A220948, Nat.add_sub_cancel, A220948.P13228902525512606838.a, A220948.P6114342175384735957.a, A216710, A216710.P16776522567471702591.a, A224509, A224509.P935142278126888776.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -5, 7, -3] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -6, 11, -6] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -6, 11, -6] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -6, 11, -6, 1] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A220948

/-!
# A220950: Number of distinct languages accepted by unary nondeterministic finite automata of n states.

The programs for A220950, there is no canonical definition to state claims against.
-/

/-! ## A220950.P9025144050729433093

`round(((7/4)^(n+1))²)`
-/

namespace A220950.P9025144050729433093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((((7 : ℚ) / 4) ^ (n + 1)) ^ 2)

end

end A220950.P9025144050729433093

/-!
# A220951: Primes p such that p+6 is also prime and there is a power of two in the interval (p,p+6).

The programs for A220951, there is no canonical definition to state claims against.
-/

/-! ## A220951.P12603835765209263382

`A181741(A364350(2*n)+A332743(n)+A167701(n+1))`
-/

namespace A220951.P12603835765209263382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181741 (A364350 (2 * n) + (A332743 n + A167701 (n + 1))).toNat

end

end A220951.P12603835765209263382

/-! ## A220951.P18205770587418394721

`A087821(A163685(n+1))`
-/

namespace A220951.P18205770587418394721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087821 (A163685 (n + 1)).toNat

end

end A220951.P18205770587418394721

/-!
# A220952: A twisted enumeration of the nonnegative integers.

The programs for A220952, there is no canonical definition to state claims against.
-/

/-! ## A220952.P14363688660245040595

`fo[A300855(n)]`
-/

namespace A220952.P14363688660245040595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300855 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A220952.P14363688660245040595

/-! ## A220952.P13537436270865523536

`A307403(A300855(A307403(n)))`
-/

namespace A220952.P13537436270865523536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307403 (A300855 (A307403 n).toNat).toNat

end

end A220952.P13537436270865523536

/-!
# A220953: Primes p such that floor(sqrt(2)) + floor(sqrt(3)) + floor(sqrt(5)) + ... + floor(sqrt(p)) is prime.

The programs for A220953, there is no canonical definition to state claims against.
-/

/-! ## A220953.P4089872431843248859

`A178642(A041075(n+2)-A071766(n))`
-/

namespace A220953.P4089872431843248859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178642 (A041075 (n + 2) - A071766 n).toNat

end

end A220953.P4089872431843248859

/-!
# A220955: O.g.f.: Sum_{n>=0} (2*n+1)^(2*n+1) * exp(-(2*n+1)^2*x) * x^n / n!.

The programs for A220955, the canonical program `A220955.P17249975709183941203` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220955 has offset 0).

The definition of A220955 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A220955.P17249975709183941203

`1/n!*∑{#}[n, (-1)^(n-#)*C(n, #)*(2*#+1)^(2*n+1)]`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220955

/-- `1/n!*∑{#}[n, (-1)^(n-#)*C(n, #)*(2*#+1)^(2*n+1)]` -/
def P17249975709183941203.Spec : Prop :=
  ∀ n, P17249975709183941203.a n = (A220955 n : ℚ)

end A220955

/-! ## A220955.P15529851559942032511

`2^n*A348087(n+1)`
-/

namespace A220955.P15529851559942032511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A348087 (n + 1)

end

end A220955.P15529851559942032511

namespace A220955

/-- `2^n*A348087(n+1)` -/
def P15529851559942032511.Spec : Prop :=
  ∀ n, P15529851559942032511.a n = A220955 n

end A220955

/-! ## A220955.P8434988034957961875

`A154537(A056220(n+1))`
-/

namespace A220955.P8434988034957961875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154537 (A056220 (n + 1)).toNat

end

end A220955.P8434988034957961875

namespace A220955

/-- `A154537(A056220(n+1))` -/
def P8434988034957961875.Spec : Prop :=
  ∀ n, P8434988034957961875.a n = A220955 n

end A220955

/-!
# A220956: (Binomial(2n, n) - binomial(2n - 2, n - 1)) (mod n^2) - n - 2.

The programs for A220956, the canonical program `A220956.P15267301328212211979` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220956 has offset 1).

The definition of A220956 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A220956.P15267301328212211979

`(C(2*(n+1), n+1)-C(2*(n+1)-2, n))%(n+1)²-(n+1)-2`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220956

/-- `(C(2*(n+1), n+1)-C(2*(n+1)-2, n))%(n+1)²-(n+1)-2` -/
def P15267301328212211979.Spec : Prop :=
  ∀ n, P15267301328212211979.a n = A220956 (n + 1)

theorem P15267301328212211979.correct : P15267301328212211979.Spec := by
  intro n
  simp only [A220956, Nat.add_sub_cancel]

end A220956

/-! ## A220956.P10026391978281080309

`A051924(n+1)%(n+1)²-(n+3)`
-/

namespace A220956.P10026391978281080309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A051924 (n + 1)) ((n + 1) ^ 2 : ℤ) - (n + 3 : ℤ)

end

end A220956.P10026391978281080309

namespace A220956

/-- `A051924(n+1)%(n+1)²-(n+3)` -/
def P10026391978281080309.Spec : Prop :=
  ∀ n, P10026391978281080309.a n = A220956 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10026391978281080309.correct : P10026391978281080309.Spec := by
  intro n
  simp only [A220956, Nat.add_sub_cancel, A220956.P10026391978281080309.a, A220956.P15267301328212211979.a, A051924, A051924.P18005250198217998116.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A220956

/-!
# A220957: Equals two maps: number of nX3 binary arrays indicating the locations of corresponding elements equal to exactly two of their horizontal, diagonal and antidiagonal neighbors in a random 0..3 nX3 array.

The programs for A220957, there is no canonical definition to state claims against.
-/

/-! ## A220957.P3443909751562328290

`A220959(∑[n+3]+1)`
-/

namespace A220957.P3443909751562328290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220959 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A220957.P3443909751562328290

/-! ## A220957.P645833531599195639

`record[ratio[A220959(A130297(n+1))]]`
-/

namespace A220957.P645833531599195639
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220959 (A130297 (n + 1)).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220957.P645833531599195639

/-!
# A220958: Equals two maps: number of nX4 binary arrays indicating the locations of corresponding elements equal to exactly two of their horizontal, diagonal and antidiagonal neighbors in a random 0..3 nX4 array.

The programs for A220958, there is no canonical definition to state claims against.
-/

/-! ## A220958.P8657913457959736721

`A220959(A141214(n+1))`
-/

namespace A220958.P8657913457959736721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220959 (A141214 (n + 1)).toNat

end

end A220958.P8657913457959736721

/-!
# A220960: Equals two maps: number of 3Xn binary arrays indicating the locations of corresponding elements equal to exactly two of their horizontal, diagonal and antidiagonal neighbors in a random 0..3 3Xn array.

The programs for A220960, there is no canonical definition to state claims against.
-/

/-! ## A220960.P4711620676469197300

`A220959(∑[n+2]+4)`
-/

namespace A220960.P4711620676469197300
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220959 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A220960.P4711620676469197300

/-! ## A220960.P12783674509233446545

`record[gcd(A220959(n+2), A290317(n))]`
-/

namespace A220960.P12783674509233446545
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A220959 (n + 2)) (A290317 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220960.P12783674509233446545

/-!
# A220961: Equals two maps: number of 4Xn binary arrays indicating the locations of corresponding elements equal to exactly two of their horizontal, diagonal and antidiagonal neighbors in a random 0..3 4Xn array.

The programs for A220961, there is no canonical definition to state claims against.
-/

/-! ## A220961.P13528417827322072700

`A220959(∑[n+3]+7)`
-/

namespace A220961.P13528417827322072700
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220959 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A220961.P13528417827322072700

/-!
# A220962: Faulhaber's triangle: triangle of numerators of coefficients of power-sum polynomials.

The programs for A220962, there is no canonical definition to state claims against.
-/

/-! ## A220962.P4737232747445918161

`A023532(n)*A162298(A083920(n))`
-/

namespace A220962.P4737232747445918161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023532 n * A162298 (A083920 n).toNat

end

end A220962.P4737232747445918161

/-! ## A220962.P10437573399979724920

`A162298(A083920(n))%A027465(n)`
-/

namespace A220962.P10437573399979724920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A162298 (A083920 n).toNat) (A027465 n)

end

end A220962.P10437573399979724920

/-! ## A220962.P103261390682612355

`char[A007401(1+n)]*A162298(A083920(n))`
-/

namespace A220962.P103261390682612355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007401 (1 + n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A162298 (A083920 n).toNat

end

end A220962.P103261390682612355

/-! ## A220962.P951531448622176196

`A162298(n+1-A183110(n+1))%A027465(n)`
-/

namespace A220962.P951531448622176196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A162298 ((n + 1 : ℤ) - A183110 (n + 1)).toNat) (A027465 n)

end

end A220962.P951531448622176196

/-! ## A220962.P2730898093622831051

`(A162298(A083920(n))+A000007(n))%A193845(n)`
-/

namespace A220962.P2730898093622831051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A162298 (A083920 n).toNat + A000007 n) (A193845 n)

end

end A220962.P2730898093622831051

/-!
# A220963: Faulhaber's triangle: triangle of denominators of coefficients of power-sum polynomials.

The programs for A220963, there is no canonical definition to state claims against.
-/

/-! ## A220963.P11416952141473043291

`A162299(A083920(n*A023532(n)))`
-/

namespace A220963.P11416952141473043291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162299 (A083920 ((n : ℤ) * A023532 n).toNat).toNat

end

end A220963.P11416952141473043291

/-! ## A220963.P1391494529810872034

`gcd(A094587(n), A162299(A083920(n)))`
-/

namespace A220963.P1391494529810872034
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A094587 n) (A162299 (A083920 n).toNat)

end

end A220963.P1391494529810872034

/-!
# A220964: Equals one maps: number of nX2 binary arrays indicating the locations of corresponding elements equal to exactly one of their king-move neighbors in a random 0..2 nX2 array.

The programs for A220964, there is no canonical definition to state claims against.
-/

/-! ## A220964.P11799929035774949826

`A220967(∑[n+1]+2)`
-/

namespace A220964.P11799929035774949826
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220967 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A220964.P11799929035774949826

/-! ## A220964.P16681089716140960843

`record[A220967(n+3)/A111540(n)]`
-/

namespace A220964.P16681089716140960843
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220967 (n + 3) : ℚ) / (A111540 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220964.P16681089716140960843

/-! ## A220964.P16382374457111405544

`record[A220967(n+2)/A152260(n+1)]`
-/

namespace A220964.P16382374457111405544
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220967 (n + 2) : ℚ) / (A152260 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220964.P16382374457111405544

/-! ## A220964.P16178976017527467289

`record[A220967(n+3)/A039814(n+1)]`
-/

namespace A220964.P16178976017527467289
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220967 (n + 3) : ℚ) / (A039814 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220964.P16178976017527467289

/-!
# A220965: Equals one maps: number of nX3 binary arrays indicating the locations of corresponding elements equal to exactly one of their king-move neighbors in a random 0..2 nX3 array.

The programs for A220965, there is no canonical definition to state claims against.
-/

/-! ## A220965.P13434310948906800019

`A220967(∑[n+2]+4)`
-/

namespace A220965.P13434310948906800019
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220967 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A220965.P13434310948906800019

/-! ## A220965.P10069207492629268806

`record[gcd(A092921(n), A220967(n+4))]`
-/

namespace A220965.P10069207492629268806
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A092921 n) (A220967 (n + 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220965.P10069207492629268806

/-! ## A220965.P8202439923181110069

`record[A220967(n+4)/A220922(n+1)]`
-/

namespace A220965.P8202439923181110069
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220967 (n + 4) : ℚ) / (A220922 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220965.P8202439923181110069

/-!
# A220966: Equals one maps: number of nX4 binary arrays indicating the locations of corresponding elements equal to exactly one of their king-move neighbors in a random 0..2 nX4 array.

The programs for A220966, there is no canonical definition to state claims against.
-/

/-! ## A220966.P7429717848094591902

`A220967(∑[n+3]+7)`
-/

namespace A220966.P7429717848094591902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220967 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A220966.P7429717848094591902

/-! ## A220966.P9315523486985204081

`record[A220967(A189725(2*n+5))]`
-/

namespace A220966.P9315523486985204081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220967 (A189725 (2 * n + 5)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220966.P9315523486985204081

/-!
# A220967: T(n,k)=Equals one maps: number of nXk binary arrays indicating the locations of corresponding elements equal to exactly one of their king-move neighbors in a random 0..2 nXk array.

The programs for A220967, there is no canonical definition to state claims against.
-/

/-! ## A220967.P5294972627193429799

`A117707(A118185(n))*A137688(n)`
-/

namespace A220967.P5294972627193429799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117707 (A118185 n).toNat * A137688 n

end

end A220967.P5294972627193429799

/-! ## A220967.P10716704631979886427

`A172305(A022168(n))^A109004(n)`
-/

namespace A220967.P10716704631979886427
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A172305 (A022168 n).toNat : ℚ) ^ (A109004 n : ℤ)

end

end A220967.P10716704631979886427

/-! ## A220967.P7093746189240493324

`A221590(n+1)-A184963(A172349(n))`
-/

namespace A220967.P7093746189240493324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221590 (n + 1) - A184963 (A172349 n).toNat

end

end A220967.P7093746189240493324

/-! ## A220967.P9202430218601318056

`A221590(n+1)-A241705(A117401(n))`
-/

namespace A220967.P9202430218601318056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221590 (n + 1) - A241705 (A117401 n).toNat

end

end A220967.P9202430218601318056

/-! ## A220967.P17645178305335037040

`A220751(n+1)+A025465(A250973(n+1))`
-/

namespace A220967.P17645178305335037040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220751 (n + 1) + A025465 (A250973 (n + 1)).toNat

end

end A220967.P17645178305335037040

/-!
# A220968: Positions in A030229 where odd terms occur.

The programs for A220968, the canonical program `A220968.P10713292117237987633` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220968 has offset 1).

The definition of A220968 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6650 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A220968.P15757139538024834836

`comp[A220969(1+n)-1]+1`
-/

namespace A220968.P15757139538024834836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220969 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A220968.P15757139538024834836

namespace A220968

/-- `comp[A220969(1+n)-1]+1` -/
def P15757139538024834836.Spec : Prop :=
  ∀ n, (P15757139538024834836.a n : ℤ) = A220968 (n + 1)

end A220968

/-! ## A220968.P10713292117237987633

`eq[1, A030229(n+1)%2]+1`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A220968

/-- `eq[1, A030229(n+1)%2]+1` -/
def P10713292117237987633.Spec : Prop :=
  ∀ n, (P10713292117237987633.a n : ℤ) = A220968 (n + 1)

theorem P10713292117237987633.correct : P10713292117237987633.Spec := by
  intro n
  simp only [A220968, Nat.add_sub_cancel]

end A220968

/-! ## A220968.P6757106529541540648

`eq[1, gcd(2, A077448(1+n))]+1`
-/

namespace A220968.P6757106529541540648
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A077448 (1 + n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A220968.P6757106529541540648

namespace A220968

/-- `eq[1, gcd(2, A077448(1+n))]+1` -/
def P6757106529541540648.Spec : Prop :=
  ∀ n, (P6757106529541540648.a n : ℤ) = A220968 (n + 1)

end A220968

/-! ## A220968.P2850852247423782905

`record[A158360(eq[1, A008683(n+1)]+1)+n+1]`
-/

namespace A220968.P2850852247423782905
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158360 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 1) + (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220968.P2850852247423782905

namespace A220968

/-- `record[A158360(eq[1, A008683(n+1)]+1)+n+1]` -/
def P2850852247423782905.Spec : Prop :=
  ∀ n, P2850852247423782905.a n = A220968 (n + 1)

end A220968

/-! ## A220968.P419050933085339984

`A070548(A056913(n+1))`
-/

namespace A220968.P419050933085339984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070548 (A056913 (n + 1)).toNat

end

end A220968.P419050933085339984

namespace A220968

/-- `A070548(A056913(n+1))` -/
def P419050933085339984.Spec : Prop :=
  ∀ n, P419050933085339984.a n = A220968 (n + 1)

end A220968

/-! ## A220968.P13857418758110692343

`lt[A007814(A030229(n+1)), 1]+1`
-/

namespace A220968.P13857418758110692343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A030229 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A220968.P13857418758110692343

namespace A220968

/-- `lt[A007814(A030229(n+1)), 1]+1` -/
def P13857418758110692343.Spec : Prop :=
  ∀ n, (P13857418758110692343.a n : ℤ) = A220968 (n + 1)

end A220968

/-! ## A220968.P9460650857367100527

`record[(n+1)*A309873(eq[1, A008683(n+1)]+1)]`
-/

namespace A220968.P9460650857367100527
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A309873 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220968.P9460650857367100527

namespace A220968

/-- `record[(n+1)*A309873(eq[1, A008683(n+1)]+1)]` -/
def P9460650857367100527.Spec : Prop :=
  ∀ n, P9460650857367100527.a n = A220968 (n + 1)

end A220968

/-!
# A220969: Positions in A030229 where even terms occur.

The programs for A220969, the canonical program `A220969.P11847562179664675749` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220969 has offset 1).

The definition of A220969 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5020 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A220969.P11847562179664675749

`comp[A220968(n+1)-1]+1`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A220969

/-- `comp[A220968(n+1)-1]+1` -/
def P11847562179664675749.Spec : Prop :=
  ∀ n, (P11847562179664675749.a n : ℤ) = A220969 (n + 1)

theorem P11847562179664675749.correct : P11847562179664675749.Spec := by
  intro n
  simp only [A220969, Nat.add_sub_cancel]

end A220969

/-! ## A220969.P11644971863501426741

`eq[0, A030229(1+n)%2]+1`
-/

namespace A220969.P11644971863501426741
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030229 (1 + n)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A220969.P11644971863501426741

namespace A220969

/-- `eq[0, A030229(1+n)%2]+1` -/
def P11644971863501426741.Spec : Prop :=
  ∀ n, (P11644971863501426741.a n : ℤ) = A220969 (n + 1)

end A220969

/-! ## A220969.P15735587443670442762

`lt[A030229(n+1)%2, 1]+1`
-/

namespace A220969.P15735587443670442762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030229 (n + 1)) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A220969.P15735587443670442762

namespace A220969

/-- `lt[A030229(n+1)%2, 1]+1` -/
def P15735587443670442762.Spec : Prop :=
  ∀ n, (P15735587443670442762.a n : ℤ) = A220969 (n + 1)

end A220969

/-! ## A220969.P2982306649859823835

`eq[2, gcd(2, A077448(1+n))]+1`
-/

namespace A220969.P2982306649859823835
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A077448 (1 + n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A220969.P2982306649859823835

namespace A220969

/-- `eq[2, gcd(2, A077448(1+n))]+1` -/
def P2982306649859823835.Spec : Prop :=
  ∀ n, (P2982306649859823835.a n : ℤ) = A220969 (n + 1)

end A220969

/-! ## A220969.P458485222496378654

`eq[1, A055396(A030229(n+1))]+1`
-/

namespace A220969.P458485222496378654
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A030229 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A220969.P458485222496378654

namespace A220969

/-- `eq[1, A055396(A030229(n+1))]+1` -/
def P458485222496378654.Spec : Prop :=
  ∀ n, (P458485222496378654.a n : ℤ) = A220969 (n + 1)

end A220969

/-! ## A220969.P10134230994202125171

`eq[1, A260452(A030229(A028310(n)))]`
-/

namespace A220969.P10134230994202125171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260452 (A030229 (A028310 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A220969.P10134230994202125171

namespace A220969

/-- `eq[1, A260452(A030229(A028310(n)))]` -/
def P10134230994202125171.Spec : Prop :=
  ∀ n, (P10134230994202125171.a n : ℤ) = A220969 (n + 1)

end A220969

/-! ## A220969.P1250696427924098152

`lt[A271019(A030229(n+1)-1), n-1]+1`
-/

namespace A220969.P1250696427924098152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271019 (A030229 (n + 1) - 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A220969.P1250696427924098152

namespace A220969

/-- `lt[A271019(A030229(n+1)-1), n-1]+1` -/
def P1250696427924098152.Spec : Prop :=
  ∀ n, (P1250696427924098152.a n : ℤ) = A220969 (n + 1)

end A220969

/-!
# A220970: Equals one maps: number of n X n binary arrays indicating the locations of corresponding elements equal to exactly one of their king-move neighbors in a random 0..1 n X n array.

The programs for A220970, there is no canonical definition to state claims against.
-/

/-! ## A220970.P9968024224253679666

`A220977(∑[4*n]+1)`
-/

namespace A220970.P9968024224253679666
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220977 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A220970.P9968024224253679666

/-! ## A220970.P12694288772007010809

`record[A220977(A330613(n+1))]`
-/

namespace A220970.P12694288772007010809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220977 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220970.P12694288772007010809

/-!
# A220971: Equals one maps: number of n X 2 binary arrays indicating the locations of corresponding elements equal to exactly one of their king-move neighbors in a random 0..1 n X 2 array.

The programs for A220971, the canonical program `A220971.P6636709449581005491` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220971 has offset 1).

The definition of A220971 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 247 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A220971.P6636709449581005491

`ogf((2-6x+9x^2-11x^3+6x^4-2x^5-15x^6+21x^7-14x^8+8x^9)/(1-4x+4x^2-3x^3+5x^4+3x^5-6x^6+8x^7))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220971

/-- `ogf((2-6x+9x^2-11x^3+6x^4-2x^5-15x^6+21x^7-14x^8+8x^9)/(1-4x+4x^2-3x^3+5x^4+3x^5-6x^6+8x^7))` -/
def P6636709449581005491.Spec : Prop :=
  ∀ n, P6636709449581005491.a n = A220971 (n + 1)

theorem P6636709449581005491.correct : P6636709449581005491.Spec := by
  intro n
  simp only [A220971, Nat.add_sub_cancel]

end A220971

/-! ## A220971.P9425667427776914424

`A220977(∑[n+1]+2)`
-/

namespace A220971.P9425667427776914424
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220977 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A220971.P9425667427776914424

namespace A220971

/-- `A220977(∑[n+1]+2)` -/
def P9425667427776914424.Spec : Prop :=
  ∀ n, P9425667427776914424.a n = A220971 (n + 1)

end A220971

/-!
# A220972: Equals one maps: number of nX3 binary arrays indicating the locations of corresponding elements equal to exactly one of their king-move neighbors in a random 0..1 nX3 array.

The programs for A220972, there is no canonical definition to state claims against.
-/

/-! ## A220972.P15753523187685455190

`A220977(∑[n+2]+4)`
-/

namespace A220972.P15753523187685455190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220977 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A220972.P15753523187685455190

/-! ## A220972.P3947236814234760543

`record[A220977(n+4)/A079641(n+1)]`
-/

namespace A220972.P3947236814234760543
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220977 (n + 4) : ℚ) / (A079641 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220972.P3947236814234760543

/-! ## A220972.P8170288314740004941

`record[A220977(n+4)/A356013(n+1)]`
-/

namespace A220972.P8170288314740004941
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220977 (n + 4) : ℚ) / (A356013 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220972.P8170288314740004941

/-!
# A220973: Equals one maps: number of nX4 binary arrays indicating the locations of corresponding elements equal to exactly one of their king-move neighbors in a random 0..1 nX4 array.

The programs for A220973, there is no canonical definition to state claims against.
-/

/-! ## A220973.P4070463986656968935

`A220977(∑[n+3]+7)`
-/

namespace A220973.P4070463986656968935
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220977 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A220973.P4070463986656968935

/-!
# A220974: Equals one maps: number of nX5 binary arrays indicating the locations of corresponding elements equal to exactly one of their king-move neighbors in a random 0..1 nX5 array.

The programs for A220974, there is no canonical definition to state claims against.
-/

/-! ## A220974.P15692460911259130469

`A220977(A374005(n+1))`
-/

namespace A220974.P15692460911259130469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220977 (A374005 (n + 1)).toNat

end

end A220974.P15692460911259130469

/-!
# A220975: Equals one maps: number of nX6 binary arrays indicating the locations of corresponding elements equal to exactly one of their king-move neighbors in a random 0..1 nX6 array.

The programs for A220975, there is no canonical definition to state claims against.
-/

/-! ## A220975.P2611046709030876877

`A220977(A374007(n+1))`
-/

namespace A220975.P2611046709030876877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220977 (A374007 (n + 1)).toNat

end

end A220975.P2611046709030876877

/-!
# A220976: Equals one maps: number of nX7 binary arrays indicating the locations of corresponding elements equal to exactly one of their king-move neighbors in a random 0..1 nX7 array.

The programs for A220976, there is no canonical definition to state claims against.
-/

/-! ## A220976.P7933055710507193269

`A220977(C(n+7, 2)+7)`
-/

namespace A220976.P7933055710507193269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220977 (Nat.choose (n + 7) 2 + 7)

end

end A220976.P7933055710507193269

/-!
# A220978: a(n) = 3^(2*n+1) - 3^(n+1) + 1: The left Aurifeuillian factor of 3^(6*n+3) + 1.

The programs for A220978, the canonical program `A220978.P18190316241425378078` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220978 has offset 0).

The definition of A220978 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3^(2*n+1)-3^(n+1)+1` (program `A220978.P18190316241425378078`, by `A220978.P18190316241425378078.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A220978.P13617022344356280617

`ogf((1+6x+9x^2)/(1-13x+39x^2-27x^3))`
-/

namespace A220978.P13617022344356280617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, 9] [1, -13, 39, -27] n

end

end A220978.P13617022344356280617

namespace A220978

/-- `ogf((1+6x+9x^2)/(1-13x+39x^2-27x^3))` -/
def P13617022344356280617.Spec : Prop :=
  ∀ n, P13617022344356280617.a n = A220978 n

/-- Found by the tactic `generating_function`. -/
theorem P13617022344356280617.correct : P13617022344356280617.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A220978, Nat.add_sub_cancel, A220978.P13617022344356280617.a, A220978.P18190316241425378078.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A220978

/-! ## A220978.P18190316241425378078

`3^(2*n+1)-3^(n+1)+1`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220978

/-- `3^(2*n+1)-3^(n+1)+1` -/
def P18190316241425378078.Spec : Prop :=
  ∀ n, P18190316241425378078.a n = A220978 n

theorem P18190316241425378078.correct : P18190316241425378078.Spec := by
  intro n
  simp only [A220978]

end A220978

/-! ## A220978.P76787380669956905

`13*a(n-1)-39*a(n-2)+27*a(n-3)` with `a(0)=1, a(1)=19, a(2)=217`
-/

namespace A220978.P76787380669956905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 19, 217] fun n a =>
  13 * a (n - 1) - 39 * a (n - 2) + 27 * a (n - 3)

end

end A220978.P76787380669956905

namespace A220978

/-- `13*a(n-1)-39*a(n-2)+27*a(n-3)` -/
def P76787380669956905.Spec : Prop :=
  ∀ n, P76787380669956905.a n = A220978 n

/-- Found by the tactic `recursion_induction`. -/
theorem P76787380669956905.correct : P76787380669956905.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A220978, Nat.add_sub_cancel, A220978.P76787380669956905.a, A220978.P18190316241425378078.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A220978, Nat.add_sub_cancel, A220978.P76787380669956905.a, A220978.P18190316241425378078.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A220978

/-! ## A220978.P5637838191110898380

`6*C(3^n, 2)+1`
-/

namespace A220978.P5637838191110898380
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * Nat.choose (3 ^ n) 2 + 1

end

end A220978.P5637838191110898380

namespace A220978

/-- `6*C(3^n, 2)+1` -/
def P5637838191110898380.Spec : Prop :=
  ∀ n, (P5637838191110898380.a n : ℤ) = A220978 n

/-- Found by the tactic `unfold_references`. -/
theorem P5637838191110898380.correct : P5637838191110898380.Spec := by
  intro n
  simp only [A220978, Nat.add_sub_cancel, A220978.P5637838191110898380.a, A220978.P18190316241425378078.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A220978

/-! ## A220978.P14265813356662883433

`or(1, 3*A059410(n))`
-/

namespace A220978.P14265813356662883433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (3 * A059410 n)

end

end A220978.P14265813356662883433

namespace A220978

/-- `or(1, 3*A059410(n))` -/
def P14265813356662883433.Spec : Prop :=
  ∀ n, P14265813356662883433.a n = A220978 n

end A220978

/-! ## A220978.P6607983195550181259

`or(1, 6*A026121(n))`
-/

namespace A220978.P6607983195550181259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (6 * A026121 n)

end

end A220978.P6607983195550181259

namespace A220978

/-- `or(1, 6*A026121(n))` -/
def P6607983195550181259.Spec : Prop :=
  ∀ n, P6607983195550181259.a n = A220978 n

end A220978

/-! ## A220978.P8559351591344402327

`∑[A025192(n)*A036543(n)]`
-/

namespace A220978.P8559351591344402327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025192 n * A036543 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220978.P8559351591344402327

namespace A220978

/-- `∑[A025192(n)*A036543(n)]` -/
def P8559351591344402327.Spec : Prop :=
  ∀ n, P8559351591344402327.a n = A220978 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8559351591344402327.correct : P8559351591344402327.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220978] [A220978.P8559351591344402327.f1, A220978.P8559351591344402327.a, A220978.P18190316241425378078.a] [A025192, A025192.P8781029619259186440.a, A036543, A036543.P5163786072325499439.a]

end A220978

/-! ## A220978.P2978566541543465717

`∑[lcm(A036543(n), A099856(n))]`
-/

namespace A220978.P2978566541543465717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A036543 n) (A099856 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220978.P2978566541543465717

namespace A220978

/-- `∑[lcm(A036543(n), A099856(n))]` -/
def P2978566541543465717.Spec : Prop :=
  ∀ n, (P2978566541543465717.a n : ℤ) = A220978 n

end A220978

/-! ## A220978.P1793258532830668499

`∑[∑[A052156(n)]*A036543(n)]`
-/

namespace A220978.P1793258532830668499
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052156 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * A036543 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220978.P1793258532830668499

namespace A220978

/-- `∑[∑[A052156(n)]*A036543(n)]` -/
def P1793258532830668499.Spec : Prop :=
  ∀ n, P1793258532830668499.a n = A220978 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1793258532830668499.correct : P1793258532830668499.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220978] [A220978.P1793258532830668499.f2, A220978.P1793258532830668499.f1, A220978.P1793258532830668499.a, A220978.P18190316241425378078.a] [A036543, A036543.P5163786072325499439.a, A052156, A052156.P6548149786995819042.a]

end A220978

/-! ## A220978.P7296806446360306021

`∑[∑[A083583(n)]*A025192(n)]`
-/

namespace A220978.P7296806446360306021
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083583 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * A025192 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220978.P7296806446360306021

namespace A220978

/-- `∑[∑[A083583(n)]*A025192(n)]` -/
def P7296806446360306021.Spec : Prop :=
  ∀ n, P7296806446360306021.a n = A220978 n

end A220978

/-! ## A220978.P3676477240244895551

`∑[Δ[A094388(n)]*A036543(n)]`
-/

namespace A220978.P3676477240244895551
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094388 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) * A036543 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220978.P3676477240244895551

namespace A220978

/-- `∑[Δ[A094388(n)]*A036543(n)]` -/
def P3676477240244895551.Spec : Prop :=
  ∀ n, P3676477240244895551.a n = A220978 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3676477240244895551.correct : P3676477240244895551.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220978] [A220978.P3676477240244895551.f2, A220978.P3676477240244895551.f1, A220978.P3676477240244895551.a, A220978.P18190316241425378078.a] [A036543, A036543.P5163786072325499439.a, A094388, A094388.P16914362371361978954.a]

end A220978

/-! ## A220978.P1203601362800194922

`∑[record[A060647(n)*A166450(n+1)]]`
-/

namespace A220978.P1203601362800194922
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060647 n * A166450 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220978.P1203601362800194922

namespace A220978

/-- `∑[record[A060647(n)*A166450(n+1)]]` -/
def P1203601362800194922.Spec : Prop :=
  ∀ n, P1203601362800194922.a n = A220978 n

end A220978

/-!
# A220989: a(n) = 12^(2n+1) - 6 * 12^n + 1: the left Aurifeuillian factor of 12^(6n+3) + 1.

The programs for A220989, the canonical program `A220989.P10153091279346946888` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220989 has offset 0).

The definition of A220989 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `12^(2*n+1)-6*12^n+1` (program `A220989.P10153091279346946888`, by `A220989.P10153091279346946888.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A220989.P10153091279346946888

`12^(2*n+1)-6*12^n+1`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220989

/-- `12^(2*n+1)-6*12^n+1` -/
def P10153091279346946888.Spec : Prop :=
  ∀ n, P10153091279346946888.a n = A220989 n

theorem P10153091279346946888.correct : P10153091279346946888.Spec := by
  intro n
  simp only [A220989]

end A220989

/-! ## A220989.P16426707745126725971

`round((2-A024140(n+1))²/12)`
-/

namespace A220989.P16426707745126725971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((2 - A024140 (n + 1)) ^ 2 : ℚ) / 12)

end

end A220989.P16426707745126725971

namespace A220989

/-- `round((2-A024140(n+1))²/12)` -/
def P16426707745126725971.Spec : Prop :=
  ∀ n, P16426707745126725971.a n = A220989 n

end A220989

/-!
# A220990: a(n) = 12^(2n+1) + 6 * 12^n + 1: the right Aurifeuillian factor of 12^(6n+3) + 1.

The programs for A220990, the canonical program `A220990.P18286990041294985911` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220990 has offset 0).

The definition of A220990 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `12^(2*n+1)+6*12^n+1` (program `A220990.P18286990041294985911`, by `A220990.P18286990041294985911.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A220990.P18286990041294985911

`12^(2*n+1)+6*12^n+1`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220990

/-- `12^(2*n+1)+6*12^n+1` -/
def P18286990041294985911.Spec : Prop :=
  ∀ n, (P18286990041294985911.a n : ℤ) = A220990 n

theorem P18286990041294985911.correct : P18286990041294985911.Spec := by
  intro n
  simp only [A220990]

end A220990

/-!
# A220991: Majority value maps: number of nX4 binary arrays indicating the locations of corresponding elements equal to at least half of their horizontal, diagonal and antidiagonal neighbors in a random 0..3 nX4 array.

The programs for A220991, there is no canonical definition to state claims against.
-/

/-! ## A220991.P10120857297831508316

`A220993(A141214(n+1))`
-/

namespace A220991.P10120857297831508316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220993 (A141214 (n + 1)).toNat

end

end A220991.P10120857297831508316

/-!
# A220992: Majority value maps: number of nX5 binary arrays indicating the locations of corresponding elements equal to at least half of their horizontal, diagonal and antidiagonal neighbors in a random 0..3 nX5 array.

The programs for A220992, there is no canonical definition to state claims against.
-/

/-! ## A220992.P4037594466330204568

`A220993(Δ[A264443(n)])`
-/

namespace A220992.P4037594466330204568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220993 (f1 (n + 1) - f1 n).toNat

end

end A220992.P4037594466330204568

/-!
# A220993: T(n,k)=Majority value maps: number of nXk binary arrays indicating the locations of corresponding elements equal to at least half of their horizontal, diagonal and antidiagonal neighbors in a random 0..3 nXk array.

The programs for A220993, there is no canonical definition to state claims against.
-/

/-! ## A220993.P2792070672768978625

`A220922(n+1)+A080224(A316261(3*(n+1)))`
-/

namespace A220993.P2792070672768978625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220922 (n + 1) + A080224 (A316261 (3 * (n + 1))).toNat

end

end A220993.P2792070672768978625

/-! ## A220993.P2492177173051182718

`A220922(n+1)+A002262(A083961(n+1))`
-/

namespace A220993.P2492177173051182718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220922 (n + 1) + A002262 (A083961 (n + 1)).toNat

end

end A220993.P2492177173051182718

/-! ## A220993.P4886203154710684453

`A347635(A001987(n+1))+A220922(n+1)`
-/

namespace A220993.P4886203154710684453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347635 (A001987 (n + 1)).toNat + A220922 (n + 1)

end

end A220993.P4886203154710684453

/-! ## A220993.P15305594920732234752

`xor(A220922(n+1), A343380(A090452(n+1)))`
-/

namespace A220993.P15305594920732234752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A220922 (n + 1)) (A343380 (A090452 (n + 1)).toNat)

end

end A220993.P15305594920732234752

/-! ## A220993.P2126020812405227600

`xor(A055010(A185037(2*n+3)), A220922(n+1))`
-/

namespace A220993.P2126020812405227600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A055010 (A185037 (2 * n + 3)).toNat) (A220922 (n + 1))

end

end A220993.P2126020812405227600

/-!
# A220994: Majority value maps: number of 2Xn binary arrays indicating the locations of corresponding elements equal to at least half of their horizontal, diagonal and antidiagonal neighbors in a random 0..3 2Xn array.

The programs for A220994, there is no canonical definition to state claims against.
-/

/-! ## A220994.P14686230069308110172

`A220993(∑[n+1]+2)`
-/

namespace A220994.P14686230069308110172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220993 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A220994.P14686230069308110172

/-! ## A220994.P2313604812511324251

`record[ratio[A220993(A080036(n))]]`
-/

namespace A220994.P2313604812511324251
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220993 (A080036 n).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220994.P2313604812511324251

/-! ## A220994.P7704629552213645934

`record[A220993(n+1)/A036073(n)]`
-/

namespace A220994.P7704629552213645934
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220993 (n + 1) : ℚ) / (A036073 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220994.P7704629552213645934

/-! ## A220994.P10303114327576001121

`record[A220993(n+3)/A171567(n)]`
-/

namespace A220994.P10303114327576001121
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220993 (n + 3) : ℚ) / (A171567 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220994.P10303114327576001121

/-! ## A220994.P12830697483539676366

`record[gcd(A097230(n), A220993(n+1))]`
-/

namespace A220994.P12830697483539676366
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A097230 n) (A220993 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220994.P12830697483539676366

/-!
# A220995: Majority value maps: number of 3 X n binary arrays indicating the locations of corresponding elements equal to at least half of their horizontal, diagonal and antidiagonal neighbors in a random 0..3 3 X n array.

The programs for A220995, there is no canonical definition to state claims against.
-/

/-! ## A220995.P171293368344646234

`A220993(∑[n+2]+4)`
-/

namespace A220995.P171293368344646234
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220993 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A220995.P171293368344646234

/-! ## A220995.P16766383918888764970

`record[gcd(A028305(n), A220993(n+5))]`
-/

namespace A220995.P16766383918888764970
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A028305 n) (A220993 (n + 5))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220995.P16766383918888764970

/-!
# A220996: Majority value maps: number of 4Xn binary arrays indicating the locations of corresponding elements equal to at least half of their horizontal, diagonal and antidiagonal neighbors in a random 0..3 4Xn array.

The programs for A220996, there is no canonical definition to state claims against.
-/

/-! ## A220996.P5190921144787366740

`A220993(∑[n+3]+7)`
-/

namespace A220996.P5190921144787366740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220993 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A220996.P5190921144787366740

/-!
# A220997: Number of n X 2 arrays of occupancy after each element stays put or moves to some horizontal or vertical neighbor.

The programs for A220997, the canonical program `A220997.P1255512150224432836` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220997 has offset 1).

The definition of A220997 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A220997.P1255512150224432836

`ogf((3-2x-2x^2)/(1-11x+11x^2+12x^3+2x^4))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220997

/-- `ogf((3-2x-2x^2)/(1-11x+11x^2+12x^3+2x^4))` -/
def P1255512150224432836.Spec : Prop :=
  ∀ n, P1255512150224432836.a n = A220997 (n + 1)

theorem P1255512150224432836.correct : P1255512150224432836.Spec := by
  intro n
  simp only [A220997, Nat.add_sub_cancel]

end A220997

/-! ## A220997.P7924831867209312455

`A221001(∑[n+1]+2)`
-/

namespace A220997.P7924831867209312455
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221001 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A220997.P7924831867209312455

namespace A220997

/-- `A221001(∑[n+1]+2)` -/
def P7924831867209312455.Spec : Prop :=
  ∀ n, P7924831867209312455.a n = A220997 (n + 1)

end A220997

/-! ## A220997.P3294185888706349943

`record[A221001(A114091(n+1)+1)]`
-/

namespace A220997.P3294185888706349943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221001 (A114091 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220997.P3294185888706349943

namespace A220997

/-- `record[A221001(A114091(n+1)+1)]` -/
def P3294185888706349943.Spec : Prop :=
  ∀ n, P3294185888706349943.a n = A220997 (n + 1)

end A220997

/-! ## A220997.P17833413524096652834

`record[A221001(A166017(n+1)+1)]`
-/

namespace A220997.P17833413524096652834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221001 (A166017 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220997.P17833413524096652834

namespace A220997

/-- `record[A221001(A166017(n+1)+1)]` -/
def P17833413524096652834.Spec : Prop :=
  ∀ n, P17833413524096652834.a n = A220997 (n + 1)

end A220997

/-! ## A220997.P11453133055731703745

`record[A221001(A286235(n+1)+1)]`
-/

namespace A220997.P11453133055731703745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221001 (A286235 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220997.P11453133055731703745

namespace A220997

/-- `record[A221001(A286235(n+1)+1)]` -/
def P11453133055731703745.Spec : Prop :=
  ∀ n, P11453133055731703745.a n = A220997 (n + 1)

end A220997

/-!
# A220998: Number of nX3 arrays of occupancy after each element stays put or moves to some horizontal or vertical neighbor.

The programs for A220998, there is no canonical definition to state claims against.
-/

/-! ## A220998.P11509575705743310868

`A221001(∑[n+2]+4)`
-/

namespace A220998.P11509575705743310868
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221001 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A220998.P11509575705743310868

/-! ## A220998.P2982947735960564835

`record[gcd(A103328(n), A221001(n+4))]`
-/

namespace A220998.P2982947735960564835
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A103328 n) (A221001 (n + 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220998.P2982947735960564835

/-! ## A220998.P16001148751514335559

`∑{e}[2^(n+1), A221001(A167614(#))]`
-/

namespace A220998.P16001148751514335559
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A221001 (A167614 (Nat.factorization (f1 n) p)).toNat

end

end A220998.P16001148751514335559

/-! ## A220998.P5682020586039586306

`record[root(A221001(n+4), A125172(n+1))]`
-/

namespace A220998.P5682020586039586306
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A221001 (n + 4) : ℝ) ^ (1 / (A125172 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220998.P5682020586039586306

/-! ## A220998.P11580842031489864566

`record[root(A221001(n+4), A221035(n+1))]`
-/

namespace A220998.P11580842031489864566
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A221001 (n + 4) : ℝ) ^ (1 / (A221035 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220998.P11580842031489864566

/-!
# A220999: Number of n X 4 arrays of occupancy after each element stays put or moves to some horizontal or vertical neighbor.

The programs for A220999, there is no canonical definition to state claims against.
-/

/-! ## A220999.P17115412761135097555

`A221001(∑[n+3]+7)`
-/

namespace A220999.P17115412761135097555
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221001 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A220999.P17115412761135097555

