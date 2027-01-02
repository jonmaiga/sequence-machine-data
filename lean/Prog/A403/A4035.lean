import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C002
import Seq.B000.C004
import Seq.B000.C007
import Seq.B000.C018
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C033
import Seq.B000.C040
import Seq.B000.C048
import Seq.B000.C049
import Seq.B001.C001
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C013
import Seq.B001.C014
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C006
import Seq.B004.C000
import Seq.B005.C000
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C002
import Seq.B007.C000
import Seq.B008.C000
import Seq.B009.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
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
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A403505: Numbers k such that k^2 = u^2 + b^3 for some integers u >= 0 and b >= 1.

The programs for A403505, there is no canonical definition to state claims against.
-/

/-! ## A403505.P17578473119719662634

`∪[A070745(n+1), A121741(n+1)]`
-/

namespace A403505.P17578473119719662634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070745 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121741 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A403505.P17578473119719662634

/-! ## A403505.P17607287250610970264

`∪[A070745(n+1), A162651(n+1)]`
-/

namespace A403505.P17607287250610970264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070745 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162651 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A403505.P17607287250610970264

/-!
# A403516: Number of connected labeled simple graphs on n vertices in which the neighborhood of every vertex induces a connected graph.

The programs for A403516, there is no canonical definition to state claims against.
-/

/-! ## A403516.P14681046378822611736

`∏[∏{e}[n*(n-1)^(2*n+1), #]]`
-/

namespace A403516.P14681046378822611736
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((n : ℤ) - 1) ^ (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A403516.P14681046378822611736

/-!
# A403519: Number of connected unlabeled simple graphs on n vertices such that, for every vertex, its neighbors form a connected graph.

The programs for A403519, there is no canonical definition to state claims against.
-/

/-! ## A403519.P10998370066449149095

`Δ[A229169(a(n-1))]` with `a(0)=1`
-/

namespace A403519.P10998370066449149095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A229169 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A403519.P10998370066449149095

/-! ## A403519.P16716486601544907913

`A122639(A291518(n))`
-/

namespace A403519.P16716486601544907913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122639 (A291518 n).toNat

end

end A403519.P16716486601544907913

/-! ## A403519.P15594003884366592999

`A127217(A257666(n+1))`
-/

namespace A403519.P15594003884366592999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127217 (A257666 (n + 1)).toNat

end

end A403519.P15594003884366592999

/-!
# A403522: Sprague-Grundy value of a Pyranim game starting with a full pyramid on n tiers.

The programs for A403522, there is no canonical definition to state claims against.
-/

/-! ## A403522.P561856081751367759

`A287732(2^n)`
-/

namespace A403522.P561856081751367759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287732 (2 ^ n)

end

end A403522.P561856081751367759

/-! ## A403522.P12363378444040941864

`1-A126595(∑[n])`
-/

namespace A403522.P12363378444040941864
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A126595 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A403522.P12363378444040941864

/-! ## A403522.P13785849698631084337

`A287729(2^n+1)`
-/

namespace A403522.P13785849698631084337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287729 (2 ^ n + 1)

end

end A403522.P13785849698631084337

/-! ## A403522.P8153485845386619872

`A287823(2^n+1)`
-/

namespace A403522.P8153485845386619872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287823 (2 ^ n + 1)

end

end A403522.P8153485845386619872

/-! ## A403522.P12765725415539841837

`n-A364213(2^n)`
-/

namespace A403522.P12765725415539841837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A364213 (2 ^ n)

end

end A403522.P12765725415539841837

/-!
# A403523: Number of connected unlabeled block graphs on 2n vertices in which every vertex has odd degree.

The programs for A403523, there is no canonical definition to state claims against.
-/

/-! ## A403523.P13816784868898989193

`A306676(A236572(n))`
-/

namespace A403523.P13816784868898989193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306676 (A236572 n).toNat

end

end A403523.P13816784868898989193

/-!
# A403529: a(n) is the least number such that x has maximum order modulo n if and only if x has maximum order modulo a(n).

The programs for A403529, there is no canonical definition to state claims against.
-/

/-! ## A403529.P2496162242578846928

`(n+1)/A102547(A228572(A193636(n)))`
-/

namespace A403529.P2496162242578846928
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A102547 (A228572 (A193636 n).toNat).toNat : ℚ)

end

end A403529.P2496162242578846928

/-!
# A403530: Number of connected unlabeled planar geodetic graphs on n vertices.

The programs for A403530, there is no canonical definition to state claims against.
-/

/-! ## A403530.P14073741706561624615

`A140437(A004797(n+1))`
-/

namespace A403530.P14073741706561624615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140437 (A004797 (n + 1)).toNat

end

end A403530.P14073741706561624615

/-!
# A403531: Number of connected labeled planar geodetic graphs on n vertices.

The programs for A403531, there is no canonical definition to state claims against.
-/

/-! ## A403531.P17321697238762071188

`A131937(A029759(n))`
-/

namespace A403531.P17321697238762071188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131937 (A029759 n).toNat

end

end A403531.P17321697238762071188

/-!
# A403537: Level 15 analog of Domb numbers.

The programs for A403537, there is no canonical definition to state claims against.
-/

/-! ## A403537.P2090520767420680806

`A256388(∑[n!])`
-/

namespace A403537.P2090520767420680806
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256388 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A403537.P2090520767420680806

/-!
# A403538: Array read by falling antidiagonals: T(n,k) = [x^n] ((1 - x)^k - k^2*x)^(-1/k) for n >= 0, k >= 1.

The programs for A403538, there is no canonical definition to state claims against.
-/

/-! ## A403538.P3813205470398428857

`A114214(A319511(n))`
-/

namespace A403538.P3813205470398428857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114214 (A319511 n).toNat

end

end A403538.P3813205470398428857

/-!
# A403539: Number of key comparisons to sort all n! permutations of n elements by Sedgewick's dual-pivot quicksort.

The programs for A403539, there is no canonical definition to state claims against.
-/

/-! ## A403539.P16672039129071654784

`A109054(A073155(n))`
-/

namespace A403539.P16672039129071654784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109054 (A073155 n).toNat

end

end A403539.P16672039129071654784

/-!
# A403555: Number of binary relations on an n-element set at distance exactly 2 from the nearest symmetric relation, where distance is the number of ordered pairs in the symmetric difference.

The programs for A403555, the canonical program `A403555.P6479302400219041146` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403555 has offset 0).

The definition of A403555 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403555.P3999301802043760052

`C(C(n, 2), 2)*2^(n*(n+1)/2)`
-/

namespace A403555.P3999301802043760052
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Nat.choose (Nat.choose n 2) 2 : ℝ) * (2 : ℝ) ^ ((n * (n + 1) : ℚ) / 2 : ℝ)

end

end A403555.P3999301802043760052

namespace A403555

/-- `C(C(n, 2), 2)*2^(n*(n+1)/2)` -/
def P3999301802043760052.Spec : Prop :=
  ∀ n, P3999301802043760052.a n = (A403555 n : ℝ)

end A403555

/-! ## A403555.P6479302400219041146

`3*C(n+1, 4)*A006125(n+1)`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A403555

/-- `3*C(n+1, 4)*A006125(n+1)` -/
def P6479302400219041146.Spec : Prop :=
  ∀ n, P6479302400219041146.a n = A403555 n

theorem P6479302400219041146.correct : P6479302400219041146.Spec := by
  intro n
  simp only [A403555]

end A403555

/-!
# A403563: Number of numbers k in [1..n] such that gcd(n,k) is semiprime.

The programs for A403563, the canonical program `A403563.P13722481521047317585` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403563 has offset 1).

The definition of A403563 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A403563.P11051261088742718092

`A086971(n+1)+A403564(n+1)`
-/

namespace A403563.P11051261088742718092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086971 (n + 1) + A403564 (n + 1)

end

end A403563.P11051261088742718092

namespace A403563

/-- `A086971(n+1)+A403564(n+1)` -/
def P11051261088742718092.Spec : Prop :=
  ∀ n, P11051261088742718092.a n = A403563 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11051261088742718092.correct : P11051261088742718092.Spec := by
  sequence_tactic Tactics.unfold_references [A403563] [A403563.P11051261088742718092.a, A403563.P13722481521047317585.f1, A403563.P13722481521047317585.a] [A000010, A000010.P4673923239450215316.a, A064911, A064911.P2167668198483743961.a, A086971, A086971.P8267424955413097261.a, A403564, A403564.P7420353231072546740.a, A003557, A003557.P6364735403900941810.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A032742, A032742.P14489579072839730134.a, A056170, A056170.P910878729848546389.a, A079275, A079275.P13384608062085188173.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A056169, A056169.P17430176249366647977.a, A055231, A055231.P8962300905713718501.a] {features := ["choose"]}

end A403563

/-! ## A403563.P13722481521047317585

`∑{d}[n+1, A000010(#)*A064911((n+1)/#)]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A403563

/-- `∑{d}[n+1, A000010(#)*A064911((n+1)/#)]` -/
def P13722481521047317585.Spec : Prop :=
  ∀ n, P13722481521047317585.a n = A403563 (n + 1)

theorem P13722481521047317585.correct : P13722481521047317585.Spec := by
  intro n
  simp only [A403563, Nat.add_sub_cancel]

end A403563

/-! ## A403563.P10543688390326797218

`∑{d}[n+1, A008683(#)*A403591((n+1)/#)]`
-/

namespace A403563.P10543688390326797218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A403591 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A403563.P10543688390326797218

namespace A403563

/-- `∑{d}[n+1, A008683(#)*A403591((n+1)/#)]` -/
def P10543688390326797218.Spec : Prop :=
  ∀ n, P10543688390326797218.a n = A403563 (n + 1)

end A403563

/-! ## A403563.P17740213884007568203

`A178489(A106708(n+1))`
-/

namespace A403563.P17740213884007568203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178489 (A106708 (n + 1)).toNat

end

end A403563.P17740213884007568203

namespace A403563

/-- `A178489(A106708(n+1))` -/
def P17740213884007568203.Spec : Prop :=
  ∀ n, P17740213884007568203.a n = A403563 (n + 1)

end A403563

/-! ## A403563.P9090367023773392814

`A360670(A068795(n+1))`
-/

namespace A403563.P9090367023773392814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360670 (A068795 (n + 1)).toNat

end

end A403563.P9090367023773392814

namespace A403563

/-- `A360670(A068795(n+1))` -/
def P9090367023773392814.Spec : Prop :=
  ∀ n, P9090367023773392814.a n = A403563 (n + 1)

end A403563

/-!
# A403564: Number of numbers k < n not dividing n such that gcd(n,k) is semiprime.

The programs for A403564, the canonical program `A403564.P7420353231072546740` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403564 has offset 1).

The definition of A403564 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A403563, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A403564.P7420353231072546740

`A403563(n+1)-A086971(n+1)`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A403564

/-- `A403563(n+1)-A086971(n+1)` -/
def P7420353231072546740.Spec : Prop :=
  ∀ n, P7420353231072546740.a n = A403564 (n + 1)

theorem P7420353231072546740.correct : P7420353231072546740.Spec := by
  intro n
  simp only [A403564, Nat.add_sub_cancel]

end A403564

/-! ## A403564.P2801934185644271763

`∑{d}[n+1, A064911(#)*A109606((n+1)/#)]`
-/

namespace A403564.P2801934185644271763
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A064911 d * A109606 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A403564.P2801934185644271763

namespace A403564

/-- `∑{d}[n+1, A064911(#)*A109606((n+1)/#)]` -/
def P2801934185644271763.Spec : Prop :=
  ∀ n, P2801934185644271763.a n = A403564 (n + 1)

end A403564

/-! ## A403564.P14900754460950904249

`A362831(A303278(n+1))`
-/

namespace A403564.P14900754460950904249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362831 (A303278 (n + 1)).toNat

end

end A403564.P14900754460950904249

namespace A403564

/-- `A362831(A303278(n+1))` -/
def P14900754460950904249.Spec : Prop :=
  ∀ n, P14900754460950904249.a n = A403564 (n + 1)

end A403564

/-! ## A403564.P5289940390559234570

`A261717(n+1)%A280688(n+1)`
-/

namespace A403564.P5289940390559234570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A261717 (n + 1)) (A280688 (n + 1))

end

end A403564.P5289940390559234570

namespace A403564

/-- `A261717(n+1)%A280688(n+1)` -/
def P5289940390559234570.Spec : Prop :=
  ∀ n, P5289940390559234570.a n = A403564 (n + 1)

end A403564

/-! ## A403564.P1487945049173302994

`A080555(n)%A280688(n+1)`
-/

namespace A403564.P1487945049173302994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A080555 n) (A280688 (n + 1))

end

end A403564.P1487945049173302994

namespace A403564

/-- `A080555(n)%A280688(n+1)` -/
def P1487945049173302994.Spec : Prop :=
  ∀ n, P1487945049173302994.a n = A403564 (n + 1)

end A403564

/-!
# A403566: Number of monotone Boolean functions of n variables that are incomparable with their duals.

The programs for A403566, there is no canonical definition to state claims against.
-/

/-! ## A403566.P17811796931237999339

`A000372(n)-2*A001206(n+1)+A001206(n)`
-/

namespace A403566.P17811796931237999339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000372 n - 2 * A001206 (n + 1) + A001206 n

end

end A403566.P17811796931237999339

/-!
# A403567: Number of monotone Boolean functions of n variables that are strictly less than their duals.

The programs for A403567, there is no canonical definition to state claims against.
-/

/-! ## A403567.P6137226431203333561

`A001206(n+1)-A001206(n)`
-/

namespace A403567.P6137226431203333561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001206 (n + 1) - A001206 n

end

end A403567.P6137226431203333561

/-! ## A403567.P4464412548100909561

`(A000372(n)-A001206(n)-A403566(n))/2`
-/

namespace A403567.P4464412548100909561
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000372 n - A001206 n - A403566 n : ℚ) / 2

end

end A403567.P4464412548100909561

/-! ## A403567.P4871779155405981430

`Δ[A001206(n)]`
-/

namespace A403567.P4871779155405981430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001206 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A403567.P4871779155405981430

/-!
# A403568: Level 14 analog of Domb numbers.

The programs for A403568, there is no canonical definition to state claims against.
-/

/-! ## A403568.P16827090713446440380

`A063951(A023871(n))`
-/

namespace A403568.P16827090713446440380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063951 (A023871 n).toNat

end

end A403568.P16827090713446440380

/-!
# A403570: Number of nonisomorphic rectangular 3-tuple semigroups of order n.

The programs for A403570, there is no canonical definition to state claims against.
-/

/-! ## A403570.P11416307455648629080

`A365271(A111281(n))`
-/

namespace A403570.P11416307455648629080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365271 (A111281 n).toNat

end

end A403570.P11416307455648629080

/-!
# A403571: Number of nonisomorphic rectangular 4-tuple semigroups of order n.

The programs for A403571, there is no canonical definition to state claims against.
-/

/-! ## A403571.P1607166923828333473

`A241183(2*(n+1)^n)`
-/

namespace A403571.P1607166923828333473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241183 (2 * (n + 1) ^ n)

end

end A403571.P1607166923828333473

/-!
# A403572: Number of nonisomorphic rectangular 5-tuple semigroups of order n.

The programs for A403572, there is no canonical definition to state claims against.
-/

/-! ## A403572.P10762435405507769650

`A211350(A017935(n))`
-/

namespace A403572.P10762435405507769650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211350 (A017935 n).toNat

end

end A403572.P10762435405507769650

/-!
# A403579: Least positive integer m such that for every integer x >= m there are at least n distinct integer averages (p+q)/2 of primes p and q satisfying x/2 < p < q <= x.

The programs for A403579, there is no canonical definition to state claims against.
-/

/-! ## A403579.P10363407625778196867

`A268101(A168379(n+2))`
-/

namespace A403579.P10363407625778196867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268101 (A168379 (n + 2)).toNat

end

end A403579.P10363407625778196867

/-! ## A403579.P14385692372108437170

`A218121(A029837((n+2)²²))`
-/

namespace A403579.P14385692372108437170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218121 (A029837 (((n + 2) ^ 2) ^ 2)).toNat

end

end A403579.P14385692372108437170

/-! ## A403579.P6145567079203770025

`filter[A160095(n+2), A353463(#)]`
-/

namespace A403579.P6145567079203770025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160095 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353463 (f1 j).toNat = 1) n)

end

end A403579.P6145567079203770025

/-!
# A403582: Sum of the numbers k in [1..n] such that gcd(n,k) is semiprime.

The programs for A403582, there is no canonical definition to state claims against.
-/

/-! ## A403582.P12183186389143619792

`A076290(n+1)+A403583(n+1)`
-/

namespace A403582.P12183186389143619792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076290 (n + 1) + A403583 (n + 1)

end

end A403582.P12183186389143619792

/-!
# A403583: Sum of the numbers k < n not dividing n such that gcd(n,k) is semiprime.

The programs for A403583, there is no canonical definition to state claims against.
-/

/-! ## A403583.P9274929325080586581

`A403582(n+1)-A076290(n+1)`
-/

namespace A403583.P9274929325080586581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403582 (n + 1) - A076290 (n + 1)

end

end A403583.P9274929325080586581

/-!
# A403584: Largest prime p such that the supersingular 2-isogeny graph in characteristic p has diameter at most n.

The programs for A403584, there is no canonical definition to state claims against.
-/

/-! ## A403584.P10746438276629330211

`A241985(A099256(n))`
-/

namespace A403584.P10746438276629330211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241985 (A099256 n).toNat

end

end A403584.P10746438276629330211

/-!
# A403587: Number of numbers k in [1..n] such that n/gcd(n,k) is semiprime.

The programs for A403587, there is no canonical definition to state claims against.
-/

/-! ## A403587.P14831208310731779358

`A086971(n+1)+A403589(n+1)`
-/

namespace A403587.P14831208310731779358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086971 (n + 1) + A403589 (n + 1)

end

end A403587.P14831208310731779358

/-! ## A403587.P16868297446140561401

`2*A403590(n+1)/(n+1)`
-/

namespace A403587.P16868297446140561401
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A403590 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A403587.P16868297446140561401

/-! ## A403587.P12558952140862671051

`A359241(A351635(n+1))`
-/

namespace A403587.P12558952140862671051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359241 (A351635 (n + 1)).toNat

end

end A403587.P12558952140862671051

/-!
# A403589: Number of numbers k < n not dividing n such that n/gcd(n,k) is semiprime.

The programs for A403589, there is no canonical definition to state claims against.
-/

/-! ## A403589.P5019533041204179695

`A403587(n+1)-A086971(n+1)`
-/

namespace A403589.P5019533041204179695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403587 (n + 1) - A086971 (n + 1)

end

end A403589.P5019533041204179695

/-! ## A403589.P2242678178928069032

`A363807(A121233(n+1))`
-/

namespace A403589.P2242678178928069032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363807 (A121233 (n + 1)).toNat

end

end A403589.P2242678178928069032

/-!
# A403590: Sum of the numbers k in [1..n] such that n/gcd(n,k) is semiprime.

The programs for A403590, there is no canonical definition to state claims against.
-/

/-! ## A403590.P15632631541076146841

`(n+1)/2*A403587(n+1)`
-/

namespace A403590.P15632631541076146841
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 * (A403587 (n + 1) : ℚ)

end

end A403590.P15632631541076146841

/-! ## A403590.P7688050474338836505

`A403591(n+1)+A403592(n+1)`
-/

namespace A403590.P7688050474338836505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403591 (n + 1) + A403592 (n + 1)

end

end A403590.P7688050474338836505

/-!
# A403591: Sum of the divisors d of n such that n/gcd(n,d) is semiprime.

The programs for A403591, the canonical program `A403591.P8799569918739154913` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403591 has offset 1).

The definition of A403591 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A403591.P698263515717592129

`A403590(n+1)-A403592(n+1)`
-/

namespace A403591.P698263515717592129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403590 (n + 1) - A403592 (n + 1)

end

end A403591.P698263515717592129

namespace A403591

/-- `A403590(n+1)-A403592(n+1)` -/
def P698263515717592129.Spec : Prop :=
  ∀ n, P698263515717592129.a n = A403591 (n + 1)

end A403591

/-! ## A403591.P12105531370908189040

`∑{d}[n+1, A403563(#)]`
-/

namespace A403591.P12105531370908189040
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A403563 d

end

end A403591.P12105531370908189040

namespace A403591

/-- `∑{d}[n+1, A403563(#)]` -/
def P12105531370908189040.Spec : Prop :=
  ∀ n, P12105531370908189040.a n = A403591 (n + 1)

end A403591

/-! ## A403591.P8799569918739154913

`∑{d}[n+1, #*A064911((n+1)/#)]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A403591

/-- `∑{d}[n+1, #*A064911((n+1)/#)]` -/
def P8799569918739154913.Spec : Prop :=
  ∀ n, P8799569918739154913.a n = A403591 (n + 1)

theorem P8799569918739154913.correct : P8799569918739154913.Spec := by
  intro n
  simp only [A403591, Nat.add_sub_cancel]

end A403591

/-! ## A403591.P17837817938398188905

`∑{d}[n+1, A000010(#)*A086971((n+1)/#)]`
-/

namespace A403591.P17837817938398188905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A086971 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A403591.P17837817938398188905

namespace A403591

/-- `∑{d}[n+1, A000010(#)*A086971((n+1)/#)]` -/
def P17837817938398188905.Spec : Prop :=
  ∀ n, P17837817938398188905.a n = A403591 (n + 1)

end A403591

/-! ## A403591.P6609908972567723889

`A080345(A007956(n+1))`
-/

namespace A403591.P6609908972567723889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080345 (A007956 (n + 1)).toNat

end

end A403591.P6609908972567723889

namespace A403591

/-- `A080345(A007956(n+1))` -/
def P6609908972567723889.Spec : Prop :=
  ∀ n, P6609908972567723889.a n = A403591 (n + 1)

end A403591

/-!
# A403592: Sum of the numbers k < n not dividing n such that n/gcd(n,k) is semiprime.

The programs for A403592, there is no canonical definition to state claims against.
-/

/-! ## A403592.P14487777078279793591

`A403590(n+1)-A403591(n+1)`
-/

namespace A403592.P14487777078279793591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403590 (n + 1) - A403591 (n + 1)

end

end A403592.P14487777078279793591

/-!
# A403593: Triangular numbers whose number of divisors is a highly composite number.

The programs for A403593, there is no canonical definition to state claims against.
-/

/-! ## A403593.P3266192863216157870

`eq[A097798(n), A168068(n)]`
-/

namespace A403593.P3266192863216157870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097798 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168068 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403593.P3266192863216157870

/-! ## A403593.P956844880291807420

`eq[A115247(n), A331979(n)]`
-/

namespace A403593.P956844880291807420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115247 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331979 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403593.P956844880291807420

/-! ## A403593.P14512444778190083327

`eq[A168068(n), A282568(n)]`
-/

namespace A403593.P14512444778190083327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168068 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282568 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403593.P14512444778190083327

/-! ## A403593.P14948054349631946224

`eq[A168068(n), A331979(n)]`
-/

namespace A403593.P14948054349631946224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168068 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331979 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403593.P14948054349631946224

/-! ## A403593.P4914306551579576467

`filter[A119663(n+1), A137161(#)]`
-/

namespace A403593.P4914306551579576467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119663 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A137161 (f1 j).toNat = 1) n)

end

end A403593.P4914306551579576467

/-!
# A403597: Distance to travel to n through all smaller integers, 1,2,...,n-1, in the Yellowstone sequence (A098550): a(1)=1, a(n) = a(n-1) + abs(A098551(n)-A098551(n-1)).

The programs for A403597, there is no canonical definition to state claims against.
-/

/-! ## A403597.P984742127982166175

`a(n-1)+abs(A098551(n+1)-A098551(n))` with `a(0)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A403597.P984742127982166175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + |A098551 (n + 1) - A098551 n|

end

end A403597.P984742127982166175

/-!
# A403598: Semiprimes of the form p^2 + q^2 + r^2, where p, q, r are primes.

The programs for A403598, there is no canonical definition to state claims against.
-/

/-! ## A403598.P13267027957735064128

`∩[A001358(n+1), A214514(n+1)]`
-/

namespace A403598.P13267027957735064128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214514 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403598.P13267027957735064128

/-! ## A403598.P8698659130687807446

`filter[A214514(n+1), A064911(#)]`
-/

namespace A403598.P8698659130687807446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214514 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A403598.P8698659130687807446

/-! ## A403598.P13215018853932120252

`filter[A214514(n+1), A280710(#)]`
-/

namespace A403598.P13215018853932120252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214514 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A280710 (f1 j).toNat = 1) n)

end

end A403598.P13215018853932120252

/-! ## A403598.P17519445439587948640

`∩[A006881(n+1), A214514(n+1)]`
-/

namespace A403598.P17519445439587948640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006881 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214514 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403598.P17519445439587948640

/-! ## A403598.P5848059566052075607

`∩[A068993(n+1), A214514(n+1)]`
-/

namespace A403598.P5848059566052075607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068993 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214514 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403598.P5848059566052075607

/-! ## A403598.P13228670586186393489

`∩[A161918(n+1), A214514(n+1)]`
-/

namespace A403598.P13228670586186393489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161918 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214514 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403598.P13228670586186393489

/-! ## A403598.P7728937586416510532

`∩[A176540(n+1), A214514(n+1)]`
-/

namespace A403598.P7728937586416510532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176540 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214514 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403598.P7728937586416510532

/-! ## A403598.P17962090780527221861

`∩[A214514(n+1), A367590(n+1)]`
-/

namespace A403598.P17962090780527221861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214514 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367590 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403598.P17962090780527221861

/-! ## A403598.P14139296965129612245

`∩[A085155(n+1), A214514(n+1)]`
-/

namespace A403598.P14139296965129612245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085155 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214514 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403598.P14139296965129612245

/-! ## A403598.P14142131858411537004

`eq[A183214(n), A211110(n)]`
-/

namespace A403598.P14142131858411537004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183214 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211110 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403598.P14142131858411537004

