import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C004
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C006
import Seq.B001.C010
import Seq.B001.C013
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C002
import Seq.B002.C006
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C003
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
import Seq.Opaque.C009
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import Tactics.generating_function
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A400000: The city-building sequence: a(n) = the height h of the shortest building which can see exactly h earlier buildings.

The programs for A400000, there is no canonical definition to state claims against.
-/

/-! ## A400000.P9419814669277403452

`A402421(n+1)-1`
-/

namespace A400000.P9419814669277403452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402421 (n + 1) - 1

end

end A400000.P9419814669277403452

/-! ## A400000.P6304832898555001872

`n-A400110(1+n)`
-/

namespace A400000.P6304832898555001872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A400110 (1 + n)

end

end A400000.P6304832898555001872

/-! ## A400000.P16446025705005347749

`Δ[A397740(round(sqrt(n²+1)))]`
-/

namespace A400000.P16446025705005347749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397740 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A400000.P16446025705005347749

/-! ## A400000.P11372428810903712828

`Δ[A397740(n)+a((n+1)%2)]` with `a(0)=0`
-/

namespace A400000.P11372428810903712828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A397740 n + f1 ((n + 1) % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A400000.P11372428810903712828

/-! ## A400000.P13573663474291626136

`A001489(A400110(n+1))+n`
-/

namespace A400000.P13573663474291626136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 (A400110 (n + 1)).toNat + (n : ℤ)

end

end A400000.P13573663474291626136

/-! ## A400000.P13603725135522253887

`A397740(1+n)-A397740(A028310(n))`
-/

namespace A400000.P13603725135522253887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397740 (1 + n) - A397740 (A028310 n).toNat

end

end A400000.P13603725135522253887

/-! ## A400000.P11827664508962247

`A070198(n)%A402421(n+1)`
-/

namespace A400000.P11827664508962247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070198 n) (A402421 (n + 1))

end

end A400000.P11827664508962247

/-! ## A400000.P13145169193406692347

`A079782(n+1)%A402421(n+1)`
-/

namespace A400000.P13145169193406692347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079782 (n + 1)) (A402421 (n + 1))

end

end A400000.P13145169193406692347

/-! ## A400000.P2095510216335799775

`A083685(n+1)%A402421(n+1)`
-/

namespace A400000.P2095510216335799775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083685 (n + 1)) (A402421 (n + 1))

end

end A400000.P2095510216335799775

/-! ## A400000.P10943807218014472310

`A121934(n+1)%A402421(n+1)`
-/

namespace A400000.P10943807218014472310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A121934 (n + 1)) (A402421 (n + 1))

end

end A400000.P10943807218014472310

/-! ## A400000.P16919202494172768949

`A401750(∑[n+1])`
-/

namespace A400000.P16919202494172768949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401750 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A400000.P16919202494172768949

/-! ## A400000.P4015360360480519903

`A072828(n+1)%A402421(n+1)`
-/

namespace A400000.P4015360360480519903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072828 (n + 1)) (A402421 (n + 1))

end

end A400000.P4015360360480519903

/-!
# A400002: Start with a set of two adjacent points in a hexagonal lattice. At each iteration, add to the set the lattice points which are adjacent to exactly two points already in the set, but only if those two points are adjacent to each other. The sequence gives the number of points in the set after n iterations.

The programs for A400002, there is no canonical definition to state claims against.
-/

/-! ## A400002.P4063952983037125515

`∑[A000005(4+A116485(n))]`
-/

namespace A400002.P4063952983037125515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (4 + A116485 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400002.P4063952983037125515

/-! ## A400002.P11028392231177489284

`∑[A109129(A191469(n+1)²)]`
-/

namespace A400002.P11028392231177489284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109129 (A191469 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400002.P11028392231177489284

/-! ## A400002.P913042513648386668

`∑[A061389(A022894(n+2)+1)]`
-/

namespace A400002.P913042513648386668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061389 (A022894 (n + 2) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400002.P913042513648386668

/-! ## A400002.P10568031932547031855

`∑[A000005(1+A133847(3*n+5))]`
-/

namespace A400002.P10568031932547031855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (1 + A133847 (3 * n + 5)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400002.P10568031932547031855

/-! ## A400002.P8553710340136552336

`∑[A000005(A010904(n)-A109417(n+1))]`
-/

namespace A400002.P8553710340136552336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A010904 n - A109417 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400002.P8553710340136552336

/-!
# A400003: The sequence of binary decisions that defines the unique infinite path in the base-10 comma child graph.

The programs for A400003, there is no canonical definition to state claims against.
-/

/-! ## A400003.P15346841906014837869

`A267113(A339769(n+3)+A001358(n+1))`
-/

namespace A400003.P15346841906014837869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267113 (A339769 (n + 3) + A001358 (n + 1)).toNat

end

end A400003.P15346841906014837869

/-! ## A400003.P15868608790378501780

`A189723(A274154(n+1))`
-/

namespace A400003.P15868608790378501780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189723 (A274154 (n + 1)).toNat

end

end A400003.P15868608790378501780

/-! ## A400003.P6120629288292370102

`A284505(A072520(n+2)%A367346(n+4))`
-/

namespace A400003.P6120629288292370102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284505 (Int.tmod (A072520 (n + 2)) (A367346 (n + 4))).toNat

end

end A400003.P6120629288292370102

/-! ## A400003.P7923253815409206886

`A284505(A072520(n+2))`
-/

namespace A400003.P7923253815409206886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284505 (A072520 (n + 2)).toNat

end

end A400003.P7923253815409206886

/-! ## A400003.P16841564050011885249

`A030308(A211644(n)+A001222(n+1))`
-/

namespace A400003.P16841564050011885249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030308 (A211644 n + A001222 (n + 1)).toNat

end

end A400003.P16841564050011885249

/-!
# A400004: Half the minimum surface area of a rectangular box with positive integer side lengths and volume at least n.

The programs for A400004, there is no canonical definition to state claims against.
-/

/-! ## A400004.P7270930384138994041

`fp[A355880(2*n+1)]`
-/

namespace A400004.P7270930384138994041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355880 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A400004.P7270930384138994041

/-!
# A400005: Consider the square spiral with its cells numbered starting at 0. Three players, Red, Green and Blue, take turns and place knights at the smallest unoccupied cell not attacked by an existing knight of a different color. Sequence lists squares occupied by a Red knight.

The programs for A400005, there is no canonical definition to state claims against.
-/

/-! ## A400005.P7557246517625559431

`comp[∪[∪[A395646(n+1), A395647(n+1)], A395648(n+1)]]`
-/

namespace A400005.P7557246517625559431
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395646 (n + 1)

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395647 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f3 j = (x : ℤ)) ∨ ∃ j, f4 j = (x : ℤ)) n

def f5 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395648 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f5 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A400005.P7557246517625559431

/-! ## A400005.P3368151612275957175

`lt[A049347(A395649(n)), 0]`
-/

namespace A400005.P3368151612275957175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 (A395649 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A400005.P3368151612275957175

/-! ## A400005.P1020064138424296620

`eq[0, A049347(A395649(n))+2-A060576(n)]`
-/

namespace A400005.P1020064138424296620
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 (A395649 n).toNat + 2 - A060576 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A400005.P1020064138424296620

/-! ## A400005.P8281393000967266707

`A334108(A400511(n+1))+A130483(2*n)`
-/

namespace A400005.P8281393000967266707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334108 (A400511 (n + 1)).toNat + A130483 (2 * n)

end

end A400005.P8281393000967266707

/-!
# A400007: One-sided divisor diversity of n: maximum length J of a chain of factorizations j*n = d(j)*e(j) (j = 1..J) with d(1) >= 2, e(1) >= 1, d(j+1) >= d(j) + 2 and e(j+1) >= e(j) + 1.

The programs for A400007, there is no canonical definition to state claims against.
-/

/-! ## A400007.P16460164393740931654

`A400943(A004926(n+1))`
-/

namespace A400007.P16460164393740931654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400943 (A004926 (n + 1)).toNat

end

end A400007.P16460164393740931654

/-!
# A400023: a(n) is the number of the bowl from which a stone is taken at step n, where bowls numbered 1, 2, 3, ... start with one stone each and, at step n, one stone is taken from the first nonempty bowl and n-1 stones are put into each bowl before it.

The programs for A400023, the canonical program `A400023.P5989886749741888062` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400023 has offset 1).

The definition of A400023 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 127 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A400023.P10128856996784531705

`A263845(A139252(n))`
-/

namespace A400023.P10128856996784531705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263845 (A139252 n).toNat

end

end A400023.P10128856996784531705

namespace A400023

/-- `A263845(A139252(n))` -/
def P10128856996784531705.Spec : Prop :=
  ∀ n, P10128856996784531705.a n = A400023 (n + 1)

end A400023

/-! ## A400023.P5989886749741888062

`A316715(A099894(n))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A400023

/-- `A316715(A099894(n))` -/
def P5989886749741888062.Spec : Prop :=
  ∀ n, P5989886749741888062.a n = A400023 (n + 1)

theorem P5989886749741888062.correct : P5989886749741888062.Spec := by
  intro n
  simp only [A400023, Nat.add_sub_cancel]

end A400023

/-! ## A400023.P9366579331523285249

`A224765(A109624(n+1))`
-/

namespace A400023.P9366579331523285249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224765 (A109624 (n + 1)).toNat

end

end A400023.P9366579331523285249

namespace A400023

/-- `A224765(A109624(n+1))` -/
def P9366579331523285249.Spec : Prop :=
  ∀ n, P9366579331523285249.a n = A400023 (n + 1)

end A400023

/-! ## A400023.P3153245417365160643

`A051881(A272702(n))`
-/

namespace A400023.P3153245417365160643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051881 (A272702 n).toNat

end

end A400023.P3153245417365160643

namespace A400023

/-- `A051881(A272702(n))` -/
def P3153245417365160643.Spec : Prop :=
  ∀ n, P3153245417365160643.a n = A400023 (n + 1)

end A400023

/-! ## A400023.P2404075384573214055

`A206923(A034448(n+1))`
-/

namespace A400023.P2404075384573214055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206923 (A034448 (n + 1)).toNat

end

end A400023.P2404075384573214055

namespace A400023

/-- `A206923(A034448(n+1))` -/
def P2404075384573214055.Spec : Prop :=
  ∀ n, P2404075384573214055.a n = A400023 (n + 1)

end A400023

/-!
# A400026: Primes p such that every trajectory of T(x) = x^2*(x^6 - 7*x^4 + 14*x^2 - 7)^2 in GF(p) eventually reaches one of the two fixed points 0 or 1.

The programs for A400026, there is no canonical definition to state claims against.
-/

/-! ## A400026.P9431962412779359898

`A394414(A041789(n))`
-/

namespace A400026.P9431962412779359898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394414 (A041789 n).toNat

end

end A400026.P9431962412779359898

/-!
# A400031: a(n) = A331859(10^n).

The programs for A400031, the canonical program `A400031.P15082546274358337467` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400031 has offset 0).

The definition of A400031 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A400031.P15082546274358337467

`A331859(10^n)`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A400031

/-- `A331859(10^n)` -/
def P15082546274358337467.Spec : Prop :=
  ∀ n, P15082546274358337467.a n = A400031 n

theorem P15082546274358337467.correct : P15082546274358337467.Spec := by
  intro n
  simp only [A400031]

end A400031

/-! ## A400031.P10006411375241839427

`A343609(A035075(n+2))`
-/

namespace A400031.P10006411375241839427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343609 (A035075 (n + 2)).toNat

end

end A400031.P10006411375241839427

namespace A400031

/-- `A343609(A035075(n+2))` -/
def P10006411375241839427.Spec : Prop :=
  ∀ n, P10006411375241839427.a n = A400031 n

end A400031

/-!
# A400033: Number of feedback vertex sets in the n-triangular grid graph; equivalently, number of acyclic induced subgraphs (induced forests) in the n-triangular grid graph.

The programs for A400033, there is no canonical definition to state claims against.
-/

/-! ## A400033.P10975864647315230150

`A106245(A133212(n))`
-/

namespace A400033.P10975864647315230150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106245 (A133212 n).toNat

end

end A400033.P10975864647315230150

/-!
# A400035: Length of a longest directed cycle in the digraph whose vertices are the n-sided dice with faces drawn from {1..n}, repetition allowed, with an arc X -> Y when X beats Y in exactly floor(n^2/2)+1 of the n^2 face pairs.

The programs for A400035, there is no canonical definition to state claims against.
-/

/-! ## A400035.P18150596393026514327

`A318203(A246555(n))`
-/

namespace A400035.P18150596393026514327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318203 (A246555 n).toNat

end

end A400035.P18150596393026514327

/-! ## A400035.P574081873774833694

`A326033(A318540(n+1))`
-/

namespace A400035.P574081873774833694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326033 (A318540 (n + 1)).toNat

end

end A400035.P574081873774833694

/-!
# A400036: Numerators of the partial numerators in the Stieltjes continued fraction expansion of 2F1(-1/2, -1/2; 1; x) - 1.

The programs for A400036, there is no canonical definition to state claims against.
-/

/-! ## A400036.P14292061760040296704

`A224214(a(n-1))` with `a(0)=1, a(1)=1, a(2)=3, a(3)=3`
-/

namespace A400036.P14292061760040296704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3, 3] fun n a =>
  A224214 (a (n - 1)).toNat

end

end A400036.P14292061760040296704

/-! ## A400036.P1727464783326828906

`A155169(A187830(n))`
-/

namespace A400036.P1727464783326828906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155169 (A187830 n).toNat

end

end A400036.P1727464783326828906

/-!
# A400039: Cubefull numbers with a squarefree kernel that is a product of the smallest primes.

The programs for A400039, there is no canonical definition to state claims against.
-/

/-! ## A400039.P17345735001428437047

`∪[A402943(n+1), A402944(n+1)]`
-/

namespace A400039.P17345735001428437047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402943 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402944 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A400039.P17345735001428437047

/-! ## A400039.P7143261060497540762

`∩[A036966(n+1), A387901(n+1)]`
-/

namespace A400039.P7143261060497540762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387901 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A400039.P7143261060497540762

/-! ## A400039.P5885215118797903566

`∩[A036966(n+1), A398301(n+1)]`
-/

namespace A400039.P5885215118797903566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398301 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A400039.P5885215118797903566

/-! ## A400039.P15749920122889863531

`∩[A036966(n+1), A055932(n+1)]`
-/

namespace A400039.P15749920122889863531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055932 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A400039.P15749920122889863531

/-! ## A400039.P5879862626481655504

`∩[A036966(n+1), A145853(n+1)]`
-/

namespace A400039.P5879862626481655504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145853 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A400039.P5879862626481655504

/-!
# A400041: Maximum number of edges in a simple graph on n vertices in which every cycle has more vertices than chords.

The programs for A400041, there is no canonical definition to state claims against.
-/

/-! ## A400041.P14375797987379735302

`ceil(3*(n-1-atan(n-1)))`
-/

namespace A400041.P14375797987379735302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈3 * (((n : ℤ) - 1 : ℝ) - Real.arctan ((n : ℤ) - 1 : ℝ))⌉

end

end A400041.P14375797987379735302

/-! ## A400041.P6716464993930772098

`ogf((x^2+x^3+x^4-x^6+x^7)/(1-2x+x^2))`
-/

namespace A400041.P6716464993930772098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 1, 1, 0, -1, 1] [1, -2, 1] n

end

end A400041.P6716464993930772098

/-! ## A400041.P9500371196212974114

`floor((n-1)*(2*n/(n+1))^ϕ)`
-/

namespace A400041.P9500371196212974114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) - 1 : ℝ) * ((2 * n : ℚ) / (n + 1 : ℚ) : ℝ) ^ Real.goldenRatio⌋

end

end A400041.P9500371196212974114

/-! ## A400041.P12095674465344272481

`A296515(n)-A121902(n)`
-/

namespace A400041.P12095674465344272481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296515 n - A121902 n

end

end A400041.P12095674465344272481

/-! ## A400041.P7604385211262254242

`A402293(n)-A385170(n)`
-/

namespace A400041.P7604385211262254242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402293 n - A385170 n

end

end A400041.P7604385211262254242

/-!
# A400043: Maximum number of unit-cube interiors intersected by a plane in an n X n X n subdivision of a cube.

The programs for A400043, the canonical program `A400043.P585359248345907106` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400043 has offset 1).

The definition of A400043 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A400043.P585359248345907106

`ogf((1+5x+5x^2-x^3-x^5)/(1-2x+2x^3-x^4))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A400043

/-- `ogf((1+5x+5x^2-x^3-x^5)/(1-2x+2x^3-x^4))` -/
def P585359248345907106.Spec : Prop :=
  ∀ n, P585359248345907106.a n = A400043 (n + 1)

theorem P585359248345907106.correct : P585359248345907106.Spec := by
  intro n
  simp only [A400043, Nat.add_sub_cancel]

end A400043

/-! ## A400043.P6821962599184074169

`2*a(n-1)-2*a(n-3)+a(n-4)` with `a(0)=1, a(1)=7, a(2)=19, a(3)=35, a(4)=57, a(5)=82`
-/

namespace A400043.P6821962599184074169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7, 19, 35, 57, 82] fun n a =>
  2 * a (n - 1) - 2 * a (n - 3) + a (n - 4)

end

end A400043.P6821962599184074169

namespace A400043

/-- `2*a(n-1)-2*a(n-3)+a(n-4)` -/
def P6821962599184074169.Spec : Prop :=
  ∀ n, P6821962599184074169.a n = A400043 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6821962599184074169.correct : P6821962599184074169.Spec := by
  sequence_tactic Tactics.generating_function [A400043] [A400043.P6821962599184074169.a, A400043.P585359248345907106.a] [] {numerator := [1, 5, 5, -1, 0, -1], denominator := [1, -2, 0, 2, -1], expansion := "canonical", seeds := 6, shifts := [1, 3, 4], features := []}

end A400043

/-! ## A400043.P3580965493242106793

`A242094(A247428((n+1)²))`
-/

namespace A400043.P3580965493242106793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242094 (A247428 ((n + 1) ^ 2)).toNat

end

end A400043.P3580965493242106793

namespace A400043

/-- `A242094(A247428((n+1)²))` -/
def P3580965493242106793.Spec : Prop :=
  ∀ n, P3580965493242106793.a n = A400043 (n + 1)

end A400043

/-!
# A400044: a(n) is the least g such that a g-Golomb ruler with g+n marks can have diameter g+2n-2.

The programs for A400044, there is no canonical definition to state claims against.
-/

/-! ## A400044.P5297103698456466612

`fp[∑[n+1]]+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A400044.P5297103698456466612
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 + a (n - 1)

end

end A400044.P5297103698456466612

/-! ## A400044.P8614897046002192670

`∑[char[∑[n+1]]]+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A400044.P8614897046002192670
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1)

end

end A400044.P8614897046002192670

/-! ## A400044.P8723726234030577325

`∑[A087839(n+1)]-n`
-/

namespace A400044.P8723726234030577325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087839 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A400044.P8723726234030577325

/-! ## A400044.P4120486678062406553

`∑[A106742(n+1)]-n`
-/

namespace A400044.P4120486678062406553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106742 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A400044.P4120486678062406553

/-! ## A400044.P15515202113917454880

`A028310(A006463(n+1))`
-/

namespace A400044.P15515202113917454880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A006463 (n + 1)).toNat

end

end A400044.P15515202113917454880

/-!
# A400045: Number of subsets of {0, 1, ..., n-1} in which every positive difference d occurs at most d-1 times.

The programs for A400045, there is no canonical definition to state claims against.
-/

/-! ## A400045.P10122303832237294341

`A276581(A057417(n+1))`
-/

namespace A400045.P10122303832237294341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276581 (A057417 (n + 1)).toNat

end

end A400045.P10122303832237294341

/-! ## A400045.P16776877697239610228

`A003056(A159341(n))`
-/

namespace A400045.P16776877697239610228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A159341 n).toNat

end

end A400045.P16776877697239610228

/-! ## A400045.P16136370967620469462

`A103128(A190586(n))`
-/

namespace A400045.P16136370967620469462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103128 (A190586 n).toNat

end

end A400045.P16136370967620469462

/-! ## A400045.P7586660238578426019

`A227568(A175655(n))`
-/

namespace A400045.P7586660238578426019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227568 (A175655 n).toNat

end

end A400045.P7586660238578426019

/-! ## A400045.P2321650976796387824

`A088141(A360263(n))`
-/

namespace A400045.P2321650976796387824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088141 (A360263 n).toNat

end

end A400045.P2321650976796387824

/-!
# A400050: Number of steps remaining when a strip of paper folded in half n times the same way is opened so that every fold is a right angle and walked in 2^n unit steps from the tip held still during the first fold, erasing each loop as soon as the walk closes it.

The programs for A400050, the canonical program `A400050.P11117413035217183863` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400050 has offset 0).

The definition of A400050 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A400050.P11117413035217183863

`ogf((1+x+2x^2+3x^3+x^4+2x^5-2x^6)/(1-x-x^3-x^4+2x^6))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A400050

/-- `ogf((1+x+2x^2+3x^3+x^4+2x^5-2x^6)/(1-x-x^3-x^4+2x^6))` -/
def P11117413035217183863.Spec : Prop :=
  ∀ n, P11117413035217183863.a n = A400050 n

theorem P11117413035217183863.correct : P11117413035217183863.Spec := by
  intro n
  simp only [A400050]

end A400050

/-! ## A400050.P7314011804934198733

`a(n-1)+a(n-3)+a(n-4)-2*a(n-6)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=8, a(4)=12, a(5)=20, a(6)=28`
-/

namespace A400050.P7314011804934198733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4, 8, 12, 20, 28] fun n a =>
  a (n - 1) + a (n - 3) + a (n - 4) - 2 * a (n - 6)

end

end A400050.P7314011804934198733

namespace A400050

/-- `a(n-1)+a(n-3)+a(n-4)-2*a(n-6)` -/
def P7314011804934198733.Spec : Prop :=
  ∀ n, P7314011804934198733.a n = A400050 n

/-- Found by the tactic `generating_function`. -/
theorem P7314011804934198733.correct : P7314011804934198733.Spec := by
  sequence_tactic Tactics.generating_function [A400050] [A400050.P7314011804934198733.a, A400050.P11117413035217183863.a] [] {numerator := [1, 1, 2, 3, 1, 2, -2], denominator := [1, -1, 0, -1, -1, 0, 2], expansion := "canonical", seeds := 7, shifts := [1, 3, 4, 6], features := []}

end A400050

/-! ## A400050.P1965009889437109565

`A162375(A083024(n+1))`
-/

namespace A400050.P1965009889437109565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162375 (A083024 (n + 1)).toNat

end

end A400050.P1965009889437109565

namespace A400050

/-- `A162375(A083024(n+1))` -/
def P1965009889437109565.Spec : Prop :=
  ∀ n, P1965009889437109565.a n = A400050 n

end A400050

/-! ## A400050.P18235061317002102764

`A383458(A053545(n+1))`
-/

namespace A400050.P18235061317002102764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383458 (A053545 (n + 1)).toNat

end

end A400050.P18235061317002102764

namespace A400050

/-- `A383458(A053545(n+1))` -/
def P18235061317002102764.Spec : Prop :=
  ∀ n, P18235061317002102764.a n = A400050 n

end A400050

/-! ## A400050.P6791749327557923844

`A048263(A062433(n+2))`
-/

namespace A400050.P6791749327557923844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048263 (A062433 (n + 2)).toNat

end

end A400050.P6791749327557923844

namespace A400050

/-- `A048263(A062433(n+2))` -/
def P6791749327557923844.Spec : Prop :=
  ∀ n, P6791749327557923844.a n = A400050 n

end A400050

/-!
# A400054: a(n) = Sum_{d|n} pi(d) * pi(n/d), where pi(n) is the number of primes <= n, A000720.

The programs for A400054, the canonical program `A400054.P4265800769086428003` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400054 has offset 1).

The definition of A400054 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{d}[n+1, A000720(#)*A000720((n+1)/#)]` (program `A400054.P4265800769086428003`, by `A400054.P4265800769086428003.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A400054.P4265800769086428003

`∑{d}[n+1, A000720(#)*A000720((n+1)/#)]`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A400054

/-- `∑{d}[n+1, A000720(#)*A000720((n+1)/#)]` -/
def P4265800769086428003.Spec : Prop :=
  ∀ n, P4265800769086428003.a n = A400054 (n + 1)

theorem P4265800769086428003.correct : P4265800769086428003.Spec := by
  intro n
  simp only [A400054, Nat.add_sub_cancel]

end A400054

/-! ## A400054.P6077139583008688866

`∑{d}[n+1, A062774(#)*A062778((n+1)/#)]`
-/

namespace A400054.P6077139583008688866
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A062774 d * A062778 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A400054.P6077139583008688866

namespace A400054

/-- `∑{d}[n+1, A062774(#)*A062778((n+1)/#)]` -/
def P6077139583008688866.Spec : Prop :=
  ∀ n, P6077139583008688866.a n = A400054 (n + 1)

end A400054

/-!
# A400055: Product of the prime bases of the prime powers strictly between prime(n) and prime(n+1).

The programs for A400055, there is no canonical definition to state claims against.
-/

/-! ## A400055.P38024259987588252

`A099795(n+2)/A056604(n+1)`
-/

namespace A400055.P38024259987588252
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099795 (n + 2) : ℚ) / (A056604 (n + 1) : ℚ)

end

end A400055.P38024259987588252

/-! ## A400055.P9412127490059134500

`A006254(n+1)*A109923(n+2)/A056604(n+1)`
-/

namespace A400055.P9412127490059134500
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006254 (n + 1) * A109923 (n + 2) : ℚ) / (A056604 (n + 1) : ℚ)

end

end A400055.P9412127490059134500

/-! ## A400055.P187375804686790725

`A099795(n+2)/(A000040(n+1)*A099795(n+1))`
-/

namespace A400055.P187375804686790725
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099795 (n + 2) : ℚ) / (A000040 (n + 1) * A099795 (n + 1) : ℚ)

end

end A400055.P187375804686790725

/-!
# A400056: Number of ways to write n = x*y with 1 <= x <= n, 1 <= y <= n, where neither x nor y is prime.

The programs for A400056, the canonical program `A400056.P14849966981596866730` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400056 has offset 1).

The definition of A400056 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A400056.P14849966981596866730

`∑{d}[n+1, A005171(#)*A005171((n+1)/#)]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A400056

/-- `∑{d}[n+1, A005171(#)*A005171((n+1)/#)]` -/
def P14849966981596866730.Spec : Prop :=
  ∀ n, P14849966981596866730.a n = A400056 (n + 1)

theorem P14849966981596866730.correct : P14849966981596866730.Spec := by
  intro n
  simp only [A400056, Nat.add_sub_cancel]

end A400056

/-! ## A400056.P1348316016095235904

`A361500(A100587(n+1))`
-/

namespace A400056.P1348316016095235904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361500 (A100587 (n + 1)).toNat

end

end A400056.P1348316016095235904

namespace A400056

/-- `A361500(A100587(n+1))` -/
def P1348316016095235904.Spec : Prop :=
  ∀ n, P1348316016095235904.a n = A400056 (n + 1)

end A400056

/-! ## A400056.P1843364182519875884

`A167746((n+1)^A167746((n+1)²))`
-/

namespace A400056.P1843364182519875884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167746 (SequenceMachineLib.roundAway ((n + 1 : ℚ) ^ (A167746 ((n + 1) ^ 2) : ℤ))).toNat

end

end A400056.P1843364182519875884

namespace A400056

/-- `A167746((n+1)^A167746((n+1)²))` -/
def P1843364182519875884.Spec : Prop :=
  ∀ n, P1843364182519875884.a n = A400056 (n + 1)

end A400056

/-! ## A400056.P7342305173582251835

`A249355(A303547(n+1))`
-/

namespace A400056.P7342305173582251835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249355 (A303547 (n + 1)).toNat

end

end A400056.P7342305173582251835

namespace A400056

/-- `A249355(A303547(n+1))` -/
def P7342305173582251835.Spec : Prop :=
  ∀ n, P7342305173582251835.a n = A400056 (n + 1)

end A400056

/-! ## A400056.P13625074722482359674

`A172441(A400153(n+1))`
-/

namespace A400056.P13625074722482359674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172441 (A400153 (n + 1)).toNat

end

end A400056.P13625074722482359674

namespace A400056

/-- `A172441(A400153(n+1))` -/
def P13625074722482359674.Spec : Prop :=
  ∀ n, P13625074722482359674.a n = A400056 (n + 1)

end A400056

/-!
# A400059: Number of distinct vertices after n subdivisions of the Penrose P3 (rhombus) "sun" configuration, built from ten Robinson triangles around a central vertex.

The programs for A400059, there is no canonical definition to state claims against.
-/

/-! ## A400059.P861280407431673687

`∩[A070223(n+1), A111347(n+1)]`
-/

namespace A400059.P861280407431673687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070223 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111347 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A400059.P861280407431673687

/-!
# A400060: Number of parenthesis strings S of length n for which there exist (infinitely many) nonempty parenthesis strings Z such that the concatenation of S and Z represents a tree of the type counted by A401442.

The programs for A400060, there is no canonical definition to state claims against.
-/

/-! ## A400060.P813124058029731524

`A111654(A103287(n))`
-/

namespace A400060.P813124058029731524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111654 (A103287 n).toNat

end

end A400060.P813124058029731524

/-! ## A400060.P69829501923802581

`A100617(A333894(n))`
-/

namespace A400060.P69829501923802581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100617 (A333894 n).toNat

end

end A400060.P69829501923802581

/-! ## A400060.P12608857822143481625

`A331162(A347018(n+2))`
-/

namespace A400060.P12608857822143481625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331162 (A347018 (n + 2)).toNat

end

end A400060.P12608857822143481625

/-! ## A400060.P7722325729710111267

`A083023(A084084(n))`
-/

namespace A400060.P7722325729710111267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083023 (A084084 n).toNat

end

end A400060.P7722325729710111267

/-! ## A400060.P7483558455987620998

`A204164(A050911(n))`
-/

namespace A400060.P7483558455987620998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204164 (A050911 n).toNat

end

end A400060.P7483558455987620998

/-!
# A400061: Number of binary words of length L = A020914(n) with n ones having no admissible cyclic rotation (A100982).

The programs for A400061, there is no canonical definition to state claims against.
-/

/-! ## A400061.P10382392600499629582

`C(A020914(n+1), n+1)-A020914(n+1)*A100982(n+1)`
-/

namespace A400061.P10382392600499629582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (A020914 (n + 1)).toNat (n + 1) : ℤ) - A020914 (n + 1) * A100982 (n + 1)

end

end A400061.P10382392600499629582

/-!
# A400064: Number of n-step closed walks on the pyrochlore network.

The programs for A400064, there is no canonical definition to state claims against.
-/

/-! ## A400064.P1601297101177526780

`((-2)^n+∑{#}[floor(n/2), C(n, 2*#)*2^(n-2*#)*A002895(#)])/2`
-/

namespace A400064.P1601297101177526780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((-2) ^ n : ℚ) + ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose n (2 * k) : ℚ) * (2 : ℚ) ^ ((n : ℤ) - (2 * k : ℤ) : ℤ) * (A002895 k : ℚ)) / 2

end

end A400064.P1601297101177526780

/-!
# A400065: Least number of classes in a partition of {1, ..., n-1} such that n is not a sum of distinct elements of any one class.

The programs for A400065, there is no canonical definition to state claims against.
-/

/-! ## A400065.P3448368778366605208

`A343118(3*(n+2))-3`
-/

namespace A400065.P3448368778366605208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343118 (3 * (n + 2)) - 3

end

end A400065.P3448368778366605208

/-! ## A400065.P4074178662748525943

`A211670(A003591(n+1))`
-/

namespace A400065.P4074178662748525943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211670 (A003591 (n + 1)).toNat

end

end A400065.P4074178662748525943

/-! ## A400065.P13466288673072251720

`A211669(A328506(n+1))`
-/

namespace A400065.P13466288673072251720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211669 (A328506 (n + 1)).toNat

end

end A400065.P13466288673072251720

/-! ## A400065.P12196707413617130070

`fp[A335497((n+3)!)]`
-/

namespace A400065.P12196707413617130070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335497 (Nat.factorial (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A400065.P12196707413617130070

/-! ## A400065.P15281043531053494897

`A004216(A106105(n+1))`
-/

namespace A400065.P15281043531053494897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004216 (A106105 (n + 1)).toNat

end

end A400065.P15281043531053494897

/-!
# A400066: Number of partitions of n such that (greatest part) - (least part) >= 3.

The programs for A400066, there is no canonical definition to state claims against.
-/

/-! ## A400066.P5477152221882738070

`A000041(n+1)-A117142(n+1)`
-/

namespace A400066.P5477152221882738070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - A117142 (n + 1)

end

end A400066.P5477152221882738070

/-! ## A400066.P6468337968374352567

`A400067(n+1)+A117143(n+1)-A117142(n+1)`
-/

namespace A400066.P6468337968374352567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400067 (n + 1) + A117143 (n + 1) - A117142 (n + 1)

end

end A400066.P6468337968374352567

/-! ## A400066.P2822683900478834521

`A400067(n+1)+A128508(n+1)`
-/

namespace A400066.P2822683900478834521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400067 (n + 1) + A128508 (n + 1)

end

end A400066.P2822683900478834521

/-! ## A400066.P6651382775600131233

`A128508(n+1)+A000041(n+1)-A117143(n+1)`
-/

namespace A400066.P6651382775600131233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128508 (n + 1) + A000041 (n + 1) - A117143 (n + 1)

end

end A400066.P6651382775600131233

/-!
# A400067: Number of partitions of n such that (greatest part) - (least part) >= 4.

The programs for A400067, there is no canonical definition to state claims against.
-/

/-! ## A400067.P2673174111339767962

`A000041(n+1)-A117143(n+1)`
-/

namespace A400067.P2673174111339767962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - A117143 (n + 1)

end

end A400067.P2673174111339767962

/-! ## A400067.P13401373321417128744

`A400066(n+1)+A117142(n+1)-A117143(n+1)`
-/

namespace A400067.P13401373321417128744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400066 (n + 1) + A117142 (n + 1) - A117143 (n + 1)

end

end A400067.P13401373321417128744

/-! ## A400067.P15306948536428672269

`A400066(n+1)-A128508(n+1)`
-/

namespace A400067.P15306948536428672269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400066 (n + 1) - A128508 (n + 1)

end

end A400067.P15306948536428672269

/-! ## A400067.P15975991539624524239

`A000041(n+1)-(A128508(n+1)+A117142(n+1))`
-/

namespace A400067.P15975991539624524239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - (A128508 (n + 1) + A117142 (n + 1))

end

end A400067.P15975991539624524239

/-!
# A400068: Number of compositions (ordered partitions) of n such that (greatest part) - (least part) <= 2.

The programs for A400068, there is no canonical definition to state claims against.
-/

/-! ## A400068.P15443580121671371868

`2^n-A400073(n+1)`
-/

namespace A400068.P15443580121671371868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A400073 (n + 1)

end

end A400068.P15443580121671371868

/-!
# A400070: Number of compositions (ordered partitions) of n such that (greatest part) - (least part) <= 3.

The programs for A400070, there is no canonical definition to state claims against.
-/

/-! ## A400070.P15550856557609072853

`A088141(A027295(n+1))`
-/

namespace A400070.P15550856557609072853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088141 (A027295 (n + 1)).toNat

end

end A400070.P15550856557609072853

/-! ## A400070.P16796849244350865464

`A194315(A318113(n+1))`
-/

namespace A400070.P16796849244350865464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194315 (A318113 (n + 1)).toNat

end

end A400070.P16796849244350865464

/-!
# A400071: Number of compositions (ordered partitions) of n such that (greatest part) - (least part) >= 2.

The programs for A400071, the canonical program `A400071.P12070719689680902665` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400071 has offset 1).

The definition of A400071 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A400071.P12070719689680902665

`2^n-A072951(n+1)`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A400071

/-- `2^n-A072951(n+1)` -/
def P12070719689680902665.Spec : Prop :=
  ∀ n, P12070719689680902665.a n = A400071 (n + 1)

theorem P12070719689680902665.correct : P12070719689680902665.Spec := by
  intro n
  simp only [A400071, Nat.add_sub_cancel]

end A400071

/-! ## A400071.P7688089294431298076

`A349094(n+1)-A214259(n+1)`
-/

namespace A400071.P7688089294431298076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349094 (n + 1) - A214259 (n + 1)

end

end A400071.P7688089294431298076

namespace A400071

/-- `A349094(n+1)-A214259(n+1)` -/
def P7688089294431298076.Spec : Prop :=
  ∀ n, P7688089294431298076.a n = A400071 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7688089294431298076.correct : P7688089294431298076.Spec := by
  sequence_tactic Tactics.unfold_references [A400071] [A400071.P7688089294431298076.a, A400071.P12070719689680902665.a] [A072951, A072951.P13644914533394774061.f1, A072951.P13644914533394774061.a, A214259, A214259.P11505633763345003021.a, A349094, A349094.P5473457884382026223.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a] {features := ["choose"]}

end A400071

/-! ## A400071.P3622806817385731052

`A337498(A059078(n))`
-/

namespace A400071.P3622806817385731052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337498 (A059078 n).toNat

end

end A400071.P3622806817385731052

namespace A400071

/-- `A337498(A059078(n))` -/
def P3622806817385731052.Spec : Prop :=
  ∀ n, P3622806817385731052.a n = A400071 (n + 1)

end A400071

/-!
# A400073: Number of compositions (ordered partitions) of n such that (greatest part) - (least part) >= 3.

The programs for A400073, there is no canonical definition to state claims against.
-/

/-! ## A400073.P12923202523093227620

`2^n-A400068(n+1)`
-/

namespace A400073.P12923202523093227620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A400068 (n + 1)

end

end A400073.P12923202523093227620

/-!
# A400074: Prime powers (A246655) congruent to 1 or 4 mod 5.

The programs for A400074, the canonical program `A400074.P9794966713164076401` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400074 has offset 1).

The definition of A400074 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A400074.P9794966713164076401

`∪[A327752(n+1), A327753(n+1)]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A400074

/-- `∪[A327752(n+1), A327753(n+1)]` -/
def P9794966713164076401.Spec : Prop :=
  ∀ n, (P9794966713164076401.a n : ℤ) = A400074 (n + 1)

theorem P9794966713164076401.correct : P9794966713164076401.Spec := by
  intro n
  simp only [A400074, Nat.add_sub_cancel]

end A400074

/-! ## A400074.P9371812163996861013

`filter[A047209(n+1), A069513(#)]`
-/

namespace A400074.P9371812163996861013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047209 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069513 (f1 j).toNat = 1) n)

end

end A400074.P9371812163996861013

namespace A400074

/-- `filter[A047209(n+1), A069513(#)]` -/
def P9371812163996861013.Spec : Prop :=
  ∀ n, P9371812163996861013.a n = A400074 (n + 1)

end A400074

/-! ## A400074.P17987711329245283125

`∩[A047209(n+1), A246655(n+1)]`
-/

namespace A400074.P17987711329245283125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047209 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246655 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A400074.P17987711329245283125

namespace A400074

/-- `∩[A047209(n+1), A246655(n+1)]` -/
def P17987711329245283125.Spec : Prop :=
  ∀ n, (P17987711329245283125.a n : ℤ) = A400074 (n + 1)

end A400074

/-! ## A400074.P18140062125020815453

`filter[A329784(n+1), A069513(#)]`
-/

namespace A400074.P18140062125020815453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329784 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069513 (f1 j).toNat = 1) n)

end

end A400074.P18140062125020815453

namespace A400074

/-- `filter[A329784(n+1), A069513(#)]` -/
def P18140062125020815453.Spec : Prop :=
  ∀ n, P18140062125020815453.a n = A400074 (n + 1)

end A400074

/-! ## A400074.P17755293229023792372

`∩[A246655(n+1), A329784(n+1)]`
-/

namespace A400074.P17755293229023792372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246655 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329784 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A400074.P17755293229023792372

namespace A400074

/-- `∩[A246655(n+1), A329784(n+1)]` -/
def P17755293229023792372.Spec : Prop :=
  ∀ n, (P17755293229023792372.a n : ℤ) = A400074 (n + 1)

end A400074

/-! ## A400074.P10940622775701773544

`eq[A010128(n), A327641(n)]`
-/

namespace A400074.P10940622775701773544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010128 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327641 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A400074.P10940622775701773544

namespace A400074

/-- `eq[A010128(n), A327641(n)]` -/
def P10940622775701773544.Spec : Prop :=
  ∀ n, (P10940622775701773544.a n : ℤ) = A400074 (n + 1)

end A400074

/-! ## A400074.P5807210925094670516

`eq[A010161(n), A327641(n)]`
-/

namespace A400074.P5807210925094670516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010161 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327641 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A400074.P5807210925094670516

namespace A400074

/-- `eq[A010161(n), A327641(n)]` -/
def P5807210925094670516.Spec : Prop :=
  ∀ n, (P5807210925094670516.a n : ℤ) = A400074 (n + 1)

end A400074

/-! ## A400074.P3383056410382700245

`filter[A304802(2*n), A069513(#)]`
-/

namespace A400074.P3383056410382700245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304802 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069513 (f1 j).toNat = 1) n)

end

end A400074.P3383056410382700245

namespace A400074

/-- `filter[A304802(2*n), A069513(#)]` -/
def P3383056410382700245.Spec : Prop :=
  ∀ n, P3383056410382700245.a n = A400074 (n + 1)

end A400074

/-! ## A400074.P17269123043947853351

`filter[A032769(2*(n+1)), A069513(#)]`
-/

namespace A400074.P17269123043947853351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032769 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069513 (f1 j).toNat = 1) n)

end

end A400074.P17269123043947853351

namespace A400074

/-- `filter[A032769(2*(n+1)), A069513(#)]` -/
def P17269123043947853351.Spec : Prop :=
  ∀ n, P17269123043947853351.a n = A400074 (n + 1)

end A400074

/-! ## A400074.P9015633144207517573

`filter[A047207(2*(n+1)), A069513(#)]`
-/

namespace A400074.P9015633144207517573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047207 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069513 (f1 j).toNat = 1) n)

end

end A400074.P9015633144207517573

namespace A400074

/-- `filter[A047207(2*(n+1)), A069513(#)]` -/
def P9015633144207517573.Spec : Prop :=
  ∀ n, P9015633144207517573.a n = A400074 (n + 1)

end A400074

/-! ## A400074.P6194878887591210731

`filter[A160186(2*n+1), A069513(#)]`
-/

namespace A400074.P6194878887591210731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160186 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069513 (f1 j).toNat = 1) n)

end

end A400074.P6194878887591210731

namespace A400074

/-- `filter[A160186(2*n+1), A069513(#)]` -/
def P6194878887591210731.Spec : Prop :=
  ∀ n, P6194878887591210731.a n = A400074 (n + 1)

end A400074

/-! ## A400074.P3519424555383733074

`filter[A328985(2*(n+1)), A069513(#)]`
-/

namespace A400074.P3519424555383733074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328985 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069513 (f1 j).toNat = 1) n)

end

end A400074.P3519424555383733074

namespace A400074

/-- `filter[A328985(2*(n+1)), A069513(#)]` -/
def P3519424555383733074.Spec : Prop :=
  ∀ n, P3519424555383733074.a n = A400074 (n + 1)

end A400074

/-! ## A400074.P2017627209752066047

`eq[A066882(n), A080891(n)]`
-/

namespace A400074.P2017627209752066047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066882 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080891 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A400074.P2017627209752066047

namespace A400074

/-- `eq[A066882(n), A080891(n)]` -/
def P2017627209752066047.Spec : Prop :=
  ∀ n, (P2017627209752066047.a n : ℤ) = A400074 (n + 1)

end A400074

/-! ## A400074.P3754277612811456767

`eq[A040319(n), A327641(n)]`
-/

namespace A400074.P3754277612811456767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040319 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327641 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A400074.P3754277612811456767

namespace A400074

/-- `eq[A040319(n), A327641(n)]` -/
def P3754277612811456767.Spec : Prop :=
  ∀ n, (P3754277612811456767.a n : ℤ) = A400074 (n + 1)

end A400074

/-! ## A400074.P13627734121469733068

`eq[A040674(n), A327641(n)]`
-/

namespace A400074.P13627734121469733068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040674 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327641 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A400074.P13627734121469733068

namespace A400074

/-- `eq[A040674(n), A327641(n)]` -/
def P13627734121469733068.Spec : Prop :=
  ∀ n, (P13627734121469733068.a n : ℤ) = A400074 (n + 1)

end A400074

/-! ## A400074.P10741997907565447534

`eq[A040775(n), A327641(n)]`
-/

namespace A400074.P10741997907565447534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040775 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327641 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A400074.P10741997907565447534

namespace A400074

/-- `eq[A040775(n), A327641(n)]` -/
def P10741997907565447534.Spec : Prop :=
  ∀ n, (P10741997907565447534.a n : ℤ) = A400074 (n + 1)

end A400074

/-! ## A400074.P11161831377245664710

`filter[A047209(n+2), A010055(#)]`
-/

namespace A400074.P11161831377245664710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047209 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010055 (f1 j).toNat = 1) n)

end

end A400074.P11161831377245664710

namespace A400074

/-- `filter[A047209(n+2), A010055(#)]` -/
def P11161831377245664710.Spec : Prop :=
  ∀ n, P11161831377245664710.a n = A400074 (n + 1)

end A400074

/-! ## A400074.P10856422177224657468

`filter[A329784(n+2), A010055(#)]`
-/

namespace A400074.P10856422177224657468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329784 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010055 (f1 j).toNat = 1) n)

end

end A400074.P10856422177224657468

namespace A400074

/-- `filter[A329784(n+2), A010055(#)]` -/
def P10856422177224657468.Spec : Prop :=
  ∀ n, P10856422177224657468.a n = A400074 (n + 1)

end A400074

/-! ## A400074.P17555773002716224035

`filter[A328985(2*(n+1)), A010055(#)]`
-/

namespace A400074.P17555773002716224035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328985 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010055 (f1 j).toNat = 1) n)

end

end A400074.P17555773002716224035

namespace A400074

/-- `filter[A328985(2*(n+1)), A010055(#)]` -/
def P17555773002716224035.Spec : Prop :=
  ∀ n, P17555773002716224035.a n = A400074 (n + 1)

end A400074

/-! ## A400074.P672594595130824609

`eq[A063973(n+1), A113790(n+1)]`
-/

namespace A400074.P672594595130824609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063973 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113790 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A400074.P672594595130824609

namespace A400074

/-- `eq[A063973(n+1), A113790(n+1)]` -/
def P672594595130824609.Spec : Prop :=
  ∀ n, (P672594595130824609.a n : ℤ) = A400074 (n + 1)

end A400074

/-!
# A400076: Number of nonzero terms in 1 - Product_{uv} (1 - x_u*x_v) reduced modulo x_i^2 = x_i, where the product is over the edges uv of the cycle graph C_n.

The programs for A400076, the canonical program `A400076.P11046210788107064811` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400076 has offset 3).

The definition of A400076 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A400076.P11046210788107064811

`ogf((4+5x+2x^2-x^3-2x^4-2x^5)/(1-x-3x^3+x^4+2x^6))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A400076

/-- `ogf((4+5x+2x^2-x^3-2x^4-2x^5)/(1-x-3x^3+x^4+2x^6))` -/
def P11046210788107064811.Spec : Prop :=
  ∀ n, P11046210788107064811.a n = A400076 (n + 3)

theorem P11046210788107064811.correct : P11046210788107064811.Spec := by
  intro n
  simp only [A400076, Nat.add_sub_cancel]

end A400076

/-! ## A400076.P13536254090796937363

`a(n-1)+3*a(n-3)-a(n-4)-2*a(n-6)` with `a(0)=4, a(1)=9, a(2)=11, a(3)=22, a(4)=43, a(5)=65`
-/

namespace A400076.P13536254090796937363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 9, 11, 22, 43, 65] fun n a =>
  a (n - 1) + 3 * a (n - 3) - a (n - 4) - 2 * a (n - 6)

end

end A400076.P13536254090796937363

namespace A400076

/-- `a(n-1)+3*a(n-3)-a(n-4)-2*a(n-6)` -/
def P13536254090796937363.Spec : Prop :=
  ∀ n, P13536254090796937363.a n = A400076 (n + 3)

/-- Found by the tactic `generating_function`. -/
theorem P13536254090796937363.correct : P13536254090796937363.Spec := by
  sequence_tactic Tactics.generating_function [A400076] [A400076.P13536254090796937363.a, A400076.P11046210788107064811.a] [] {numerator := [4, 5, 2, -1, -2, -2], denominator := [1, -1, 0, -3, 1, 0, 2], expansion := "canonical", seeds := 6, shifts := [1, 3, 4, 6], features := []}

end A400076

/-!
# A400077: Number of nonzero terms in 1 - Product_{uv} (1 - x_u*x_v) reduced modulo x_i^2 = x_i, where the product is over the edges uv of the ladder graph P_2 X P_n.

The programs for A400077, the canonical program `A400077.P13739268436135622990` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400077 has offset 1).

The definition of A400077 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A400077.P13739268436135622990

`ogf((1+7x-12x^3)/(1-2x-7x^2+4x^3+20x^4-16x^5))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A400077

/-- `ogf((1+7x-12x^3)/(1-2x-7x^2+4x^3+20x^4-16x^5))` -/
def P13739268436135622990.Spec : Prop :=
  ∀ n, P13739268436135622990.a n = A400077 (n + 1)

theorem P13739268436135622990.correct : P13739268436135622990.Spec := by
  intro n
  simp only [A400077, Nat.add_sub_cancel]

end A400077

/-! ## A400077.P6516104545862926439

`a(n-1)+8*a(n-2)+4*a(n-3)-16*a(n-4)-4` with `a(0)=1, a(1)=9, a(2)=25, a(3)=97`
-/

namespace A400077.P6516104545862926439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 9, 25, 97] fun n a =>
  a (n - 1) + 8 * a (n - 2) + 4 * a (n - 3) - 16 * a (n - 4) - 4

end

end A400077.P6516104545862926439

namespace A400077

/-- `a(n-1)+8*a(n-2)+4*a(n-3)-16*a(n-4)-4` -/
def P6516104545862926439.Spec : Prop :=
  ∀ n, P6516104545862926439.a n = A400077 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6516104545862926439.correct : P6516104545862926439.Spec := by
  sequence_tactic Tactics.generating_function [A400077] [A400077.P6516104545862926439.a, A400077.P13739268436135622990.a] [] {numerator := [1, 7, 0, -12], denominator := [1, -2, -7, 4, 20, -16], expansion := "canonical", seeds := 4, shifts := [1, 2, 3, 4], features := []}

end A400077

/-!
# A400078: a(n) = b(n,n) where b(n,1) = 1 and b(n,k+1) = b(n,k) + (b(n,k) mod n).

The programs for A400078, the canonical program `A400078.P4187893828664464504` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400078 has offset 1).

The definition of A400078 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A400078.P4187893828664464504

`(2^n)%(n+1)+(n+1)*A000120(floor(2^n/(n+1)))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A400078

/-- `(2^n)%(n+1)+(n+1)*A000120(floor(2^n/(n+1)))` -/
def P4187893828664464504.Spec : Prop :=
  ∀ n, P4187893828664464504.a n = A400078 (n + 1)

theorem P4187893828664464504.correct : P4187893828664464504.Spec := by
  intro n
  simp only [A400078, Nat.add_sub_cancel]

end A400078

/-!
# A400082: Sum of cubes of absolute differences of consecutive terms in the sequence (n/gcd(n,k))_{k=1..n-1}.

The programs for A400082, there is no canonical definition to state claims against.
-/

/-! ## A400082.P16548511634532057144

`A218859(A280891(n+1))`
-/

namespace A400082.P16548511634532057144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218859 (A280891 (n + 1)).toNat

end

end A400082.P16548511634532057144

/-!
# A400084: Number of sets of vertex-disjoint subgraphs of K_n, where each subgraph is connected and has one or two edges.

The programs for A400084, the canonical program `A400084.P2830063592732894171` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400084 has offset 0).

The definition of A400084 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A400084.P2830063592732894171

`a(n-1)+(n-1)*a(n-2)+3/2*(n-1)*(n-2)*a(n-3)` with `a(0)=1, a(1)=1, a(2)=2`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A400084

/-- `a(n-1)+(n-1)*a(n-2)+3/2*(n-1)*(n-2)*a(n-3)` -/
def P2830063592732894171.Spec : Prop :=
  ∀ n, P2830063592732894171.a n = (A400084 n : ℚ)

end A400084

/-! ## A400084.P5793644031724558047

`∑{#}[n, C(n, #)*A373740(#)]`
-/

namespace A400084.P5793644031724558047
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A373740 k

end

end A400084.P5793644031724558047

namespace A400084

/-- `∑{#}[n, C(n, #)*A373740(#)]` -/
def P5793644031724558047.Spec : Prop :=
  ∀ n, P5793644031724558047.a n = A400084 n

end A400084

/-!
# A400096: Numbers k such that the trajectory of k->ord(3,k) reaches 1 before reaching a number not coprime to 3. Here ord(b,k) is the multiplicative order of b modulo k.

The programs for A400096, there is no canonical definition to state claims against.
-/

/-! ## A400096.P10233913020896645713

`A243903(A004612(n+1))`
-/

namespace A400096.P10233913020896645713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243903 (A004612 (n + 1)).toNat

end

end A400096.P10233913020896645713

/-!
# A400097: Numbers k such that the trajectory of k->ord(4,k) reaches 1 before reaching a number not coprime to 4. Here ord(b,k) is the multiplicative order of b modulo k.

The programs for A400097, there is no canonical definition to state claims against.
-/

/-! ## A400097.P6867562951778293475

`∩[A004614(n+1), A125705(n+1)]`
-/

namespace A400097.P6867562951778293475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004614 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125705 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A400097.P6867562951778293475

/-!
# A400099: Numbers k such that the trajectory of k->ord(6,k) reaches 1 before reaching a number not coprime to 6. Here ord(b,k) is the multiplicative order of b modulo k.

The programs for A400099, there is no canonical definition to state claims against.
-/

/-! ## A400099.P8884492348387793816

`A255590(A014946(n+2))`
-/

namespace A400099.P8884492348387793816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255590 (A014946 (n + 2)).toNat

end

end A400099.P8884492348387793816

/-! ## A400099.P5496231949886709164

`A002266(A014946(n+2))`
-/

namespace A400099.P5496231949886709164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 (A014946 (n + 2)).toNat

end

end A400099.P5496231949886709164

