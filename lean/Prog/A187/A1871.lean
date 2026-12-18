import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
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
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C035
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B004.C000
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
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A187100: Expansion of q * (psi(-q^3) * psi(q^6)) / (psi(-q) * phi(-q)) in powers of q where phi(), psi() are Ramanujan theta functions.

The programs for A187100, there is no canonical definition to state claims against.
-/

/-! ## A187100.P3193948925068468257

`A260058(n+1)/2`
-/

namespace A187100.P3193948925068468257
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A260058 (n + 1) : ℚ) / 2

end

end A187100.P3193948925068468257

/-! ## A187100.P10253952939564031069

`A186924(n+1)/4`
-/

namespace A187100.P10253952939564031069
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A186924 (n + 1) : ℚ) / 4

end

end A187100.P10253952939564031069

/-! ## A187100.P11529122321281839870

`abs(A228447(1+n))`
-/

namespace A187100.P11529122321281839870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A228447 (1 + n)|

end

end A187100.P11529122321281839870

/-! ## A187100.P5253202268277058686

`A033999(n)*A228447(n+1)`
-/

namespace A187100.P5253202268277058686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A228447 (n + 1)

end

end A187100.P5253202268277058686

/-! ## A187100.P6657002855119014794

`gcd(A000038(n), A228447(n+1))`
-/

namespace A187100.P6657002855119014794
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A228447 (n + 1))

end

end A187100.P6657002855119014794

/-! ## A187100.P11549097223000009405

`lcm(A010684(n), A228447(n+1))`
-/

namespace A187100.P11549097223000009405
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A010684 n) (A228447 (n + 1))

end

end A187100.P11549097223000009405

/-! ## A187100.P7956605592102999141

`A261320(n+1)/(2*A280560(n+1))`
-/

namespace A187100.P7956605592102999141
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A261320 (n + 1) : ℚ) / (2 * A280560 (n + 1) : ℚ)

end

end A187100.P7956605592102999141

/-! ## A187100.P13185412498179363355

`A139214(3*(n+1))`
-/

namespace A187100.P13185412498179363355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139214 (3 * (n + 1))

end

end A187100.P13185412498179363355

/-! ## A187100.P2365592270716486304

`abs(A187153(3*(n+1)))`
-/

namespace A187100.P2365592270716486304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A187153 (3 * (n + 1))|

end

end A187100.P2365592270716486304

/-! ## A187100.P2033306026548079697

`A139213(3*(n+1))/2`
-/

namespace A187100.P2033306026548079697
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139213 (3 * (n + 1)) : ℚ) / 2

end

end A187100.P2033306026548079697

/-! ## A187100.P3935099645413979607

`A233693(3*(n+1))/2`
-/

namespace A187100.P3935099645413979607
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A233693 (3 * (n + 1)) : ℚ) / 2

end

end A187100.P3935099645413979607

/-! ## A187100.P9877837033929719368

`A261154(3*(n+1))/2`
-/

namespace A187100.P9877837033929719368
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A261154 (3 * (n + 1)) : ℚ) / 2

end

end A187100.P9877837033929719368

/-!
# A187101: Numbers whose largest proper divisor is a square.

The programs for A187101, the canonical program `A187101.P13225097638393114850` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187101 has offset 1).

The definition of A187101 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 477 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187101.P13225097638393114850

`∩[A228056(n+1), A392696(n+1)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A187101

/-- `∩[A228056(n+1), A392696(n+1)]` -/
def P13225097638393114850.Spec : Prop :=
  ∀ n, (P13225097638393114850.a n : ℤ) = A187101 (n + 1)

theorem P13225097638393114850.correct : P13225097638393114850.Spec := by
  intro n
  simp only [A187101, Nat.add_sub_cancel]

end A187101

/-! ## A187101.P10363257021097400091

`∩[A380168(n+1), A392696(n+1)]`
-/

namespace A187101.P10363257021097400091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380168 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392696 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A187101.P10363257021097400091

namespace A187101

/-- `∩[A380168(n+1), A392696(n+1)]` -/
def P10363257021097400091.Spec : Prop :=
  ∀ n, (P10363257021097400091.a n : ℤ) = A187101 (n + 1)

end A187101

/-! ## A187101.P14367425048552540384

`∩[A388306(n+1), A392696(n+1)]`
-/

namespace A187101.P14367425048552540384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388306 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392696 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A187101.P14367425048552540384

namespace A187101

/-- `∩[A388306(n+1), A392696(n+1)]` -/
def P14367425048552540384.Spec : Prop :=
  ∀ n, (P14367425048552540384.a n : ℤ) = A187101 (n + 1)

end A187101

/-! ## A187101.P11807906552275876570

`∩[A051144(n+1), A392696(n+1)]`
-/

namespace A187101.P11807906552275876570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392696 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A187101.P11807906552275876570

namespace A187101

/-- `∩[A051144(n+1), A392696(n+1)]` -/
def P11807906552275876570.Spec : Prop :=
  ∀ n, (P11807906552275876570.a n : ℤ) = A187101 (n + 1)

end A187101

/-! ## A187101.P5425099040157278514

`∩[A046339(n+1), A392696(n+1)]`
-/

namespace A187101.P5425099040157278514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046339 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392696 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A187101.P5425099040157278514

namespace A187101

/-- `∩[A046339(n+1), A392696(n+1)]` -/
def P5425099040157278514.Spec : Prop :=
  ∀ n, (P5425099040157278514.a n : ℤ) = A187101 (n + 1)

end A187101

/-! ## A187101.P13557994872688047659

`eq[A007913(A066182(n+1)), A107286(n)]`
-/

namespace A187101.P13557994872688047659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A066182 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107286 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A187101.P13557994872688047659

namespace A187101

/-- `eq[A007913(A066182(n+1)), A107286(n)]` -/
def P13557994872688047659.Spec : Prop :=
  ∀ n, (P13557994872688047659.a n : ℤ) = A187101 (n + 1)

end A187101

/-! ## A187101.P5859743640691445520

`∩[A089229(n+1), A392696(n+1)]`
-/

namespace A187101.P5859743640691445520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089229 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392696 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A187101.P5859743640691445520

namespace A187101

/-- `∩[A089229(n+1), A392696(n+1)]` -/
def P5859743640691445520.Spec : Prop :=
  ∀ n, (P5859743640691445520.a n : ℤ) = A187101 (n + 1)

end A187101

/-! ## A187101.P226962362856085563

`eq[A020639(n+1), A056135(n+1)]+1`
-/

namespace A187101.P226962362856085563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056135 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A187101.P226962362856085563

namespace A187101

/-- `eq[A020639(n+1), A056135(n+1)]+1` -/
def P226962362856085563.Spec : Prop :=
  ∀ n, (P226962362856085563.a n : ℤ) = A187101 (n + 1)

end A187101

/-! ## A187101.P13845803367965148559

`eq[1, A056951(A348717(n+1)-A010051(n+1)+1)]+1`
-/

namespace A187101.P13845803367965148559
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056951 (A348717 (n + 1) - A010051 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A187101.P13845803367965148559

namespace A187101

/-- `eq[1, A056951(A348717(n+1)-A010051(n+1)+1)]+1` -/
def P13845803367965148559.Spec : Prop :=
  ∀ n, (P13845803367965148559.a n : ℤ) = A187101 (n + 1)

end A187101

/-!
# A187104: Numbers n with property that the largest proper divisor of n is a cube.

The programs for A187104, there is no canonical definition to state claims against.
-/

/-! ## A187104.P4575072104421696008

`A187112(n+1)^3*A187128(n+1)`
-/

namespace A187104.P4575072104421696008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187112 (n + 1) ^ 3 * A187128 (n + 1)

end

end A187104.P4575072104421696008

/-! ## A187104.P16912044450442397582

`A000578(A187112(n+1))*A187128(n+1)`
-/

namespace A187104.P16912044450442397582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (A187112 (n + 1)).toNat * A187128 (n + 1)

end

end A187104.P16912044450442397582

/-! ## A187104.P3620127442964505115

`A181155(A181196(3*n+2))%6*A000578(A187112(n+1))`
-/

namespace A187104.P3620127442964505115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A181155 (A181196 (3 * n + 2)).toNat) 6 * A000578 (A187112 (n + 1)).toNat

end

end A187104.P3620127442964505115

/-!
# A187105: Triangle T(n,k) read by rows: number of height-2-restricted finite functions.

The programs for A187105, there is no canonical definition to state claims against.
-/

/-! ## A187105.P6116959900789931367

`A139462(A300051(n+1))`
-/

namespace A187105.P6116959900789931367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139462 (A300051 (n + 1)).toNat

end

end A187105.P6116959900789931367

/-! ## A187105.P7897996478940777489

`A116071(n)-A086073(A009006(n))`
-/

namespace A187105.P7897996478940777489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116071 n - A086073 (A009006 n).toNat

end

end A187105.P7897996478940777489

/-! ## A187105.P9584752597523758514

`A116071(n)-A025456(A138314(n))`
-/

namespace A187105.P9584752597523758514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116071 n - A025456 (A138314 n).toNat

end

end A187105.P9584752597523758514

/-! ## A187105.P17388491980841637708

`A116071(n)-A244413(A110181(n))`
-/

namespace A187105.P17388491980841637708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116071 n - A244413 (A110181 n).toNat

end

end A187105.P17388491980841637708

/-! ## A187105.P10957415919205850410

`A116071(n)-A169674(A104684(n)²)`
-/

namespace A187105.P10957415919205850410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116071 n - A169674 (A104684 n ^ 2).toNat

end

end A187105.P10957415919205850410

/-!
# A187106: Number of nonempty subsets of {1, 2, ..., n} having pairwise coprime elements.

The programs for A187106, there is no canonical definition to state claims against.
-/

/-! ## A187106.P11523472706210924399

`A084422(n+1)-1`
-/

namespace A187106.P11523472706210924399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084422 (n + 1) - 1

end

end A187106.P11523472706210924399

/-! ## A187106.P3095776926985237285

`∑[A186973(1+n)]`
-/

namespace A187106.P3095776926985237285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186973 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187106.P3095776926985237285

/-! ## A187106.P15702240930609669501

`∑[abs(Δ[A084422(n)])]`
-/

namespace A187106.P15702240930609669501
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084422 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187106.P15702240930609669501

/-! ## A187106.P2396451676533426078

`A276187(1+n)+1+n`
-/

namespace A187106.P2396451676533426078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276187 (1 + n) + (1 + n : ℤ)

end

end A187106.P2396451676533426078

/-! ## A187106.P17675155147482137490

`A186973(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A187106.P17675155147482137490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A186973 (n + 1) + a (n - 1)

end

end A187106.P17675155147482137490

/-! ## A187106.P16971208758880686563

`A187262(A002815(n+1))`
-/

namespace A187106.P16971208758880686563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187262 (A002815 (n + 1)).toNat

end

end A187106.P16971208758880686563

/-! ## A187106.P11394781667176613981

`∑[A186975(∑[A186971(n+1)])]`
-/

namespace A187106.P11394781667176613981
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186971 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186975 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187106.P11394781667176613981

/-! ## A187106.P9107486594640313017

`A320426(n+1)+n`
-/

namespace A187106.P9107486594640313017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320426 (n + 1) + (n : ℤ)

end

end A187106.P9107486594640313017

/-!
# A187107: Number of nontrivial compositions of differential operations and directional derivative of the n-th order on the space R^9.

The programs for A187107, the canonical program `A187107.P763811221868216661` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187107 has offset 1).

The definition of A187107 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A187107.P3243700997903316612

`ogf((8-8x-7x^2)/(1-2x+x^3))`
-/

namespace A187107.P3243700997903316612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, -8, -7] [1, -2, 0, 1] n

end

end A187107.P3243700997903316612

namespace A187107

/-- `ogf((8-8x-7x^2)/(1-2x+x^3))` -/
def P3243700997903316612.Spec : Prop :=
  ∀ n, P3243700997903316612.a n = A187107 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3243700997903316612.correct : P3243700997903316612.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A187107, Nat.add_sub_cancel, A187107.P3243700997903316612.a, A187107.P763811221868216661.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A187107

/-! ## A187107.P15833103507696008839

`A000045(n+1)+7`
-/

namespace A187107.P15833103507696008839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + 7

end

end A187107.P15833103507696008839

namespace A187107

/-- `A000045(n+1)+7` -/
def P15833103507696008839.Spec : Prop :=
  ∀ n, P15833103507696008839.a n = A187107 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15833103507696008839.correct : P15833103507696008839.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187107] [A187107.P15833103507696008839.a, A187107.P763811221868216661.a] [A000045, A000045.P11838749114346432762.a]

end A187107

/-! ## A187107.P763811221868216661

`2*a(n-1)-a(n-3)` with `a(0)=8, a(1)=8, a(2)=9`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187107

/-- `2*a(n-1)-a(n-3)` -/
def P763811221868216661.Spec : Prop :=
  ∀ n, P763811221868216661.a n = A187107 (n + 1)

theorem P763811221868216661.correct : P763811221868216661.Spec := by
  intro n
  simp only [A187107, Nat.add_sub_cancel]

end A187107

/-! ## A187107.P13254902329712867744

`∑[ogf((-8+8x+7x^2)/(-1+x+x^2))]`
-/

namespace A187107.P13254902329712867744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, -8, -7] [1, -1, -1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187107.P13254902329712867744

namespace A187107

/-- `∑[ogf((-8+8x+7x^2)/(-1+x+x^2))]` -/
def P13254902329712867744.Spec : Prop :=
  ∀ n, P13254902329712867744.a n = A187107 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13254902329712867744.correct : P13254902329712867744.Spec := by
  sequence_tactic Tactics.keepers_merged [A187107] [A187107.P13254902329712867744.f1, A187107.P13254902329712867744.a, A187107.P763811221868216661.a] []

end A187107

/-! ## A187107.P5358615657384359368

`∑[round(ϕ*a(n-1))]` with `a(0)=8, a(1)=0, a(2)=1, a(3)=1`
-/

namespace A187107.P5358615657384359368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [8, 0, 1, 1] fun n f1 =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (f1 (n - 1) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187107.P5358615657384359368

namespace A187107

/-- `∑[round(ϕ*a(n-1))]` -/
def P5358615657384359368.Spec : Prop :=
  ∀ n, P5358615657384359368.a n = A187107 (n + 1)

end A187107

/-! ## A187107.P9796028751839502905

`a(n-1)+a(n-2)-7` with `a(0)=8, a(1)=8`
-/

namespace A187107.P9796028751839502905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8, 8] fun n a =>
  a (n - 1) + (a (n - 2) - 7)

end

end A187107.P9796028751839502905

namespace A187107

/-- `a(n-1)+a(n-2)-7` -/
def P9796028751839502905.Spec : Prop :=
  ∀ n, P9796028751839502905.a n = A187107 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9796028751839502905.correct : P9796028751839502905.Spec := by
  sequence_tactic Tactics.keepers_merged [A187107] [A187107.P9796028751839502905.a, A187107.P763811221868216661.a] []

end A187107

/-! ## A187107.P888201682700802129

`a(n-1)-(7-a(n-2))` with `a(0)=8, a(1)=8`
-/

namespace A187107.P888201682700802129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8, 8] fun n a =>
  a (n - 1) - (7 - a (n - 2))

end

end A187107.P888201682700802129

namespace A187107

/-- `a(n-1)-(7-a(n-2))` -/
def P888201682700802129.Spec : Prop :=
  ∀ n, P888201682700802129.a n = A187107 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P888201682700802129.correct : P888201682700802129.Spec := by
  sequence_tactic Tactics.keepers_merged [A187107] [A187107.P888201682700802129.a, A187107.P763811221868216661.a] []

end A187107

/-! ## A187107.P14647289141915776134

`∑[A212804(n)]+7`
-/

namespace A187107.P14647289141915776134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 7

end

end A187107.P14647289141915776134

namespace A187107

/-- `∑[A212804(n)]+7` -/
def P14647289141915776134.Spec : Prop :=
  ∀ n, P14647289141915776134.a n = A187107 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14647289141915776134.correct : P14647289141915776134.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187107] [A187107.P14647289141915776134.f1, A187107.P14647289141915776134.a, A187107.P763811221868216661.a] [A212804, A212804.P11720252403142705008.a]

end A187107

/-! ## A187107.P311500640612549627

`1+A187179(n+1)`
-/

namespace A187107.P311500640612549627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A187179 (n + 1)

end

end A187107.P311500640612549627

namespace A187107

/-- `1+A187179(n+1)` -/
def P311500640612549627.Spec : Prop :=
  ∀ n, P311500640612549627.a n = A187107 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P311500640612549627.correct : P311500640612549627.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187107] [A187107.P311500640612549627.a, A187107.P763811221868216661.a] [A187179, A187179.P8637583078986797248.a]

end A187107

/-! ## A187107.P5914624257297615097

`A157729(n+1)+2`
-/

namespace A187107.P5914624257297615097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157729 (n + 1) + 2

end

end A187107.P5914624257297615097

namespace A187107

/-- `A157729(n+1)+2` -/
def P5914624257297615097.Spec : Prop :=
  ∀ n, P5914624257297615097.a n = A187107 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5914624257297615097.correct : P5914624257297615097.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187107] [A187107.P5914624257297615097.a, A187107.P763811221868216661.a] [A157729, A157729.P2013707109334832467.a, A000045, A000045.P11838749114346432762.a]

end A187107

/-! ## A187107.P15001056416949471578

`A157727(n+1)+3`
-/

namespace A187107.P15001056416949471578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157727 (n + 1) + 3

end

end A187107.P15001056416949471578

namespace A187107

/-- `A157727(n+1)+3` -/
def P15001056416949471578.Spec : Prop :=
  ∀ n, P15001056416949471578.a n = A187107 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15001056416949471578.correct : P15001056416949471578.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187107] [A187107.P15001056416949471578.a, A187107.P763811221868216661.a] [A157727, A157727.P751779701380853510.a, A000045, A000045.P11838749114346432762.a]

end A187107

/-! ## A187107.P7903565550466990044

`A157726(n+1)+4`
-/

namespace A187107.P7903565550466990044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157726 (n + 1) + 4

end

end A187107.P7903565550466990044

namespace A187107

/-- `A157726(n+1)+4` -/
def P7903565550466990044.Spec : Prop :=
  ∀ n, P7903565550466990044.a n = A187107 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7903565550466990044.correct : P7903565550466990044.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187107] [A187107.P7903565550466990044.a, A187107.P763811221868216661.a] [A157726, A157726.P7037374530455403318.a, A000045, A000045.P11838749114346432762.a]

end A187107

/-! ## A187107.P9547824986732862863

`A157725(n+1)+5`
-/

namespace A187107.P9547824986732862863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157725 (n + 1) + 5

end

end A187107.P9547824986732862863

namespace A187107

/-- `A157725(n+1)+5` -/
def P9547824986732862863.Spec : Prop :=
  ∀ n, P9547824986732862863.a n = A187107 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9547824986732862863.correct : P9547824986732862863.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187107] [A187107.P9547824986732862863.a, A187107.P763811221868216661.a] [A157725, A157725.P13486500630838488650.a, A000045, A000045.P11838749114346432762.a]

end A187107

/-! ## A187107.P9649449144179545581

`A001611(n+1)+6`
-/

namespace A187107.P9649449144179545581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 (n + 1) + 6

end

end A187107.P9649449144179545581

namespace A187107

/-- `A001611(n+1)+6` -/
def P9649449144179545581.Spec : Prop :=
  ∀ n, P9649449144179545581.a n = A187107 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9649449144179545581.correct : P9649449144179545581.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187107] [A187107.P9649449144179545581.a, A187107.P763811221868216661.a] [A001611, A001611.P16593652898942925329.a, A000045, A000045.P11838749114346432762.a]

end A187107

/-! ## A187107.P3654487305677280077

`A000071(n+1)+8`
-/

namespace A187107.P3654487305677280077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1) + 8

end

end A187107.P3654487305677280077

namespace A187107

/-- `A000071(n+1)+8` -/
def P3654487305677280077.Spec : Prop :=
  ∀ n, P3654487305677280077.a n = A187107 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3654487305677280077.correct : P3654487305677280077.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187107] [A187107.P3654487305677280077.a, A187107.P763811221868216661.a] [A000071, A000071.P17543778731970887199.a, A000045, A000045.P11838749114346432762.a]

end A187107

/-! ## A187107.P268640344974981822

`A212804(n+2)+7`
-/

namespace A187107.P268640344974981822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (n + 2) + 7

end

end A187107.P268640344974981822

namespace A187107

/-- `A212804(n+2)+7` -/
def P268640344974981822.Spec : Prop :=
  ∀ n, P268640344974981822.a n = A187107 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P268640344974981822.correct : P268640344974981822.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187107] [A187107.P268640344974981822.a, A187107.P763811221868216661.a] [A212804, A212804.P11720252403142705008.a]

end A187107

/-! ## A187107.P5694468273259857386

`A324969(n+2)+7`
-/

namespace A187107.P5694468273259857386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324969 (n + 2) + 7

end

end A187107.P5694468273259857386

namespace A187107

/-- `A324969(n+2)+7` -/
def P5694468273259857386.Spec : Prop :=
  ∀ n, P5694468273259857386.a n = A187107 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5694468273259857386.correct : P5694468273259857386.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187107] [A187107.P5694468273259857386.a, A187107.P763811221868216661.a] [A324969, A324969.P8796886275033153302.a]

end A187107

/-! ## A187107.P9841414659475988576

`A079977(2*n)+7`
-/

namespace A187107.P9841414659475988576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079977 (2 * n) + 7

end

end A187107.P9841414659475988576

namespace A187107

/-- `A079977(2*n)+7` -/
def P9841414659475988576.Spec : Prop :=
  ∀ n, P9841414659475988576.a n = A187107 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9841414659475988576.correct : P9841414659475988576.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187107] [A187107.P9841414659475988576.a, A187107.P763811221868216661.a] [A079977, A079977.P5176003512458126171.a]

end A187107

/-! ## A187107.P2065617529746437222

`7-A152163(n+3)`
-/

namespace A187107.P2065617529746437222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 - A152163 (n + 3)

end

end A187107.P2065617529746437222

namespace A187107

/-- `7-A152163(n+3)` -/
def P2065617529746437222.Spec : Prop :=
  ∀ n, P2065617529746437222.a n = A187107 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2065617529746437222.correct : P2065617529746437222.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187107] [A187107.P2065617529746437222.a, A187107.P763811221868216661.a] [A152163, A152163.P15912959983015136417.a]

end A187107

/-! ## A187107.P14319707916324671043

`A226649(2*n)+8`
-/

namespace A187107.P14319707916324671043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226649 (2 * n) + 8

end

end A187107.P14319707916324671043

namespace A187107

/-- `A226649(2*n)+8` -/
def P14319707916324671043.Spec : Prop :=
  ∀ n, P14319707916324671043.a n = A187107 (n + 1)

end A187107

/-!
# A187108: Odd numbers not in the trajectory of a smaller number under the Collatz (3x+1) iteration.

The programs for A187108, there is no canonical definition to state claims against.
-/

/-! ## A187108.P15873474263173212495

`record[A070167(or(1, n))]`
-/

namespace A187108.P15873474263173212495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070167 (Nat.lor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187108.P15873474263173212495

/-! ## A187108.P3980552215725809729

`record[A070167(Δ[n²])]`
-/

namespace A187108.P3980552215725809729
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070167 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187108.P3980552215725809729

/-! ## A187108.P7375650145529211854

`eq[n, A070167(xor(1, n)+1)]`
-/

namespace A187108.P7375650145529211854
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070167 (Nat.xor 1 n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A187108.P7375650145529211854

/-! ## A187108.P11830105806049168346

`∩[A061641(n+1), Δ[n²]]`
-/

namespace A187108.P11830105806049168346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061641 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A187108.P11830105806049168346

/-! ## A187108.P11680243956439165760

`∩[A177729(n+1), Δ[n²]]`
-/

namespace A187108.P11680243956439165760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177729 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A187108.P11680243956439165760

/-! ## A187108.P4367539741908882427

`sqrt(record[A070167(2*n+1)²])`
-/

namespace A187108.P4367539741908882427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070167 (2 * n + 1) ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℝ)

end

end A187108.P4367539741908882427

/-! ## A187108.P11922803459578142532

`a(n-1)+2*A193865(n)` with `a(0)=1`
-/

namespace A187108.P11922803459578142532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 2 * A193865 n

end

end A187108.P11922803459578142532

/-! ## A187108.P2403637320528512744

`record[A070167(n+1)/(-1)^n]`
-/

namespace A187108.P2403637320528512744
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A070167 (n + 1) : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187108.P2403637320528512744

/-! ## A187108.P2050571311924825705

`lt[A222617(n+1), (-1)^n]+1`
-/

namespace A187108.P2050571311924825705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222617 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A187108.P2050571311924825705

/-! ## A187108.P3855647912705595125

`lt[val(n+1, 2), A222118(n+1)]+1`
-/

namespace A187108.P3855647912705595125
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222118 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A187108.P3855647912705595125

/-!
# A187112: a(n) = cube root of the largest proper divisor of A187104(n).

The programs for A187112, there is no canonical definition to state claims against.
-/

/-! ## A187112.P12106768231286377806

`A048766(A032742(A187104(n+1)))`
-/

namespace A187112.P12106768231286377806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A032742 (A187104 (n + 1)).toNat).toNat

end

end A187112.P12106768231286377806

/-! ## A187112.P861847063101459095

`A053150(A187104(n+1)/A187128(n+1))`
-/

namespace A187112.P861847063101459095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053150 (SequenceMachineLib.roundAway ((A187104 (n + 1) : ℚ) / (A187128 (n + 1) : ℚ))).toNat

end

end A187112.P861847063101459095

/-! ## A187112.P434660831190123513

`A134914(A187104(n+1)/A187128(n+1))`
-/

namespace A187112.P434660831190123513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134914 (SequenceMachineLib.roundAway ((A187104 (n + 1) : ℚ) / (A187128 (n + 1) : ℚ))).toNat

end

end A187112.P434660831190123513

/-! ## A187112.P7908300127000404400

`A053150(A187104(n+1))`
-/

namespace A187112.P7908300127000404400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053150 (A187104 (n + 1)).toNat

end

end A187112.P7908300127000404400

/-! ## A187112.P14743416979875778904

`A331245(A118258(n+2))`
-/

namespace A187112.P14743416979875778904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331245 (A118258 (n + 2)).toNat

end

end A187112.P14743416979875778904

/-!
# A187113: Primes of the form abcdabcd..abcda.

The programs for A187113, the canonical program `A187113.P11109198850881865142` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187113 has offset 1).

The definition of A187113 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 175 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187113.P16732625250580021510

`p?[A301478(A017281(n+2))]`
-/

namespace A187113.P16732625250580021510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301478 (A017281 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A187113.P16732625250580021510

namespace A187113

/-- `p?[A301478(A017281(n+2))]` -/
def P16732625250580021510.Spec : Prop :=
  ∀ n, P16732625250580021510.a n = A187113 (n + 1)

end A187113

/-! ## A187113.P12038355207807211967

`p?[A301478(A017329(n)+16)]`
-/

namespace A187113.P12038355207807211967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301478 (A017329 n + 16).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A187113.P12038355207807211967

namespace A187113

/-- `p?[A301478(A017329(n)+16)]` -/
def P12038355207807211967.Spec : Prop :=
  ∀ n, P12038355207807211967.a n = A187113 (n + 1)

end A187113

/-! ## A187113.P2960200972465462343

`p?[A301478(A084967(n+1)-4)]`
-/

namespace A187113.P2960200972465462343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301478 (A084967 (n + 1) - 4).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A187113.P2960200972465462343

namespace A187113

/-- `p?[A301478(A084967(n+1)-4)]` -/
def P2960200972465462343.Spec : Prop :=
  ∀ n, P2960200972465462343.a n = A187113 (n + 1)

end A187113

/-! ## A187113.P3564139059544485701

`filter[A301478(A084967(n+1)-4), A001222(#)]`
-/

namespace A187113.P3564139059544485701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301478 (A084967 (n + 1) - 4).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001222 (f1 j).toNat = 1) n)

end

end A187113.P3564139059544485701

namespace A187113

/-- `filter[A301478(A084967(n+1)-4), A001222(#)]` -/
def P3564139059544485701.Spec : Prop :=
  ∀ n, P3564139059544485701.a n = A187113 (n + 1)

end A187113

/-! ## A187113.P11109198850881865142

`p?[A034837(10*(n+1))]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A187113

/-- `p?[A034837(10*(n+1))]` -/
def P11109198850881865142.Spec : Prop :=
  ∀ n, P11109198850881865142.a n = A187113 (n + 1)

theorem P11109198850881865142.correct : P11109198850881865142.Spec := by
  intro n
  simp only [A187113, Nat.add_sub_cancel]

end A187113

/-!
# A187116: A diagonal of triangle A187115.

The programs for A187116, there is no canonical definition to state claims against.
-/

/-! ## A187116.P5842998233819467005

`A187115(C(3+n, 2))`
-/

namespace A187116.P5842998233819467005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187115 (Nat.choose (3 + n) 2)

end

end A187116.P5842998233819467005

/-! ## A187116.P3908314494768257800

`record[A187115(A333531(n+1))]`
-/

namespace A187116.P3908314494768257800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187115 (A333531 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187116.P3908314494768257800

/-! ## A187116.P5937629731452023045

`record[A187115(A198455(n+1)+1)]`
-/

namespace A187116.P5937629731452023045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187115 (A198455 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187116.P5937629731452023045

/-! ## A187116.P12365995428905400520

`record[gcd(A008290(n), A187115(n+2))]`
-/

namespace A187116.P12365995428905400520
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008290 n) (A187115 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187116.P12365995428905400520

/-!
# A187117: A diagonal of triangle A187115.

The programs for A187117, there is no canonical definition to state claims against.
-/

/-! ## A187117.P3136740471282618794

`A187115(∑[n+3]+2)`
-/

namespace A187117.P3136740471282618794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187115 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A187117.P3136740471282618794

/-! ## A187117.P11505662684658327352

`record[A187115(A198455(n+1))]`
-/

namespace A187117.P11505662684658327352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187115 (A198455 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187117.P11505662684658327352

/-! ## A187117.P7348465117608548660

`record[A187115(n+2)/A114422(n+2)]`
-/

namespace A187117.P7348465117608548660
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A187115 (n + 2) : ℚ) / (A114422 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187117.P7348465117608548660

/-! ## A187117.P15192450558256723906

`record[A187115(n+2)/A135080(n+2)]`
-/

namespace A187117.P15192450558256723906
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A187115 (n + 2) : ℚ) / (A135080 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187117.P15192450558256723906

/-!
# A187118: Rows sums of triangle A187115.

The programs for A187118, there is no canonical definition to state claims against.
-/

/-! ## A187118.P17667109285613483438

`xor(lt[∑{e}[n, #], 2]+n+1, A105514(6^n+8^n+1))`
-/

namespace A187118.P17667109285613483438
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (SequenceMachineLib.nth (fun j => f1 j < f3 j) n + (n + 1) : ℤ) (A105514 (6 ^ n + (8 ^ n + 1)))

end

end A187118.P17667109285613483438

/-!
# A187119: G.f. A(x) satisfies: [x^(m+2)] A(F^m(x)) = 0 for m>0 where F^m(x) denotes the m-th iteration of F(x) = x+x^2 with F^0(x)=x.

The programs for A187119, there is no canonical definition to state claims against.
-/

/-! ## A187119.P145468857251504825

`A126930(n)*A271168(A063886(n))`
-/

namespace A187119.P145468857251504825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126930 n * A271168 (A063886 n).toNat

end

end A187119.P145468857251504825

/-! ## A187119.P6201722439461201881

`A116637(A062934(n+1))*A126930(n)`
-/

namespace A187119.P6201722439461201881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116637 (A062934 (n + 1)).toNat * A126930 n

end

end A187119.P6201722439461201881

/-!
# A187120: Triangle, read by rows, where row n equals the coefficients of y^k in R_{n-1}(y+y^2) for k=3..n, where R_n(y) is the n-th row polynomial in y for n>=3 with R_3(y)=y^3.

The programs for A187120, there is no canonical definition to state claims against.
-/

/-! ## A187120.P8592455509288503535

`A114886(A193091(n))`
-/

namespace A187120.P8592455509288503535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114886 (A193091 n).toNat

end

end A187120.P8592455509288503535

/-! ## A187120.P5588918393455656973

`A346125(A071949(n))`
-/

namespace A187120.P5588918393455656973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346125 (A071949 n).toNat

end

end A187120.P5588918393455656973

/-! ## A187120.P16600347466498124349

`A383846(A363419(n))`
-/

namespace A187120.P16600347466498124349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383846 (A363419 n).toNat

end

end A187120.P16600347466498124349

/-! ## A187120.P13681072696750949909

`A130695(A212267(n+1))`
-/

namespace A187120.P13681072696750949909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130695 (A212267 (n + 1)).toNat

end

end A187120.P13681072696750949909

/-! ## A187120.P10658983187057849920

`A334966(A193091(n)+1)`
-/

namespace A187120.P10658983187057849920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334966 (A193091 n + 1).toNat

end

end A187120.P10658983187057849920

/-!
# A187121: A diagonal of triangle A187120.

The programs for A187121, there is no canonical definition to state claims against.
-/

/-! ## A187121.P12561167483062275527

`A187120(∑[n+2]+2)`
-/

namespace A187121.P12561167483062275527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187120 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A187121.P12561167483062275527

/-! ## A187121.P2889438713211454578

`record[A187120(A198468(n+1))]`
-/

namespace A187121.P2889438713211454578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187120 (A198468 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187121.P2889438713211454578

/-! ## A187121.P15069872765645787919

`record[A097807(n)*A187120(n+4)]`
-/

namespace A187121.P15069872765645787919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097807 n * A187120 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187121.P15069872765645787919

/-! ## A187121.P8714216403901315005

`record[gcd(A008290(n), A187120(n+3))]`
-/

namespace A187121.P8714216403901315005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008290 n) (A187120 (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187121.P8714216403901315005

/-!
# A187122: A diagonal of triangle A187120.

The programs for A187122, there is no canonical definition to state claims against.
-/

/-! ## A187122.P2572709437579853692

`A187120(C(4+n, 2))`
-/

namespace A187122.P2572709437579853692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187120 (Nat.choose (4 + n) 2)

end

end A187122.P2572709437579853692

/-! ## A187122.P2981161148097860570

`record[char[A055998(n)]*A187120(n+3)]`
-/

namespace A187122.P2981161148097860570
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055998 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A187120 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187122.P2981161148097860570

/-!
# A187123: Row sums of triangle A187120.

The programs for A187123, there is no canonical definition to state claims against.
-/

/-! ## A187123.P2913793619073805883

`A271980(A005520(∑[comp[n²]]))`
-/

namespace A187123.P2913793619073805883
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271980 (A005520 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A187123.P2913793619073805883

/-!
# A187126: Triangular numbers k*(k+1)/2 mod 1000, sorted and uniqued.

The programs for A187126, there is no canonical definition to state claims against.
-/

/-! ## A187126.P5148828176419576703

`eq[A010874(n)^A133819(n+1), A010874(n)]`
-/

namespace A187126.P5148828176419576703
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010874 n : ℚ) ^ (A133819 (n + 1) : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010874 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℚ)) n

end

end A187126.P5148828176419576703

/-! ## A187126.P5502954629743459525

`A187127(comp[25*n])`
-/

namespace A187126.P5502954629743459525
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  25 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187127 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A187126.P5502954629743459525

/-! ## A187126.P5556634790561597468

`∩[A038129(n), A187127(n+1)]`
-/

namespace A187126.P5556634790561597468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038129 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187127 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A187126.P5556634790561597468

/-! ## A187126.P5159576658497721625

`lt[A099573(n), A255051(A033437(2*(n+2)))]`
-/

namespace A187126.P5159576658497721625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099573 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255051 (A033437 (2 * (n + 2))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A187126.P5159576658497721625

/-!
# A187127: Triangular numbers k*(k+1)/2 mod 100, sorted and uniqued.

The programs for A187127, there is no canonical definition to state claims against.
-/

/-! ## A187127.P16563098459239403212

`∪[∑[gcd(2, n)²]-4, A016885(5*n)]`
-/

namespace A187127.P16563098459239403212
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 4

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016885 (5 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A187127.P16563098459239403212

/-! ## A187127.P14668069299672780759

`A068125(lt[3, A174254(n+4)])`
-/

namespace A187127.P14668069299672780759
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174254 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068125 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A187127.P14668069299672780759

/-! ## A187127.P9740526986379539866

`∪[A008524(n), A187126(n+1)]`
-/

namespace A187127.P9740526986379539866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008524 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187126 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A187127.P9740526986379539866

/-! ## A187127.P4245926737233326749

`∪[A042342(n), A187126(n+1)]`
-/

namespace A187127.P4245926737233326749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042342 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187126 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A187127.P4245926737233326749

/-! ## A187127.P14918118385434783623

`∪[A042344(n), A187126(n+1)]`
-/

namespace A187127.P14918118385434783623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042344 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187126 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A187127.P14918118385434783623

/-!
# A187128: a(n) = the least proper divisor of A187104(n) (Numbers with property that the largest proper divisor is a cube).

The programs for A187128, there is no canonical definition to state claims against.
-/

/-! ## A187128.P12929562710154417400

`A020639(∏{p}[A187104(1+n), #])`
-/

namespace A187128.P12929562710154417400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187104 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A187128.P12929562710154417400

/-! ## A187128.P9328397680260041460

`A028233(∏{p}[A187104(n+1), #])`
-/

namespace A187128.P9328397680260041460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187104 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028233 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A187128.P9328397680260041460

/-! ## A187128.P6022975362285047345

`A187104(n+1)/A187112(n+1)^3`
-/

namespace A187128.P6022975362285047345
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A187104 (n + 1) : ℚ) / (A187112 (n + 1) ^ 3 : ℚ)

end

end A187128.P6022975362285047345

/-! ## A187128.P7959733821645096695

`A187104(n+1)/A000578(A187112(n+1))`
-/

namespace A187128.P7959733821645096695
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A187104 (n + 1) : ℚ) / (A000578 (A187112 (n + 1)).toNat : ℚ)

end

end A187128.P7959733821645096695

/-! ## A187128.P1621293207439316813

`A007913(A187104(n+1)/A187112(n+1))`
-/

namespace A187128.P1621293207439316813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (SequenceMachineLib.roundAway ((A187104 (n + 1) : ℚ) / (A187112 (n + 1) : ℚ))).toNat

end

end A187128.P1621293207439316813

/-! ## A187128.P8476501890610061601

`A107286(A187104(n+1)/A187112(n+1))`
-/

namespace A187128.P8476501890610061601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107286 (SequenceMachineLib.roundAway ((A187104 (n + 1) : ℚ) / (A187112 (n + 1) : ℚ))).toNat

end

end A187128.P8476501890610061601

/-! ## A187128.P9899782381885724116

`A020639(A187104(n+1))`
-/

namespace A187128.P9899782381885724116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A187104 (n + 1)).toNat

end

end A187128.P9899782381885724116

/-!
# A187129: Consider all pairs of primes (p,q) with p+q = 2n, p <= q; a(n) is the sum of all the q's.

The programs for A187129, the canonical program `A187129.P10324479693814666476` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187129 has offset 2).

The definition of A187129 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187129.P17884413600179392671

`A008472(A362640(n+2))`
-/

namespace A187129.P17884413600179392671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (A362640 (n + 2)).toNat

end

end A187129.P17884413600179392671

namespace A187129

/-- `A008472(A362640(n+2))` -/
def P17884413600179392671.Spec : Prop :=
  ∀ n, P17884413600179392671.a n = A187129 (n + 2)

end A187129

/-! ## A187129.P10324479693814666476

`A187619(n+2)+A185297(n+2)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A187129

/-- `A187619(n+2)+A185297(n+2)` -/
def P10324479693814666476.Spec : Prop :=
  ∀ n, P10324479693814666476.a n = A187129 (n + 2)

theorem P10324479693814666476.correct : P10324479693814666476.Spec := by
  intro n
  simp only [A187129, Nat.add_sub_cancel]

end A187129

/-! ## A187129.P12991676807630508080

`A226237(n+2)-A185297(n+2)`
-/

namespace A187129.P12991676807630508080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226237 (n + 2) - A185297 (n + 2)

end

end A187129.P12991676807630508080

namespace A187129

/-- `A226237(n+2)-A185297(n+2)` -/
def P12991676807630508080.Spec : Prop :=
  ∀ n, P12991676807630508080.a n = A187129 (n + 2)

end A187129

/-! ## A187129.P1207792026622632839

`A185297(n+2)+Δ[A279726(n+1)]`
-/

namespace A187129.P1207792026622632839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279726 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185297 (n + 2) + (f1 (n + 1) - f1 n)

end

end A187129.P1207792026622632839

namespace A187129

/-- `A185297(n+2)+Δ[A279726(n+1)]` -/
def P1207792026622632839.Spec : Prop :=
  ∀ n, P1207792026622632839.a n = A187129 (n + 2)

end A187129

/-! ## A187129.P2449289627890820911

`(A226237(n+2)+A187619(n+2))/2`
-/

namespace A187129.P2449289627890820911
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A226237 (n + 2) + A187619 (n + 2) : ℚ) / 2

end

end A187129.P2449289627890820911

namespace A187129

/-- `(A226237(n+2)+A187619(n+2))/2` -/
def P2449289627890820911.Spec : Prop :=
  ∀ n, P2449289627890820911.a n = (A187129 (n + 2) : ℚ)

end A187129

/-! ## A187129.P88145588696791162

`A185297(n+2)+A279726(n+2)-A279726(n+1)`
-/

namespace A187129.P88145588696791162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185297 (n + 2) + (A279726 (n + 2) - A279726 (n + 1))

end

end A187129.P88145588696791162

namespace A187129

/-- `A185297(n+2)+A279726(n+2)-A279726(n+1)` -/
def P88145588696791162.Spec : Prop :=
  ∀ n, P88145588696791162.a n = A187129 (n + 2)

end A187129

/-! ## A187129.P7662015066327332907

`A355196(2*(n+3))`
-/

namespace A187129.P7662015066327332907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355196 (2 * (n + 3))

end

end A187129.P7662015066327332907

namespace A187129

/-- `A355196(2*(n+3))` -/
def P7662015066327332907.Spec : Prop :=
  ∀ n, P7662015066327332907.a n = A187129 (n + 2)

end A187129

/-! ## A187129.P2618625914067607199

`A187619(n+2)+A004526(A226237(n+2)-A187619(n+2))`
-/

namespace A187129.P2618625914067607199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187619 (n + 2) + A004526 (A226237 (n + 2) - A187619 (n + 2)).toNat

end

end A187129.P2618625914067607199

namespace A187129

/-- `A187619(n+2)+A004526(A226237(n+2)-A187619(n+2))` -/
def P2618625914067607199.Spec : Prop :=
  ∀ n, P2618625914067607199.a n = A187129 (n + 2)

end A187129

/-! ## A187129.P13115059883091855651

`A110654(A226237(n+2)+A187619(n+2))`
-/

namespace A187129.P13115059883091855651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A226237 (n + 2) + A187619 (n + 2)).toNat

end

end A187129.P13115059883091855651

namespace A187129

/-- `A110654(A226237(n+2)+A187619(n+2))` -/
def P13115059883091855651.Spec : Prop :=
  ∀ n, P13115059883091855651.a n = A187129 (n + 2)

end A187129

/-!
# A187131: Numerator of probability that the height of a rooted random binary tree is n.

The programs for A187131, the canonical program `A187131.P9181800046760726140` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187131 has offset 0).

The definition of A187131 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A187131.P9181800046760726140

`A076628(n+1)²`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A187131

/-- `A076628(n+1)²` -/
def P9181800046760726140.Spec : Prop :=
  ∀ n, P9181800046760726140.a n = A187131 n

theorem P9181800046760726140.correct : P9181800046760726140.Spec := by
  intro n
  simp only [A187131]

end A187131

/-! ## A187131.P267853397903431596

`∏[A100441(n+1)²]`
-/

namespace A187131.P267853397903431596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100441 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A187131.P267853397903431596

namespace A187131

/-- `∏[A100441(n+1)²]` -/
def P267853397903431596.Spec : Prop :=
  ∀ n, P267853397903431596.a n = A187131 n

end A187131

/-! ## A187131.P13641153998364073956

`(A001146(n)-A100441(n+2))²`
-/

namespace A187131.P13641153998364073956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001146 n - A100441 (n + 2)) ^ 2

end

end A187131.P13641153998364073956

namespace A187131

/-- `(A001146(n)-A100441(n+2))²` -/
def P13641153998364073956.Spec : Prop :=
  ∀ n, P13641153998364073956.a n = A187131 n

end A187131

/-! ## A187131.P15447645621260022119

`A076628(n+1)^A000040(A096751(n))`
-/

namespace A187131.P15447645621260022119
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076628 (n + 1) : ℚ) ^ (A000040 (A096751 n).toNat : ℤ)

end

end A187131.P15447645621260022119

namespace A187131

/-- `A076628(n+1)^A000040(A096751(n))` -/
def P15447645621260022119.Spec : Prop :=
  ∀ n, P15447645621260022119.a n = (A187131 n : ℚ)

end A187131

/-!
# A187132: Number of (n+1)X(n+1) 0..2 arrays with every 2X2 subblock trace equal to exactly one or two horizontal and vertical neighbor 2X2 subblock traces.

The programs for A187132, there is no canonical definition to state claims against.
-/

/-! ## A187132.P13038315844290568647

`A187140(∑[4*n]+1)`
-/

namespace A187132.P13038315844290568647
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187140 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A187132.P13038315844290568647

/-!
# A187133: Number of (n+1)X3 0..2 arrays with every 2X2 subblock trace equal to exactly one or two horizontal and vertical neighbor 2X2 subblock traces.

The programs for A187133, there is no canonical definition to state claims against.
-/

/-! ## A187133.P9967684740312422179

`A187140(∑[n+1]+2)`
-/

namespace A187133.P9967684740312422179
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187140 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A187133.P9967684740312422179

/-! ## A187133.P7613283186400025812

`record[A187140(A133263(∑{e}[n+1, #]+1))]`
-/

namespace A187133.P7613283186400025812
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187140 (A133263 (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187133.P7613283186400025812

/-! ## A187133.P11662319739779845814

`record[root(A187140(n+2), A305059(n+4))]`
-/

namespace A187133.P11662319739779845814
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A187140 (n + 2) : ℝ) ^ (1 / (A305059 (n + 4) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187133.P11662319739779845814

/-!
# A187134: Number of (n+1)X4 0..2 arrays with every 2X2 subblock trace equal to exactly one or two horizontal and vertical neighbor 2X2 subblock traces.

The programs for A187134, there is no canonical definition to state claims against.
-/

/-! ## A187134.P12918115634752590824

`A187140(∑[n+2]+4)`
-/

namespace A187134.P12918115634752590824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187140 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A187134.P12918115634752590824

/-!
# A187135: Number of (n+1)X5 0..2 arrays with every 2X2 subblock trace equal to exactly one or two horizontal and vertical neighbor 2X2 subblock traces.

The programs for A187135, there is no canonical definition to state claims against.
-/

/-! ## A187135.P8337846427024942443

`A187140(A374004(n+1))`
-/

namespace A187135.P8337846427024942443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187140 (A374004 (n + 1)).toNat

end

end A187135.P8337846427024942443

/-! ## A187135.P1747687305226264665

`A187140(A141214(n+1))`
-/

namespace A187135.P1747687305226264665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187140 (A141214 (n + 1)).toNat

end

end A187135.P1747687305226264665

/-!
# A187136: Number of (n+1)X6 0..2 arrays with every 2X2 subblock trace equal to exactly one or two horizontal and vertical neighbor 2X2 subblock traces.

The programs for A187136, there is no canonical definition to state claims against.
-/

/-! ## A187136.P253108245583995467

`A187140(A374005(n+1))`
-/

namespace A187136.P253108245583995467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187140 (A374005 (n + 1)).toNat

end

end A187136.P253108245583995467

/-!
# A187137: Number of (n+1)X7 0..2 arrays with every 2X2 subblock trace equal to exactly one or two horizontal and vertical neighbor 2X2 subblock traces.

The programs for A187137, there is no canonical definition to state claims against.
-/

/-! ## A187137.P14389337237643470048

`A187140(A374007(n+1))`
-/

namespace A187137.P14389337237643470048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187140 (A374007 (n + 1)).toNat

end

end A187137.P14389337237643470048

/-!
# A187138: Number of (n+1)X8 0..2 arrays with every 2X2 subblock trace equal to exactly one or two horizontal and vertical neighbor 2X2 subblock traces.

The programs for A187138, there is no canonical definition to state claims against.
-/

/-! ## A187138.P9727891917698155280

`A187140(A374008(n+1))`
-/

namespace A187138.P9727891917698155280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187140 (A374008 (n + 1)).toNat

end

end A187138.P9727891917698155280

/-!
# A187139: Number of (n+1)X9 0..2 arrays with every 2X2 subblock trace equal to exactly one or two horizontal and vertical neighbor 2X2 subblock traces.

The programs for A187139, there is no canonical definition to state claims against.
-/

/-! ## A187139.P5350064702284858929

`A187140(eq[7, A193592(n)])`
-/

namespace A187139.P5350064702284858929
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187140 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A187139.P5350064702284858929

/-!
# A187147: McKay-Thompson series of class 12B for the Monster group with a(0) = -4.

The programs for A187147, there is no canonical definition to state claims against.
-/

/-! ## A187147.P3180902071172097577

`∑{#}[n, A062243(#)*A062243(n-#)]`
-/

namespace A187147.P3180902071172097577
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A062243 k * A062243 (n - k)

end

end A187147.P3180902071172097577

/-!
# A187149: Expansion of psi(-x)^4 * chi(-x^2)^2 in powers of x where psi(), chi() are Ramanujan theta functions.

The programs for A187149, there is no canonical definition to state claims against.
-/

/-! ## A187149.P13708586828246867878

`(-1)^n*A106508(n)`
-/

namespace A187149.P13708586828246867878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A106508 n

end

end A187149.P13708586828246867878

/-! ## A187149.P12532147254929769068

`∑{#}[n, A143377(#)*A143377(n-#)]`
-/

namespace A187149.P12532147254929769068
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A143377 k * A143377 (n - k)

end

end A187149.P12532147254929769068

/-! ## A187149.P11550530796848740589

`A106508(n)*A165326(n+1)`
-/

namespace A187149.P11550530796848740589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106508 n * A165326 (n + 1)

end

end A187149.P11550530796848740589

/-! ## A187149.P15892884497216890190

`A106508(n)*A309873(n+1)`
-/

namespace A187149.P15892884497216890190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106508 n * A309873 (n + 1)

end

end A187149.P15892884497216890190

/-! ## A187149.P12959902270137193230

`A106508(n)*A332814(A000040(n+1))`
-/

namespace A187149.P12959902270137193230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106508 n * A332814 (A000040 (n + 1)).toNat

end

end A187149.P12959902270137193230

/-! ## A187149.P7384344970979724914

`A106508(n)/A300508(A007814(n+1))`
-/

namespace A187149.P7384344970979724914
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A106508 n : ℚ) / (A300508 (A007814 (n + 1)).toNat : ℚ)

end

end A187149.P7384344970979724914

/-! ## A187149.P11054915475514760772

`A106508(n)/A010815(A005449(n))`
-/

namespace A187149.P11054915475514760772
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A106508 n : ℚ) / (A010815 (A005449 n).toNat : ℚ)

end

end A187149.P11054915475514760772

/-!
# A187150: Expansion of psi(-x)^4 / chi(-x)^2 in powers of x where psi(), chi() are Ramanujan theta functions.

The programs for A187150, there is no canonical definition to state claims against.
-/

/-! ## A187150.P15081550557791205966

`A187076(Δ[n²])/4`
-/

namespace A187150.P15081550557791205966
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A187076 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 4

end

end A187150.P15081550557791205966

/-! ## A187150.P13776097259614883741

`-(A000727(2*n+1)/4)`
-/

namespace A187150.P13776097259614883741
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((A000727 (2 * n + 1) : ℚ) / 4)

end

end A187150.P13776097259614883741

/-! ## A187150.P16210355131619455816

`A187149(4*n+2)/4`
-/

namespace A187150.P16210355131619455816
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A187149 (4 * n + 2) : ℚ) / 4

end

end A187150.P16210355131619455816

/-! ## A187150.P6118047748529446873

`∑{#}[n, A143379(#)*A143379(n-#)]`
-/

namespace A187150.P6118047748529446873
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A143379 k * A143379 (n - k)

end

end A187150.P6118047748529446873

/-! ## A187150.P8841468987965276203

`A106508(4*n+2)/4`
-/

namespace A187150.P8841468987965276203
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A106508 (4 * n + 2) : ℚ) / 4

end

end A187150.P8841468987965276203

/-!
# A187151: Number of walks of length n starting at origin and ending in first quadrant on a square lattice.

The programs for A187151, the canonical program `A187151.P13703592292862614707` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187151 has offset 0).

The definition of A187151 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187151.P13703592292862614707

`A186648(n)+A000984(n)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A187151

/-- `A186648(n)+A000984(n)` -/
def P13703592292862614707.Spec : Prop :=
  ∀ n, P13703592292862614707.a n = A187151 n

theorem P13703592292862614707.correct : P13703592292862614707.Spec := by
  intro n
  simp only [A187151]

end A187151

/-! ## A187151.P739664071469645535

`A186648(n)+A001405(2*n)`
-/

namespace A187151.P739664071469645535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186648 n + A001405 (2 * n)

end

end A187151.P739664071469645535

namespace A187151

/-- `A186648(n)+A001405(2*n)` -/
def P739664071469645535.Spec : Prop :=
  ∀ n, P739664071469645535.a n = A187151 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P739664071469645535.correct : P739664071469645535.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187151] [A187151.P739664071469645535.a, A187151.P13703592292862614707.a] [A000984, A000984.P7946844122574426130.a, A001405, A001405.P5205018418992951678.a, A186648, A186648.P1074601965307673804.a, A264960, A264960.P11741081427978923992.f1, A264960.P11741081427978923992.a]

end A187151

/-! ## A187151.P11879586296372753471

`A186648(n)+(n+1)*A000108(n)`
-/

namespace A187151.P11879586296372753471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186648 n + (n + 1 : ℤ) * A000108 n

end

end A187151.P11879586296372753471

namespace A187151

/-- `A186648(n)+(n+1)*A000108(n)` -/
def P11879586296372753471.Spec : Prop :=
  ∀ n, P11879586296372753471.a n = A187151 n

end A187151

/-! ## A187151.P2736674623327452517

`A264960(n)-A186648(n)`
-/

namespace A187151.P2736674623327452517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264960 n - A186648 n

end

end A187151.P2736674623327452517

namespace A187151

/-- `A264960(n)-A186648(n)` -/
def P2736674623327452517.Spec : Prop :=
  ∀ n, P2736674623327452517.a n = A187151 n

end A187151

/-! ## A187151.P7812939470162083557

`(A264960(n)+A000984(n))/2`
-/

namespace A187151.P7812939470162083557
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A264960 n + A000984 n : ℚ) / 2

end

end A187151.P7812939470162083557

namespace A187151

/-- `(A264960(n)+A000984(n))/2` -/
def P7812939470162083557.Spec : Prop :=
  ∀ n, P7812939470162083557.a n = (A187151 n : ℚ)

end A187151

/-!
# A187153: Expansion of q * (psi(q) / psi(q^2)) / (psi(q^3) / psi(q^6))^3 in powers of q where psi() is a Ramanujan theta function.

The programs for A187153, there is no canonical definition to state claims against.
-/

/-! ## A187153.P6395995280334202055

`(-1)^n*A123649(n+1)`
-/

namespace A187153.P6395995280334202055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A123649 (n + 1)

end

end A187153.P6395995280334202055

/-! ## A187153.P5592854410908646495

`A123649(n+1)*A123725(2*n+1)/2`
-/

namespace A187153.P5592854410908646495
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123649 (n + 1) * A123725 (2 * n + 1) : ℚ) / 2

end

end A187153.P5592854410908646495

/-! ## A187153.P5747155554756707115

`A213265(1+n)`
-/

namespace A187153.P5747155554756707115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213265 (1 + n)

end

end A187153.P5747155554756707115

/-! ## A187153.P6309877152185461349

`A261321(n+1)/4`
-/

namespace A187153.P6309877152185461349
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A261321 (n + 1) : ℚ) / 4

end

end A187153.P6309877152185461349

/-! ## A187153.P16936488831140856361

`ratio[A213265(n)]*A213265(n)`
-/

namespace A187153.P16936488831140856361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213265 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ) * (A213265 n : ℚ)

end

end A187153.P16936488831140856361

/-! ## A187153.P965096384145426664

`A123649(n+1)/A261325(n)*A261446(n)`
-/

namespace A187153.P965096384145426664
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123649 (n + 1) : ℚ) / (A261325 n : ℚ) * (A261446 n : ℚ)

end

end A187153.P965096384145426664

/-! ## A187153.P7805538513491340550

`A123649(n+1)*A261325(n)/A261446(n)`
-/

namespace A187153.P7805538513491340550
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123649 (n + 1) * A261325 n : ℚ) / (A261446 n : ℚ)

end

end A187153.P7805538513491340550

/-! ## A187153.P9159846722965018558

`A187100(n+1)*A217771(n+1)/A261320(n+1)`
-/

namespace A187153.P9159846722965018558
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A187100 (n + 1) * A217771 (n + 1) : ℚ) / (A261320 (n + 1) : ℚ)

end

end A187153.P9159846722965018558

/-!
# A187154: Expansion of psi(x^4) / phi(-x) in powers of x where phi(), psi() are Ramanujan theta functions.

The programs for A187154, there is no canonical definition to state claims against.
-/

/-! ## A187154.P17276440711003410735

`abs(A210063(n))`
-/

namespace A187154.P17276440711003410735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A210063 n|

end

end A187154.P17276440711003410735

/-! ## A187154.P12032427064554916998

`A033999(n)*A210063(n)`
-/

namespace A187154.P12032427064554916998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A210063 n

end

end A187154.P12032427064554916998

/-! ## A187154.P6383614681672045606

`gcd(A000038(n), A210063(n))`
-/

namespace A187154.P6383614681672045606
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A210063 n)

end

end A187154.P6383614681672045606

/-! ## A187154.P193224637067779560

`lcm(A000034(n), A210063(n))`
-/

namespace A187154.P193224637067779560
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000034 n) (A210063 n)

end

end A187154.P193224637067779560

/-! ## A187154.P7401024767407030919

`A080015(n)/A210030(n)*A210063(n)`
-/

namespace A187154.P7401024767407030919
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080015 n : ℚ) / (A210030 n : ℚ) * (A210063 n : ℚ)

end

end A187154.P7401024767407030919

/-! ## A187154.P10987996550852747837

`A208856(2*n)`
-/

namespace A187154.P10987996550852747837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208856 (2 * n)

end

end A187154.P10987996550852747837

/-! ## A187154.P4217223382123689908

`A115671(Δ[n²])`
-/

namespace A187154.P4217223382123689908
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115671 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A187154.P4217223382123689908

/-! ## A187154.P9757177135753520126

`abs(A224216(Δ[n²]))`
-/

namespace A187154.P9757177135753520126
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A224216 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat|

end

end A187154.P9757177135753520126

/-! ## A187154.P15926228733165649141

`A080054(Δ[n²])/2`
-/

namespace A187154.P15926228733165649141
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080054 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A187154.P15926228733165649141

/-! ## A187154.P10571717151863271911

`abs(A245432(2*n+1))`
-/

namespace A187154.P10571717151863271911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A245432 (2 * n + 1)|

end

end A187154.P10571717151863271911

/-! ## A187154.P6067178332192799780

`abs(A080015(2*n+1)/2)`
-/

namespace A187154.P6067178332192799780
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A080015 (2 * n + 1) : ℚ) / 2|

end

end A187154.P6067178332192799780

/-! ## A187154.P3561179749313932328

`abs(A108494(2*n+1)/2)`
-/

namespace A187154.P3561179749313932328
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A108494 (2 * n + 1) : ℚ) / 2|

end

end A187154.P3561179749313932328

/-! ## A187154.P14854444084268177137

`abs(A210030(2*n+1)/2)`
-/

namespace A187154.P14854444084268177137
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A210030 (2 * n + 1) : ℚ) / 2|

end

end A187154.P14854444084268177137

/-! ## A187154.P4143809314288355027

`record[A115671(n+1)/A135517(n)]`
-/

namespace A187154.P4143809314288355027
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115671 (n + 1) : ℚ) / (A135517 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187154.P4143809314288355027

/-! ## A187154.P14009348529302520444

`lcm(A014709(n), A224216(2*n+1))`
-/

namespace A187154.P14009348529302520444
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A014709 n) (A224216 (2 * n + 1))

end

end A187154.P14009348529302520444

/-! ## A187154.P4172844830702132518

`lcm(A020985(n), A245432(2*n+1))`
-/

namespace A187154.P4172844830702132518
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A245432 (2 * n + 1))

end

end A187154.P4172844830702132518

/-! ## A187154.P13898903918756711879

`A210030(2*n+1)/A280560(n+1)`
-/

namespace A187154.P13898903918756711879
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A210030 (2 * n + 1) : ℚ) / (A280560 (n + 1) : ℚ)

end

end A187154.P13898903918756711879

/-! ## A187154.P3214859675773906707

`A057077(2*n)*A245432(2*n+1)`
-/

namespace A187154.P3214859675773906707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 (2 * n) * A245432 (2 * n + 1)

end

end A187154.P3214859675773906707

/-!
# A187155: T(n,k)=Number of n-step one space at a time bishop's tours on a kXk board summed over all starting positions.

The programs for A187155, there is no canonical definition to state claims against.
-/

/-! ## A187155.P17488961836064901443

`A187637(A043317(n+1))²`
-/

namespace A187155.P17488961836064901443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187637 (A043317 (n + 1)).toNat ^ 2

end

end A187155.P17488961836064901443

/-! ## A187155.P3033560218830548342

`A187637(A068634(n+1))²`
-/

namespace A187155.P3033560218830548342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187637 (A068634 (n + 1)).toNat ^ 2

end

end A187155.P3033560218830548342

/-! ## A187155.P8834743723087737021

`(A187637(n+1)%A338003(n+1))²`
-/

namespace A187155.P8834743723087737021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A187637 (n + 1)) (A338003 (n + 1)) ^ 2

end

end A187155.P8834743723087737021

/-! ## A187155.P6893777145184953321

`A187296(n+1)-A046080(A022186(n))`
-/

namespace A187155.P6893777145184953321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187296 (n + 1) - A046080 (A022186 n).toNat

end

end A187155.P6893777145184953321

/-! ## A187155.P11404999266811358663

`A187637(n+1)^A020639(A051041(n))`
-/

namespace A187155.P11404999266811358663
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A187637 (n + 1) : ℚ) ^ (A020639 (A051041 n).toNat : ℤ)

end

end A187155.P11404999266811358663

/-!
# A187156: Number of 3-step one space at a time bishop's tours on an n X n board summed over all starting positions.

The programs for A187156, the canonical program `A187156.P9473084626074256866` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187156 has offset 1).

The definition of A187156 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187156.P8945942340977927642

`ogf((20x^2+4x^3)/(1-3x+3x^2-x^3))`
-/

namespace A187156.P8945942340977927642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 20, 4] [1, -3, 3, -1] n

end

end A187156.P8945942340977927642

namespace A187156

/-- `ogf((20x^2+4x^3)/(1-3x+3x^2-x^3))` -/
def P8945942340977927642.Spec : Prop :=
  ∀ n, P8945942340977927642.a n = A187156 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8945942340977927642.correct : P8945942340977927642.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A187156, Nat.add_sub_cancel, A187156.P8945942340977927642.a, A187156.P9473084626074256866.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A187156

/-! ## A187156.P9473084626074256866

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=0, a(1)=0, a(2)=20, a(3)=64`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187156

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P9473084626074256866.Spec : Prop :=
  ∀ n, P9473084626074256866.a n = A187156 (n + 1)

theorem P9473084626074256866.correct : P9473084626074256866.Spec := by
  intro n
  simp only [A187156, Nat.add_sub_cancel]

end A187156

/-! ## A187156.P14341784109534710627

`∑[24+a(n-1)]` with `a(0)=0, a(1)=0, a(2)=20`
-/

namespace A187156.P14341784109534710627
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 20] fun n f1 =>
  24 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187156.P14341784109534710627

namespace A187156

/-- `∑[24+a(n-1)]` -/
def P14341784109534710627.Spec : Prop :=
  ∀ n, (P14341784109534710627.a n : ℤ) = A187156 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14341784109534710627.correct : P14341784109534710627.Spec := by
  sequence_tactic Tactics.keepers_merged [A187156] [A187156.P14341784109534710627.f1, A187156.P14341784109534710627.a, A187156.P9473084626074256866.a] []

end A187156

/-! ## A187156.P8708822340333540127

`record[lcm(2, n)²]-(2*n)²`
-/

namespace A187156.P8708822340333540127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) - ((2 * n) ^ 2 : ℤ)

end

end A187156.P8708822340333540127

namespace A187156

/-- `record[lcm(2, n)²]-(2*n)²` -/
def P8708822340333540127.Spec : Prop :=
  ∀ n, P8708822340333540127.a n = A187156 (n + 1)

end A187156

/-! ## A187156.P4664940388226689171

`lcm(2*(n-1)*(6*n-2), ceil(n/(n+1)))`
-/

namespace A187156.P4664940388226689171
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (2 * ((n : ℤ) - 1) * ((6 * n : ℤ) - 2)) ⌈(n : ℚ) / (n + 1 : ℚ)⌉

end

end A187156.P4664940388226689171

namespace A187156

/-- `lcm(2*(n-1)*(6*n-2), ceil(n/(n+1)))` -/
def P4664940388226689171.Spec : Prop :=
  ∀ n, (P4664940388226689171.a n : ℤ) = A187156 (n + 1)

end A187156

/-! ## A187156.P2190121328439646365

`A130824(n)²-(2*n)²`
-/

namespace A187156.P2190121328439646365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130824 n ^ 2 - ((2 * n) ^ 2 : ℤ)

end

end A187156.P2190121328439646365

namespace A187156

/-- `A130824(n)²-(2*n)²` -/
def P2190121328439646365.Spec : Prop :=
  ∀ n, P2190121328439646365.a n = A187156 (n + 1)

end A187156

/-! ## A187156.P1792816788836258355

`A033578(n)-A122709(n)`
-/

namespace A187156.P1792816788836258355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033578 n - A122709 n

end

end A187156.P1792816788836258355

namespace A187156

/-- `A033578(n)-A122709(n)` -/
def P1792816788836258355.Spec : Prop :=
  ∀ n, P1792816788836258355.a n = A187156 (n + 1)

end A187156

/-! ## A187156.P3210988957127327611

`A153808(n)-A188148(n+1)`
-/

namespace A187156.P3210988957127327611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153808 n - A188148 (n + 1)

end

end A187156.P3210988957127327611

namespace A187156

/-- `A153808(n)-A188148(n+1)` -/
def P3210988957127327611.Spec : Prop :=
  ∀ n, P3210988957127327611.a n = A187156 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3210988957127327611.correct : P3210988957127327611.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187156] [A187156.P3210988957127327611.a, A187156.P9473084626074256866.a] [A153808, A153808.P12582623721954130915.a, A188148, A188148.P18368740595861713256.f1, A188148.P18368740595861713256.a]

end A187156

/-! ## A187156.P10199265083496750617

`2*(A139267(n)-A130824(n))`
-/

namespace A187156.P10199265083496750617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A139267 n - A130824 n)

end

end A187156.P10199265083496750617

namespace A187156

/-- `2*(A139267(n)-A130824(n))` -/
def P10199265083496750617.Spec : Prop :=
  ∀ n, P10199265083496750617.a n = A187156 (n + 1)

end A187156

/-! ## A187156.P17624707770484237339

`(2*A004273(n))²-A016742(n)`
-/

namespace A187156.P17624707770484237339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * A004273 n) ^ 2 - A016742 n

end

end A187156.P17624707770484237339

namespace A187156

/-- `(2*A004273(n))²-A016742(n)` -/
def P17624707770484237339.Spec : Prop :=
  ∀ n, P17624707770484237339.a n = A187156 (n + 1)

end A187156

/-! ## A187156.P15890928779072492461

`A111284(n+1)²-A004277(n)²`
-/

namespace A187156.P15890928779072492461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111284 (n + 1) ^ 2 - A004277 n ^ 2

end

end A187156.P15890928779072492461

namespace A187156

/-- `A111284(n+1)²-A004277(n)²` -/
def P15890928779072492461.Spec : Prop :=
  ∀ n, P15890928779072492461.a n = A187156 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15890928779072492461.correct : P15890928779072492461.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187156] [A187156.P15890928779072492461.a, A187156.P9473084626074256866.a] [A004277, A004277.P16884561295845951342.a, A111284, A111284.P6756907759956307917.a]

end A187156

/-! ## A187156.P2149974015691001614

`Δ[A033589(n)]%A033574(n)`
-/

namespace A187156.P2149974015691001614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033589 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A033574 n)

end

end A187156.P2149974015691001614

namespace A187156

/-- `Δ[A033589(n)]%A033574(n)` -/
def P2149974015691001614.Spec : Prop :=
  ∀ n, P2149974015691001614.a n = A187156 (n + 1)

end A187156

/-! ## A187156.P18294693671665048515

`A000567(abs(1-2*n))-1`
-/

namespace A187156.P18294693671665048515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000567 |1 - (2 * n : ℤ)|.toNat - 1

end

end A187156.P18294693671665048515

namespace A187156

/-- `A000567(abs(1-2*n))-1` -/
def P18294693671665048515.Spec : Prop :=
  ∀ n, P18294693671665048515.a n = A187156 (n + 1)

end A187156

/-! ## A187156.P13022713422754522693

`A004275(2*n)²-(2*n)²`
-/

namespace A187156.P13022713422754522693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (2 * n) ^ 2 - ((2 * n) ^ 2 : ℤ)

end

end A187156.P13022713422754522693

namespace A187156

/-- `A004275(2*n)²-(2*n)²` -/
def P13022713422754522693.Spec : Prop :=
  ∀ n, P13022713422754522693.a n = A187156 (n + 1)

end A187156

/-! ## A187156.P5713874615450052875

`and(-2, A000567(A004273(n)))`
-/

namespace A187156.P5713874615450052875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-2) (A000567 (A004273 n).toNat)

end

end A187156.P5713874615450052875

namespace A187156

/-- `and(-2, A000567(A004273(n)))` -/
def P5713874615450052875.Spec : Prop :=
  ∀ n, P5713874615450052875.a n = A187156 (n + 1)

end A187156

/-! ## A187156.P7998439942924681222

`(A004273(n)-1)*record[A006370(n)]`
-/

namespace A187156.P7998439942924681222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004273 n - 1) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A187156.P7998439942924681222

namespace A187156

/-- `(A004273(n)-1)*record[A006370(n)]` -/
def P7998439942924681222.Spec : Prop :=
  ∀ n, P7998439942924681222.a n = A187156 (n + 1)

end A187156

/-! ## A187156.P4259504701195386348

`A016742(A004273(n))-A016742(n)`
-/

namespace A187156.P4259504701195386348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016742 (A004273 n).toNat - A016742 n

end

end A187156.P4259504701195386348

namespace A187156

/-- `A016742(A004273(n))-A016742(n)` -/
def P4259504701195386348.Spec : Prop :=
  ∀ n, P4259504701195386348.a n = A187156 (n + 1)

end A187156

/-! ## A187156.P5381086004856378853

`A056106(A004273(n))-A004273(n+1)`
-/

namespace A187156.P5381086004856378853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056106 (A004273 n).toNat - A004273 (n + 1)

end

end A187156.P5381086004856378853

namespace A187156

/-- `A056106(A004273(n))-A004273(n+1)` -/
def P5381086004856378853.Spec : Prop :=
  ∀ n, P5381086004856378853.a n = A187156 (n + 1)

end A187156

/-! ## A187156.P1431220860233034307

`A000466(A004277(n)-1)-A000466(n)`
-/

namespace A187156.P1431220860233034307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000466 (A004277 n - 1).toNat - A000466 n

end

end A187156.P1431220860233034307

namespace A187156

/-- `A000466(A004277(n)-1)-A000466(n)` -/
def P1431220860233034307.Spec : Prop :=
  ∀ n, P1431220860233034307.a n = A187156 (n + 1)

end A187156

/-! ## A187156.P1562660447631317415

`2*(A001105(A004273(n))-A001105(n))`
-/

namespace A187156.P1562660447631317415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A001105 (A004273 n).toNat - A001105 n)

end

end A187156.P1562660447631317415

namespace A187156

/-- `2*(A001105(A004273(n))-A001105(n))` -/
def P1562660447631317415.Spec : Prop :=
  ∀ n, P1562660447631317415.a n = A187156 (n + 1)

end A187156

/-!
# A187157: Number of 4-step one space at a time bishop's tours on an n X n board summed over all starting positions.

The programs for A187157, the canonical program `A187157.P3614727172789598087` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187157 has offset 1).

The definition of A187157 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187157.P4443978244509300883

`ogf((8x^2+68x^3-4x^4)/(1-3x+3x^2-x^3))`
-/

namespace A187157.P4443978244509300883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 8, 68, -4] [1, -3, 3, -1] n

end

end A187157.P4443978244509300883

namespace A187157

/-- `ogf((8x^2+68x^3-4x^4)/(1-3x+3x^2-x^3))` -/
def P4443978244509300883.Spec : Prop :=
  ∀ n, P4443978244509300883.a n = A187157 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4443978244509300883.correct : P4443978244509300883.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A187157, Nat.add_sub_cancel, A187157.P4443978244509300883.a, A187157.P3614727172789598087.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A187157

/-! ## A187157.P3614727172789598087

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=0, a(1)=0, a(2)=8, a(3)=92, a(4)=248`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187157

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P3614727172789598087.Spec : Prop :=
  ∀ n, P3614727172789598087.a n = A187157 (n + 1)

theorem P3614727172789598087.correct : P3614727172789598087.Spec := by
  intro n
  simp only [A187157, Nat.add_sub_cancel]

end A187157

/-! ## A187157.P9449540891915851515

`A187155(∑[n+3]+7)`
-/

namespace A187157.P9449540891915851515
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187155 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A187157.P9449540891915851515

namespace A187157

/-- `A187155(∑[n+3]+7)` -/
def P9449540891915851515.Spec : Prop :=
  ∀ n, P9449540891915851515.a n = A187157 (n + 1)

end A187157

/-!
# A187158: Number of 5-step one space at a time bishop's tours on an n X n board summed over all starting positions.

The programs for A187158, the canonical program `A187158.P7422435963636944210` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187158 has offset 1).

The definition of A187158 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187158.P5193636118191015930

`ogf((72x^3+172x^4-44x^5)/(1-3x+3x^2-x^3))`
-/

namespace A187158.P5193636118191015930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 72, 172, -44] [1, -3, 3, -1] n

end

end A187158.P5193636118191015930

namespace A187158

/-- `ogf((72x^3+172x^4-44x^5)/(1-3x+3x^2-x^3))` -/
def P5193636118191015930.Spec : Prop :=
  ∀ n, P5193636118191015930.a n = A187158 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5193636118191015930.correct : P5193636118191015930.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A187158, Nat.add_sub_cancel, A187158.P5193636118191015930.a, A187158.P7422435963636944210.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A187158

/-! ## A187158.P7422435963636944210

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=72, a(4)=388, a(5)=904`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187158

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P7422435963636944210.Spec : Prop :=
  ∀ n, P7422435963636944210.a n = A187158 (n + 1)

theorem P7422435963636944210.correct : P7422435963636944210.Spec := by
  intro n
  simp only [A187158, Nat.add_sub_cancel]

end A187158

/-! ## A187158.P15784144375190472461

`A187155(∑[n+4]+11)`
-/

namespace A187158.P15784144375190472461
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187155 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A187158.P15784144375190472461

namespace A187158

/-- `A187155(∑[n+4]+11)` -/
def P15784144375190472461.Spec : Prop :=
  ∀ n, P15784144375190472461.a n = A187158 (n + 1)

end A187158

/-!
# A187159: Number of 6-step one space at a time bishop's tours on an n X n board summed over all starting positions.

The programs for A187159, the canonical program `A187159.P15347950846969171190` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187159 has offset 1).

The definition of A187159 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187159.P15347950846969171190

`ogf((56x^3+288x^4+388x^5-164x^6)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187159

/-- `ogf((56x^3+288x^4+388x^5-164x^6)/(1-3x+3x^2-x^3))` -/
def P15347950846969171190.Spec : Prop :=
  ∀ n, P15347950846969171190.a n = A187159 (n + 1)

theorem P15347950846969171190.correct : P15347950846969171190.Spec := by
  intro n
  simp only [A187159, Nat.add_sub_cancel]

end A187159

/-! ## A187159.P9467352066062643578

`A187155(∑[n+5]+16)`
-/

namespace A187159.P9467352066062643578
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187155 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A187159.P9467352066062643578

namespace A187159

/-- `A187155(∑[n+5]+16)` -/
def P9467352066062643578.Spec : Prop :=
  ∀ n, P9467352066062643578.a n = A187159 (n + 1)

end A187159

/-!
# A187160: Number of 7-step one space at a time bishop's tours on an n X n board summed over all starting positions.

The programs for A187160, the canonical program `A187160.P5266722331713347737` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187160 has offset 1).

The definition of A187160 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187160.P5266722331713347737

`ogf((16x^3+496x^4+744x^5+804x^6-500x^7)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187160

/-- `ogf((16x^3+496x^4+744x^5+804x^6-500x^7)/(1-3x+3x^2-x^3))` -/
def P5266722331713347737.Spec : Prop :=
  ∀ n, P5266722331713347737.a n = A187160 (n + 1)

theorem P5266722331713347737.correct : P5266722331713347737.Spec := by
  intro n
  simp only [A187160, Nat.add_sub_cancel]

end A187160

/-! ## A187160.P3655902483531460205

`A187155(A056119(n)+28)`
-/

namespace A187160.P3655902483531460205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187155 (A056119 n + 28).toNat

end

end A187160.P3655902483531460205

namespace A187160

/-- `A187155(A056119(n)+28)` -/
def P3655902483531460205.Spec : Prop :=
  ∀ n, P3655902483531460205.a n = A187160 (n + 1)

end A187160

/-!
# A187161: Number of 8-step one space at a time bishop's tours on an n X n board summed over all starting positions.

The programs for A187161, there is no canonical definition to state claims against.
-/

/-! ## A187161.P3903526926742716528

`A187155(A167487(n+6)+1)`
-/

namespace A187161.P3903526926742716528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187155 (A167487 (n + 6) + 1).toNat

end

end A187161.P3903526926742716528

/-! ## A187161.P11815978402872601805

`A165646(A041733(n))`
-/

namespace A187161.P11815978402872601805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165646 (A041733 n).toNat

end

end A187161.P11815978402872601805

/-!
# A187163: Number of 2-step self-avoiding walks on an n X n X n cube summed over all starting positions.

The programs for A187163, the canonical program `A187163.P15872126836893441574` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187163 has offset 1).

The definition of A187163 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A187163.P10284710129548852316

`ogf((24x+12x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A187163.P10284710129548852316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 24, 12] [1, -4, 6, -4, 1] n

end

end A187163.P10284710129548852316

namespace A187163

/-- `ogf((24x+12x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P10284710129548852316.Spec : Prop :=
  ∀ n, P10284710129548852316.a n = A187163 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10284710129548852316.correct : P10284710129548852316.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A187163, Nat.add_sub_cancel, A187163.P10284710129548852316.a, A187163.P15872126836893441574.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A187163

/-! ## A187163.P15872126836893441574

`6*(n+1)^3-6*(n+1)²`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187163

/-- `6*(n+1)^3-6*(n+1)²` -/
def P15872126836893441574.Spec : Prop :=
  ∀ n, P15872126836893441574.a n = A187163 (n + 1)

theorem P15872126836893441574.correct : P15872126836893441574.Spec := by
  intro n
  simp only [A187163, Nat.add_sub_cancel]

end A187163

/-! ## A187163.P1065366210847646609

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=24, a(2)=108, a(3)=288`
-/

namespace A187163.P1065366210847646609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 24, 108, 288] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A187163.P1065366210847646609

namespace A187163

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P1065366210847646609.Spec : Prop :=
  ∀ n, P1065366210847646609.a n = A187163 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P1065366210847646609.correct : P1065366210847646609.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A187163, Nat.add_sub_cancel, A187163.P1065366210847646609.a, A187163.P15872126836893441574.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A187163, Nat.add_sub_cancel, A187163.P1065366210847646609.a, A187163.P15872126836893441574.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A187163

/-! ## A187163.P5540510864921136672

`12*A006002(n)`
-/

namespace A187163.P5540510864921136672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A006002 n

end

end A187163.P5540510864921136672

namespace A187163

/-- `12*A006002(n)` -/
def P5540510864921136672.Spec : Prop :=
  ∀ n, P5540510864921136672.a n = A187163 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5540510864921136672.correct : P5540510864921136672.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187163] [A187163.P5540510864921136672.a, A187163.P15872126836893441574.a] [A006002, A006002.P5274110491547706922.a]

end A187163

/-! ## A187163.P4253690630782702326

`6*lcm(n, (1+n)²)`
-/

namespace A187163.P4253690630782702326
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * Nat.lcm n ((1 + n) ^ 2)

end

end A187163.P4253690630782702326

namespace A187163

/-- `6*lcm(n, (1+n)²)` -/
def P4253690630782702326.Spec : Prop :=
  ∀ n, (P4253690630782702326.a n : ℤ) = A187163 (n + 1)

end A187163

/-! ## A187163.P8099110988127816760

`n*Δ[Δ[C(n², 2)]]`
-/

namespace A187163.P8099110988127816760
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n ^ 2) 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (f1 (n + 1) - f1 n)

end

end A187163.P8099110988127816760

namespace A187163

/-- `n*Δ[Δ[C(n², 2)]]` -/
def P8099110988127816760.Spec : Prop :=
  ∀ n, P8099110988127816760.a n = A187163 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8099110988127816760.correct : P8099110988127816760.Spec := by
  intro n
  simp only [A187163, Nat.add_sub_cancel, A187163.P8099110988127816760.f2, A187163.P8099110988127816760.f1, A187163.P8099110988127816760.a, A187163.P15872126836893441574.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A187163

/-! ## A187163.P5507104720260042830

`∑[12*Δ[n*C(n, 2)]]`
-/

namespace A187163.P5507104720260042830
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.choose n 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187163.P5507104720260042830

namespace A187163

/-- `∑[12*Δ[n*C(n, 2)]]` -/
def P5507104720260042830.Spec : Prop :=
  ∀ n, P5507104720260042830.a n = A187163 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5507104720260042830.correct : P5507104720260042830.Spec := by
  sequence_tactic Tactics.keepers_merged [A187163] [A187163.P5507104720260042830.f2, A187163.P5507104720260042830.f1, A187163.P5507104720260042830.a, A187163.P15872126836893441574.a] []

end A187163

/-! ## A187163.P15507189551039755342

`∑[4*C(3*n+1, 2)]`
-/

namespace A187163.P15507189551039755342
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * Nat.choose (3 * n + 1) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187163.P15507189551039755342

namespace A187163

/-- `∑[4*C(3*n+1, 2)]` -/
def P15507189551039755342.Spec : Prop :=
  ∀ n, (P15507189551039755342.a n : ℤ) = A187163 (n + 1)

end A187163

/-! ## A187163.P10838996285574824570

`∑[∑[a(n-1)+36]]` with `a(0)=0, a(1)=24`
-/

namespace A187163.P10838996285574824570
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 24] fun n f2 =>
  f2 (n - 1) + 36

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187163.P10838996285574824570

namespace A187163

/-- `∑[∑[a(n-1)+36]]` -/
def P10838996285574824570.Spec : Prop :=
  ∀ n, (P10838996285574824570.a n : ℤ) = A187163 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10838996285574824570.correct : P10838996285574824570.Spec := by
  sequence_tactic Tactics.keepers_merged [A187163] [A187163.P10838996285574824570.f2, A187163.P10838996285574824570.f1, A187163.P10838996285574824570.a, A187163.P15872126836893441574.a] []

end A187163

/-! ## A187163.P11844454154667477122

`∑[lcm(6*n+2, 6*n)]`
-/

namespace A187163.P11844454154667477122
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (6 * n + 2) (6 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187163.P11844454154667477122

namespace A187163

/-- `∑[lcm(6*n+2, 6*n)]` -/
def P11844454154667477122.Spec : Prop :=
  ∀ n, (P11844454154667477122.a n : ℤ) = A187163 (n + 1)

end A187163

/-! ## A187163.P2652071954688726738

`abs(xor(n, -1)*∑[12*n])`
-/

namespace A187163.P2652071954688726738
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (-1) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)|

end

end A187163.P2652071954688726738

namespace A187163

/-- `abs(xor(n, -1)*∑[12*n])` -/
def P2652071954688726738.Spec : Prop :=
  ∀ n, P2652071954688726738.a n = A187163 (n + 1)

end A187163

/-! ## A187163.P8240615310501437939

`-(xor(n, -1)*∑[12*n])`
-/

namespace A187163.P8240615310501437939
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(Int.xor (n : ℤ) (-1) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A187163.P8240615310501437939

namespace A187163

/-- `-(xor(n, -1)*∑[12*n])` -/
def P8240615310501437939.Spec : Prop :=
  ∀ n, P8240615310501437939.a n = A187163 (n + 1)

end A187163

/-! ## A187163.P17468817784877438879

`floor((n+1)/acot(∑[12*n]))`
-/

namespace A187163.P17468817784877438879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / SequenceMachineLib.acot ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ)⌋

end

end A187163.P17468817784877438879

namespace A187163

/-- `floor((n+1)/acot(∑[12*n]))` -/
def P17468817784877438879.Spec : Prop :=
  ∀ n, P17468817784877438879.a n = A187163 (n + 1)

end A187163

/-! ## A187163.P11976211252655259929

`4*3*C(n+1, 2)*(n+1)`
-/

namespace A187163.P11976211252655259929
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (3 * Nat.choose (n + 1) 2) * (n + 1)

end

end A187163.P11976211252655259929

namespace A187163

/-- `4*3*C(n+1, 2)*(n+1)` -/
def P11976211252655259929.Spec : Prop :=
  ∀ n, (P11976211252655259929.a n : ℤ) = A187163 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11976211252655259929.correct : P11976211252655259929.Spec := by
  intro n
  simp only [A187163, Nat.add_sub_cancel, A187163.P11976211252655259929.a, A187163.P15872126836893441574.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A187163

/-! ## A187163.P7778546055848709386

`∑[A045946(n)]`
-/

namespace A187163.P7778546055848709386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045946 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187163.P7778546055848709386

namespace A187163

/-- `∑[A045946(n)]` -/
def P7778546055848709386.Spec : Prop :=
  ∀ n, P7778546055848709386.a n = A187163 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7778546055848709386.correct : P7778546055848709386.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187163] [A187163.P7778546055848709386.f1, A187163.P7778546055848709386.a, A187163.P15872126836893441574.a] [A045946, A045946.P9467780037797056746.a]

end A187163

/-! ## A187163.P16279292358877013159

`2*A059986(n)`
-/

namespace A187163.P16279292358877013159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A059986 n

end

end A187163.P16279292358877013159

namespace A187163

/-- `2*A059986(n)` -/
def P16279292358877013159.Spec : Prop :=
  ∀ n, P16279292358877013159.a n = A187163 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16279292358877013159.correct : P16279292358877013159.Spec := by
  intro n
  simp only [A187163, Nat.add_sub_cancel, A187163.P16279292358877013159.a, A187163.P15872126836893441574.a, A059986, A059986.P854937850389378493.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A187163

/-! ## A187163.P1979059788400351210

`∑[A081272(n)-1]`
-/

namespace A187163.P1979059788400351210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081272 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187163.P1979059788400351210

namespace A187163

/-- `∑[A081272(n)-1]` -/
def P1979059788400351210.Spec : Prop :=
  ∀ n, P1979059788400351210.a n = A187163 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1979059788400351210.correct : P1979059788400351210.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187163] [A187163.P1979059788400351210.f1, A187163.P1979059788400351210.a, A187163.P15872126836893441574.a] [A081272, A081272.P2942107853835122224.a]

end A187163

/-! ## A187163.P18333582672740665440

`∑[2*A045945(n)]`
-/

namespace A187163.P18333582672740665440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A045945 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187163.P18333582672740665440

namespace A187163

/-- `∑[2*A045945(n)]` -/
def P18333582672740665440.Spec : Prop :=
  ∀ n, P18333582672740665440.a n = A187163 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18333582672740665440.correct : P18333582672740665440.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187163] [A187163.P18333582672740665440.f1, A187163.P18333582672740665440.a, A187163.P15872126836893441574.a] [A045945, A045945.P14001929662270589613.a]

end A187163

/-! ## A187163.P12548971073277247452

`∑[3*A033580(n)]`
-/

namespace A187163.P12548971073277247452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A033580 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187163.P12548971073277247452

namespace A187163

/-- `∑[3*A033580(n)]` -/
def P12548971073277247452.Spec : Prop :=
  ∀ n, P12548971073277247452.a n = A187163 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12548971073277247452.correct : P12548971073277247452.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187163] [A187163.P12548971073277247452.f1, A187163.P12548971073277247452.a, A187163.P15872126836893441574.a] [A033580, A033580.P10508890947649140634.a]

end A187163

/-! ## A187163.P6464667216566439332

`∑[4*A081266(n)]`
-/

namespace A187163.P6464667216566439332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A081266 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187163.P6464667216566439332

namespace A187163

/-- `∑[4*A081266(n)]` -/
def P6464667216566439332.Spec : Prop :=
  ∀ n, P6464667216566439332.a n = A187163 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6464667216566439332.correct : P6464667216566439332.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187163] [A187163.P6464667216566439332.f1, A187163.P6464667216566439332.a, A187163.P15872126836893441574.a] [A081266, A081266.P4675071685135098826.a]

end A187163

/-!
# A187164: Number of 3-step self-avoiding walks on an n X n X n cube summed over all starting positions.

The programs for A187164, the canonical program `A187164.P6841462791461600436` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187164 has offset 1).

The definition of A187164 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187164.P9137005587225420033

`ogf((48x+150x^2-24x^3+6x^4)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A187164.P9137005587225420033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 48, 150, -24, 6] [1, -4, 6, -4, 1] n

end

end A187164.P9137005587225420033

namespace A187164

/-- `ogf((48x+150x^2-24x^3+6x^4)/(1-4x+6x^2-4x^3+x^4))` -/
def P9137005587225420033.Spec : Prop :=
  ∀ n, P9137005587225420033.a n = A187164 (n + 1)

end A187164

/-! ## A187164.P6841462791461600436

`(A007742(n)+n²-A087156(n+1))*6*(n+1)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A187164

/-- `(A007742(n)+n²-A087156(n+1))*6*(n+1)` -/
def P6841462791461600436.Spec : Prop :=
  ∀ n, P6841462791461600436.a n = A187164 (n + 1)

theorem P6841462791461600436.correct : P6841462791461600436.Spec := by
  intro n
  simp only [A187164, Nat.add_sub_cancel]

end A187164

/-! ## A187164.P12797884801468157349

`(A005475(2*n)-A114637(n+1))*3*(n+1)`
-/

namespace A187164.P12797884801468157349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A005475 (2 * n) - A114637 (n + 1)) * (3 * (n + 1) : ℤ)

end

end A187164.P12797884801468157349

namespace A187164

/-- `(A005475(2*n)-A114637(n+1))*3*(n+1)` -/
def P12797884801468157349.Spec : Prop :=
  ∀ n, P12797884801468157349.a n = A187164 (n + 1)

end A187164

/-! ## A187164.P10300874613431327493

`(A008706(n²)-1)*A008458(n+1)`
-/

namespace A187164.P10300874613431327493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A008706 (n ^ 2) - 1) * A008458 (n + 1)

end

end A187164.P10300874613431327493

namespace A187164

/-- `(A008706(n²)-1)*A008458(n+1)` -/
def P10300874613431327493.Spec : Prop :=
  ∀ n, P10300874613431327493.a n = A187164 (n + 1)

end A187164

/-! ## A187164.P14977882635295748460

`(A016921(n)+5)*(A008706(n²)-1)`
-/

namespace A187164.P14977882635295748460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A016921 n + 5) * (A008706 (n ^ 2) - 1)

end

end A187164.P14977882635295748460

namespace A187164

/-- `(A016921(n)+5)*(A008706(n²)-1)` -/
def P14977882635295748460.Spec : Prop :=
  ∀ n, P14977882635295748460.a n = A187164 (n + 1)

end A187164

/-!
# A187165: Number of 4-step self-avoiding walks on an n X n X n cube summed over all starting positions.

The programs for A187165, the canonical program `A187165.P1532187941958451018` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187165 has offset 1).

The definition of A187165 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187165.P1532187941958451018

`ogf((96x+720x^2+144x^3-84x^4+24x^5)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187165

/-- `ogf((96x+720x^2+144x^3-84x^4+24x^5)/(1-4x+6x^2-4x^3+x^4))` -/
def P1532187941958451018.Spec : Prop :=
  ∀ n, P1532187941958451018.a n = A187165 (n + 1)

theorem P1532187941958451018.correct : P1532187941958451018.Spec := by
  intro n
  simp only [A187165, Nat.add_sub_cancel]

end A187165

/-! ## A187165.P2318169874533368680

`A187162(∑[n+3]+7)`
-/

namespace A187165.P2318169874533368680
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187162 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A187165.P2318169874533368680

namespace A187165

/-- `A187162(∑[n+3]+7)` -/
def P2318169874533368680.Spec : Prop :=
  ∀ n, P2318169874533368680.a n = A187165 (n + 1)

end A187165

/-!
# A187166: Number of 5-step self-avoiding walks on an n X n X n cube summed over all starting positions.

The programs for A187166, there is no canonical definition to state claims against.
-/

/-! ## A187166.P181864163196042220

`A187162(A167499(n+3))`
-/

namespace A187166.P181864163196042220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187162 (A167499 (n + 3)).toNat

end

end A187166.P181864163196042220

/-!
# A187167: Number of 6-step self-avoiding walks on an n X n X n cube summed over all starting positions.

The programs for A187167, there is no canonical definition to state claims against.
-/

/-! ## A187167.P17568081252260979762

`A187162(A056115(n)+21)`
-/

namespace A187167.P17568081252260979762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187162 (A056115 n + 21).toNat

end

end A187167.P17568081252260979762

/-!
# A187168: Number of 7-step self-avoiding walks on an n X n X n cube summed over all starting positions.

The programs for A187168, there is no canonical definition to state claims against.
-/

/-! ## A187168.P6812222805660701506

`A187162(∑[n+6]+22)`
-/

namespace A187168.P6812222805660701506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187162 (∑ j ∈ Finset.range (n + 1), f1 j + 22)

end

end A187168.P6812222805660701506

/-!
# A187169: Number of 8-step self-avoiding walks on an n X n X n cube summed over all starting positions.

The programs for A187169, there is no canonical definition to state claims against.
-/

/-! ## A187169.P471575112984621517

`A187162(eq[13, A066657(n)])`
-/

namespace A187169.P471575112984621517
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187162 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A187169.P471575112984621517

/-!
# A187170: Number of 9-step self-avoiding walks on an n X n X n cube summed over all starting positions.

The programs for A187170, there is no canonical definition to state claims against.
-/

/-! ## A187170.P3901923793840768661

`A187162(eq[17, A066657(n)])`
-/

namespace A187170.P3901923793840768661
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  17

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187162 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A187170.P3901923793840768661

/-!
# A187171: Number of 10-step self-avoiding walks on an n X n X n cube summed over all starting positions.

The programs for A187171, there is no canonical definition to state claims against.
-/

/-! ## A187171.P13092401742864114379

`A187162(eq[10, A130270(n+1)])`
-/

namespace A187171.P13092401742864114379
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130270 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187162 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A187171.P13092401742864114379

/-!
# A187172: T(n,k) is the number of n-step left-handed knight's tours (moves only out two, left one) on a k X k board summed over all starting positions.

The programs for A187172, there is no canonical definition to state claims against.
-/

/-! ## A187172.P4791136613916151457

`and(-A308544(n+1), A187606(n+1))`
-/

namespace A187172.P4791136613916151457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A308544 (n + 1)) (A187606 (n + 1))

end

end A187172.P4791136613916151457

/-! ## A187172.P10568561016670072660

`A187606(n+1)-char[A001055(A006134(n+4))]`
-/

namespace A187172.P10568561016670072660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001055 (A006134 (n + 4)).toNat

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187606 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A187172.P10568561016670072660

/-! ## A187172.P14040835378079388295

`and(-A308544(n+1), A244317(A188449(n+1))²)`
-/

namespace A187172.P14040835378079388295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A308544 (n + 1)) (A244317 (A188449 (n + 1)).toNat ^ 2)

end

end A187172.P14040835378079388295

/-! ## A187172.P700239218125054311

`and(-A308544(n+1), A258198(2*A238396(n))²)`
-/

namespace A187172.P700239218125054311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A308544 (n + 1)) (A258198 (2 * A238396 n).toNat ^ 2)

end

end A187172.P700239218125054311

/-!
# A187173: Number of 3-step left-handed knight's tours (moves only out two, left one) on an n X n board summed over all starting positions.

The programs for A187173, the canonical program `A187173.P14256466337889517115` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187173 has offset 1).

The definition of A187173 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187173.P14256466337889517115

`ogf((16x^3+12x^4-4x^5)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187173

/-- `ogf((16x^3+12x^4-4x^5)/(1-3x+3x^2-x^3))` -/
def P14256466337889517115.Spec : Prop :=
  ∀ n, P14256466337889517115.a n = A187173 (n + 1)

theorem P14256466337889517115.correct : P14256466337889517115.Spec := by
  intro n
  simp only [A187173, Nat.add_sub_cancel]

end A187173

/-! ## A187173.P1490319691721797313

`A004275(n)*A004275(A004275(A004275(n))-n)`
-/

namespace A187173.P1490319691721797313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 n * A004275 (A004275 (A004275 n).toNat - (n : ℤ)).toNat

end

end A187173.P1490319691721797313

namespace A187173

/-- `A004275(n)*A004275(A004275(A004275(n))-n)` -/
def P1490319691721797313.Spec : Prop :=
  ∀ n, P1490319691721797313.a n = A187173 (n + 1)

end A187173

/-! ## A187173.P15091072945366730857

`2*(n-1)*A289207(6*A289207(n))`
-/

namespace A187173.P15091072945366730857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (((n : ℤ) - 1) * A289207 (6 * A289207 n).toNat)

end

end A187173.P15091072945366730857

namespace A187173

/-- `2*(n-1)*A289207(6*A289207(n))` -/
def P15091072945366730857.Spec : Prop :=
  ∀ n, P15091072945366730857.a n = A187173 (n + 1)

end A187173

/-! ## A187173.P8992491500157233534

`A004275(n)*A289207(6*A289207(n))`
-/

namespace A187173.P8992491500157233534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 n * A289207 (6 * A289207 n).toNat

end

end A187173.P8992491500157233534

namespace A187173

/-- `A004275(n)*A289207(6*A289207(n))` -/
def P8992491500157233534.Spec : Prop :=
  ∀ n, P8992491500157233534.a n = A187173 (n + 1)

end A187173

/-! ## A187173.P15909441650372211852

`(A004273(n)-1)*A289207(6*A289207(n))`
-/

namespace A187173.P15909441650372211852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004273 n - 1) * A289207 (6 * A289207 n).toNat

end

end A187173.P15909441650372211852

namespace A187173

/-- `(A004273(n)-1)*A289207(6*A289207(n))` -/
def P15909441650372211852.Spec : Prop :=
  ∀ n, P15909441650372211852.a n = A187173 (n + 1)

end A187173

/-! ## A187173.P10746314490886263086

`A289207(6*A289207(n))*A289207(A005843(n))`
-/

namespace A187173.P10746314490886263086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (6 * A289207 n).toNat * A289207 (A005843 n).toNat

end

end A187173.P10746314490886263086

namespace A187173

/-- `A289207(6*A289207(n))*A289207(A005843(n))` -/
def P10746314490886263086.Spec : Prop :=
  ∀ n, P10746314490886263086.a n = A187173 (n + 1)

end A187173

/-! ## A187173.P3100424791457825064

`(A004197(∑[4*(n+2)])+n)*A289207(6*A289207(n))`
-/

namespace A187173.P3100424791457825064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004197 (∑ j ∈ Finset.range (n + 1), f1 j) + (n : ℤ)) * A289207 (6 * A289207 n).toNat

end

end A187173.P3100424791457825064

namespace A187173

/-- `(A004197(∑[4*(n+2)])+n)*A289207(6*A289207(n))` -/
def P3100424791457825064.Spec : Prop :=
  ∀ n, P3100424791457825064.a n = A187173 (n + 1)

end A187173

/-!
# A187174: Number of 4-step left-handed knight's tours (moves only out two, left one) on an n X n board summed over all starting positions.

The programs for A187174, the canonical program `A187174.P17501641578614267758` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187174 has offset 1).

The definition of A187174 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187174.P17501641578614267758

`ogf((8x^3+24x^4+56x^5-8x^6-8x^7)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187174

/-- `ogf((8x^3+24x^4+56x^5-8x^6-8x^7)/(1-3x+3x^2-x^3))` -/
def P17501641578614267758.Spec : Prop :=
  ∀ n, P17501641578614267758.a n = A187174 (n + 1)

theorem P17501641578614267758.correct : P17501641578614267758.Spec := by
  intro n
  simp only [A187174, Nat.add_sub_cancel]

end A187174

/-! ## A187174.P8754654051217044213

`A187172(∑[n+3]+7)`
-/

namespace A187174.P8754654051217044213
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187172 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A187174.P8754654051217044213

namespace A187174

/-- `A187172(∑[n+3]+7)` -/
def P8754654051217044213.Spec : Prop :=
  ∀ n, P8754654051217044213.a n = A187174 (n + 1)

end A187174

/-!
# A187175: Number of 5-step left-handed knight's tours (moves only out two, left one) on an n X n board summed over all starting positions.

The programs for A187175, the canonical program `A187175.P5660132404619320335` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187175 has offset 1).

The definition of A187175 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187175.P5660132404619320335

`ogf((16x^4+88x^5+96x^6+48x^7-36x^8-12x^9)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187175

/-- `ogf((16x^4+88x^5+96x^6+48x^7-36x^8-12x^9)/(1-3x+3x^2-x^3))` -/
def P5660132404619320335.Spec : Prop :=
  ∀ n, P5660132404619320335.a n = A187175 (n + 1)

theorem P5660132404619320335.correct : P5660132404619320335.Spec := by
  intro n
  simp only [A187175, Nat.add_sub_cancel]

end A187175

/-! ## A187175.P9598938918325565211

`A187172(A167499(n+3))`
-/

namespace A187175.P9598938918325565211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187172 (A167499 (n + 3)).toNat

end

end A187175.P9598938918325565211

namespace A187175

/-- `A187172(A167499(n+3))` -/
def P9598938918325565211.Spec : Prop :=
  ∀ n, P9598938918325565211.a n = A187175 (n + 1)

end A187175

/-!
# A187176: Number of 6-step left-handed knight's tours (moves only out two, left one) on an n X n board summed over all starting positions.

The programs for A187176, the canonical program `A187176.P8409748906638483620` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187176 has offset 1).

The definition of A187176 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187176.P8409748906638483620

`ogf((88x^5+232x^6+216x^7+144x^8-24x^9-72x^10-16x^11)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187176

/-- `ogf((88x^5+232x^6+216x^7+144x^8-24x^9-72x^10-16x^11)/(1-3x+3x^2-x^3))` -/
def P8409748906638483620.Spec : Prop :=
  ∀ n, P8409748906638483620.a n = A187176 (n + 1)

theorem P8409748906638483620.correct : P8409748906638483620.Spec := by
  intro n
  simp only [A187176, Nat.add_sub_cancel]

end A187176

/-! ## A187176.P1723732978530931329

`A187172(∑[n+5]+16)`
-/

namespace A187176.P1723732978530931329
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187172 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A187176.P1723732978530931329

namespace A187176

/-- `A187172(∑[n+5]+16)` -/
def P1723732978530931329.Spec : Prop :=
  ∀ n, P1723732978530931329.a n = A187176 (n + 1)

end A187176

/-! ## A187176.P5819861929065445576

`A034014(A000322(n))`
-/

namespace A187176.P5819861929065445576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034014 (A000322 n).toNat

end

end A187176.P5819861929065445576

namespace A187176

/-- `A034014(A000322(n))` -/
def P5819861929065445576.Spec : Prop :=
  ∀ n, P5819861929065445576.a n = A187176 (n + 1)

end A187176

/-!
# A187177: Number of 7-step left-handed knight's tours (moves only out two, left one) on an n X n board summed over all starting positions.

The programs for A187177, the canonical program `A187177.P10922858195293058365` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187177 has offset 1).

The definition of A187177 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187177.P10922858195293058365

`ogf((16x^5+320x^6+544x^7+572x^8+340x^9+76x^10-172x^11-116x^12-20x^13)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187177

/-- `ogf((16x^5+320x^6+544x^7+572x^8+340x^9+76x^10-172x^11-116x^12-20x^13)/(1-3x+3x^2-x^3))` -/
def P10922858195293058365.Spec : Prop :=
  ∀ n, P10922858195293058365.a n = A187177 (n + 1)

theorem P10922858195293058365.correct : P10922858195293058365.Spec := by
  intro n
  simp only [A187177, Nat.add_sub_cancel]

end A187177

/-! ## A187177.P4885216520396604494

`A187172(A056119(n)+28)`
-/

namespace A187177.P4885216520396604494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187172 (A056119 n + 28).toNat

end

end A187177.P4885216520396604494

namespace A187177

/-- `A187172(A056119(n)+28)` -/
def P4885216520396604494.Spec : Prop :=
  ∀ n, P4885216520396604494.a n = A187177 (n + 1)

end A187177

/-! ## A187177.P1165291442400086344

`A028662(A150210(n))`
-/

namespace A187177.P1165291442400086344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028662 (A150210 n).toNat

end

end A187177.P1165291442400086344

namespace A187177

/-- `A028662(A150210(n))` -/
def P1165291442400086344.Spec : Prop :=
  ∀ n, P1165291442400086344.a n = A187177 (n + 1)

end A187177

/-!
# A187178: Number of 8-step left-handed knight's tours (moves only out two, left one) on an n X n board summed over all starting positions.

The programs for A187178, there is no canonical definition to state claims against.
-/

/-! ## A187178.P15172998824720746873

`A187172(A167487(n+6)+1)`
-/

namespace A187178.P15172998824720746873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187172 (A167487 (n + 6) + 1).toNat

end

end A187178.P15172998824720746873

/-!
# A187179: Number of nontrivial compositions of differential operations and directional derivative of the n-th order on the space R^10.

The programs for A187179, the canonical program `A187179.P8637583078986797248` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187179 has offset 1).

The definition of A187179 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A187179.P5096723579102023358

`ogf((7-7x-6x^2)/(1-2x+x^3))`
-/

namespace A187179.P5096723579102023358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, -7, -6] [1, -2, 0, 1] n

end

end A187179.P5096723579102023358

namespace A187179

/-- `ogf((7-7x-6x^2)/(1-2x+x^3))` -/
def P5096723579102023358.Spec : Prop :=
  ∀ n, P5096723579102023358.a n = A187179 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5096723579102023358.correct : P5096723579102023358.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A187179, Nat.add_sub_cancel, A187179.P5096723579102023358.a, A187179.P8637583078986797248.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A187179

/-! ## A187179.P12283722768973400404

`A000045(n+1)+6`
-/

namespace A187179.P12283722768973400404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + 6

end

end A187179.P12283722768973400404

namespace A187179

/-- `A000045(n+1)+6` -/
def P12283722768973400404.Spec : Prop :=
  ∀ n, P12283722768973400404.a n = A187179 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12283722768973400404.correct : P12283722768973400404.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187179] [A187179.P12283722768973400404.a, A187179.P8637583078986797248.a] [A000045, A000045.P11838749114346432762.a]

end A187179

/-! ## A187179.P8637583078986797248

`2*a(n-1)-a(n-3)` with `a(0)=7, a(1)=7, a(2)=8`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187179

/-- `2*a(n-1)-a(n-3)` -/
def P8637583078986797248.Spec : Prop :=
  ∀ n, P8637583078986797248.a n = A187179 (n + 1)

theorem P8637583078986797248.correct : P8637583078986797248.Spec := by
  intro n
  simp only [A187179, Nat.add_sub_cancel]

end A187179

/-! ## A187179.P12562385461680455271

`∑[ogf((-7+7x+6x^2)/(-1+x+x^2))]`
-/

namespace A187179.P12562385461680455271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, -7, -6] [1, -1, -1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187179.P12562385461680455271

namespace A187179

/-- `∑[ogf((-7+7x+6x^2)/(-1+x+x^2))]` -/
def P12562385461680455271.Spec : Prop :=
  ∀ n, P12562385461680455271.a n = A187179 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12562385461680455271.correct : P12562385461680455271.Spec := by
  sequence_tactic Tactics.keepers_merged [A187179] [A187179.P12562385461680455271.f1, A187179.P12562385461680455271.a, A187179.P8637583078986797248.a] []

end A187179

/-! ## A187179.P4559038862834244326

`∑[round(ϕ*a(n-1))]` with `a(0)=7, a(1)=0, a(2)=1, a(3)=1`
-/

namespace A187179.P4559038862834244326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [7, 0, 1, 1] fun n f1 =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (f1 (n - 1) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187179.P4559038862834244326

namespace A187179

/-- `∑[round(ϕ*a(n-1))]` -/
def P4559038862834244326.Spec : Prop :=
  ∀ n, P4559038862834244326.a n = A187179 (n + 1)

end A187179

/-! ## A187179.P15698889567226672877

`a(n-1)+a(n-2)-6` with `a(0)=7, a(1)=7`
-/

namespace A187179.P15698889567226672877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7, 7] fun n a =>
  a (n - 1) + (a (n - 2) - 6)

end

end A187179.P15698889567226672877

namespace A187179

/-- `a(n-1)+a(n-2)-6` -/
def P15698889567226672877.Spec : Prop :=
  ∀ n, P15698889567226672877.a n = A187179 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15698889567226672877.correct : P15698889567226672877.Spec := by
  sequence_tactic Tactics.keepers_merged [A187179] [A187179.P15698889567226672877.a, A187179.P8637583078986797248.a] []

end A187179

/-! ## A187179.P17996125599295928726

`a(n-1)-(6-a(n-2))` with `a(0)=7, a(1)=7`
-/

namespace A187179.P17996125599295928726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7, 7] fun n a =>
  a (n - 1) - (6 - a (n - 2))

end

end A187179.P17996125599295928726

namespace A187179

/-- `a(n-1)-(6-a(n-2))` -/
def P17996125599295928726.Spec : Prop :=
  ∀ n, P17996125599295928726.a n = A187179 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17996125599295928726.correct : P17996125599295928726.Spec := by
  sequence_tactic Tactics.keepers_merged [A187179] [A187179.P17996125599295928726.a, A187179.P8637583078986797248.a] []

end A187179

/-! ## A187179.P1567305403906309960

`A157729(n+1)+1`
-/

namespace A187179.P1567305403906309960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157729 (n + 1) + 1

end

end A187179.P1567305403906309960

namespace A187179

/-- `A157729(n+1)+1` -/
def P1567305403906309960.Spec : Prop :=
  ∀ n, P1567305403906309960.a n = A187179 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1567305403906309960.correct : P1567305403906309960.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187179] [A187179.P1567305403906309960.a, A187179.P8637583078986797248.a] [A157729, A157729.P2013707109334832467.a, A000045, A000045.P11838749114346432762.a]

end A187179

/-! ## A187179.P12550893929365727828

`A157727(n+1)+2`
-/

namespace A187179.P12550893929365727828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157727 (n + 1) + 2

end

end A187179.P12550893929365727828

namespace A187179

/-- `A157727(n+1)+2` -/
def P12550893929365727828.Spec : Prop :=
  ∀ n, P12550893929365727828.a n = A187179 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12550893929365727828.correct : P12550893929365727828.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187179] [A187179.P12550893929365727828.a, A187179.P8637583078986797248.a] [A157727, A157727.P751779701380853510.a, A000045, A000045.P11838749114346432762.a]

end A187179

/-! ## A187179.P13815343204220852584

`A187107(n+1)-1`
-/

namespace A187179.P13815343204220852584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187107 (n + 1) - 1

end

end A187179.P13815343204220852584

namespace A187179

/-- `A187107(n+1)-1` -/
def P13815343204220852584.Spec : Prop :=
  ∀ n, P13815343204220852584.a n = A187179 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13815343204220852584.correct : P13815343204220852584.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187179] [A187179.P13815343204220852584.a, A187179.P8637583078986797248.a] [A187107, A187107.P763811221868216661.a]

end A187179

/-! ## A187179.P15334784137482108745

`A157726(n+1)+3`
-/

namespace A187179.P15334784137482108745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157726 (n + 1) + 3

end

end A187179.P15334784137482108745

namespace A187179

/-- `A157726(n+1)+3` -/
def P15334784137482108745.Spec : Prop :=
  ∀ n, P15334784137482108745.a n = A187179 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15334784137482108745.correct : P15334784137482108745.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187179] [A187179.P15334784137482108745.a, A187179.P8637583078986797248.a] [A157726, A157726.P7037374530455403318.a, A000045, A000045.P11838749114346432762.a]

end A187179

/-! ## A187179.P12269585429627798146

`A157725(n+1)+4`
-/

namespace A187179.P12269585429627798146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157725 (n + 1) + 4

end

end A187179.P12269585429627798146

namespace A187179

/-- `A157725(n+1)+4` -/
def P12269585429627798146.Spec : Prop :=
  ∀ n, P12269585429627798146.a n = A187179 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12269585429627798146.correct : P12269585429627798146.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187179] [A187179.P12269585429627798146.a, A187179.P8637583078986797248.a] [A157725, A157725.P13486500630838488650.a, A000045, A000045.P11838749114346432762.a]

end A187179

/-! ## A187179.P12224072279857948066

`A001611(n+1)+5`
-/

namespace A187179.P12224072279857948066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 (n + 1) + 5

end

end A187179.P12224072279857948066

namespace A187179

/-- `A001611(n+1)+5` -/
def P12224072279857948066.Spec : Prop :=
  ∀ n, P12224072279857948066.a n = A187179 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12224072279857948066.correct : P12224072279857948066.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187179] [A187179.P12224072279857948066.a, A187179.P8637583078986797248.a] [A001611, A001611.P16593652898942925329.a, A000045, A000045.P11838749114346432762.a]

end A187179

/-! ## A187179.P958357867471204222

`A000071(n+1)+7`
-/

namespace A187179.P958357867471204222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1) + 7

end

end A187179.P958357867471204222

namespace A187179

/-- `A000071(n+1)+7` -/
def P958357867471204222.Spec : Prop :=
  ∀ n, P958357867471204222.a n = A187179 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P958357867471204222.correct : P958357867471204222.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187179] [A187179.P958357867471204222.a, A187179.P8637583078986797248.a] [A000071, A000071.P17543778731970887199.a, A000045, A000045.P11838749114346432762.a]

end A187179

/-! ## A187179.P12696130072084972338

`A212804(n+2)+6`
-/

namespace A187179.P12696130072084972338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (n + 2) + 6

end

end A187179.P12696130072084972338

namespace A187179

/-- `A212804(n+2)+6` -/
def P12696130072084972338.Spec : Prop :=
  ∀ n, P12696130072084972338.a n = A187179 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12696130072084972338.correct : P12696130072084972338.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187179] [A187179.P12696130072084972338.a, A187179.P8637583078986797248.a] [A212804, A212804.P11720252403142705008.a]

end A187179

/-! ## A187179.P454838519988561268

`A324969(n+2)+6`
-/

namespace A187179.P454838519988561268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324969 (n + 2) + 6

end

end A187179.P454838519988561268

namespace A187179

/-- `A324969(n+2)+6` -/
def P454838519988561268.Spec : Prop :=
  ∀ n, P454838519988561268.a n = A187179 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P454838519988561268.correct : P454838519988561268.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187179] [A187179.P454838519988561268.a, A187179.P8637583078986797248.a] [A324969, A324969.P8796886275033153302.a]

end A187179

/-! ## A187179.P13036790983600780986

`A079977(2*n)+6`
-/

namespace A187179.P13036790983600780986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079977 (2 * n) + 6

end

end A187179.P13036790983600780986

namespace A187179

/-- `A079977(2*n)+6` -/
def P13036790983600780986.Spec : Prop :=
  ∀ n, P13036790983600780986.a n = A187179 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13036790983600780986.correct : P13036790983600780986.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187179] [A187179.P13036790983600780986.a, A187179.P8637583078986797248.a] [A079977, A079977.P5176003512458126171.a]

end A187179

/-! ## A187179.P15770162176999414701

`6-A152163(n+3)`
-/

namespace A187179.P15770162176999414701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 - A152163 (n + 3)

end

end A187179.P15770162176999414701

namespace A187179

/-- `6-A152163(n+3)` -/
def P15770162176999414701.Spec : Prop :=
  ∀ n, P15770162176999414701.a n = A187179 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15770162176999414701.correct : P15770162176999414701.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187179] [A187179.P15770162176999414701.a, A187179.P8637583078986797248.a] [A152163, A152163.P15912959983015136417.a]

end A187179

/-! ## A187179.P12521875379428797158

`A226649(2*n)+7`
-/

namespace A187179.P12521875379428797158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226649 (2 * n) + 7

end

end A187179.P12521875379428797158

namespace A187179

/-- `A226649(2*n)+7` -/
def P12521875379428797158.Spec : Prop :=
  ∀ n, P12521875379428797158.a n = A187179 (n + 1)

end A187179

/-! ## A187179.P4920630583090500508

`A174619(2*n+1)+6`
-/

namespace A187179.P4920630583090500508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174619 (2 * n + 1) + 6

end

end A187179.P4920630583090500508

namespace A187179

/-- `A174619(2*n+1)+6` -/
def P4920630583090500508.Spec : Prop :=
  ∀ n, P4920630583090500508.a n = A187179 (n + 1)

end A187179

/-!
# A187180: Parse the infinite string 0101010101... into distinct phrases 0, 1, 01, 010, 10, ...; a(n) = length of n-th phrase.

The programs for A187180, the canonical program `A187180.P4333977483086420231` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187180 has offset 1).

The definition of A187180 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A187180.P14010742024772414978

`ogf((1+x^2+x^3-2x^4+x^5)/(1-x-x^4+x^5))`
-/

namespace A187180.P14010742024772414978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 1, 1, -2, 1] [1, -1, 0, 0, -1, 1] n

end

end A187180.P14010742024772414978

namespace A187180

/-- `ogf((1+x^2+x^3-2x^4+x^5)/(1-x-x^4+x^5))` -/
def P14010742024772414978.Spec : Prop :=
  ∀ n, P14010742024772414978.a n = A187180 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14010742024772414978.correct : P14010742024772414978.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A187180, Nat.add_sub_cancel, A187180.P14010742024772414978.a, A187180.P4333977483086420231.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A187180

/-! ## A187180.P4333977483086420231

`a(n-1)+a(n-4)-a(n-5)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=2, a(5)=3`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187180

/-- `a(n-1)+a(n-4)-a(n-5)` -/
def P4333977483086420231.Spec : Prop :=
  ∀ n, P4333977483086420231.a n = A187180 (n + 1)

theorem P4333977483086420231.correct : P4333977483086420231.Spec := by
  intro n
  simp only [A187180, Nat.add_sub_cancel]

end A187180

/-! ## A187180.P10441445030152524110

`floor(∑[n]/or(2, n))+1`
-/

namespace A187180.P10441445030152524110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (Nat.lor 2 n : ℚ)⌋ + 1

end

end A187180.P10441445030152524110

namespace A187180

/-- `floor(∑[n]/or(2, n))+1` -/
def P10441445030152524110.Spec : Prop :=
  ∀ n, P10441445030152524110.a n = A187180 (n + 1)

end A187180

/-! ## A187180.P4921137230486461024

`n+2-fp[n*gcd(2, n)]`
-/

namespace A187180.P4921137230486461024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.gcd 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - (SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℤ)

end

end A187180.P4921137230486461024

namespace A187180

/-- `n+2-fp[n*gcd(2, n)]` -/
def P4921137230486461024.Spec : Prop :=
  ∀ n, P4921137230486461024.a n = A187180 (n + 1)

end A187180

/-! ## A187180.P17048638433518066026

`floor(cosh(log(n%4+n+1)))`
-/

namespace A187180.P17048638433518066026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cosh (Real.log ((n % 4 + (n + 1) : ℕ) : ℝ))⌋

end

end A187180.P17048638433518066026

namespace A187180

/-- `floor(cosh(log(n%4+n+1)))` -/
def P17048638433518066026.Spec : Prop :=
  ∀ n, P17048638433518066026.a n = A187180 (n + 1)

end A187180

/-! ## A187180.P11753930273678863169

`2+a(n-4)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=2`
-/

namespace A187180.P11753930273678863169
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 3, 2] fun n a =>
  2 + a (n - 4)

end

end A187180.P11753930273678863169

namespace A187180

/-- `2+a(n-4)` -/
def P11753930273678863169.Spec : Prop :=
  ∀ n, (P11753930273678863169.a n : ℤ) = A187180 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11753930273678863169.correct : P11753930273678863169.Spec := by
  sequence_tactic Tactics.keepers_merged [A187180] [A187180.P11753930273678863169.a, A187180.P4333977483086420231.a] []

end A187180

/-! ## A187180.P5143023193134362966

`n-and(-2, a(n-2))` with `a(0)=1, a(1)=1`
-/

namespace A187180.P5143023193134362966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (n : ℤ) - Int.land (-2) (a (n - 2))

end

end A187180.P5143023193134362966

namespace A187180

/-- `n-and(-2, a(n-2))` -/
def P5143023193134362966.Spec : Prop :=
  ∀ n, P5143023193134362966.a n = A187180 (n + 1)

end A187180

/-! ## A187180.P8563150722513729555

`ceil((n+1)²/or(5, 2*n))`
-/

namespace A187180.P8563150722513729555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n + 1) ^ 2 : ℚ) / (Nat.lor 5 (2 * n) : ℚ)⌉

end

end A187180.P8563150722513729555

namespace A187180

/-- `ceil((n+1)²/or(5, 2*n))` -/
def P8563150722513729555.Spec : Prop :=
  ∀ n, P8563150722513729555.a n = A187180 (n + 1)

end A187180

/-! ## A187180.P1187614201137253411

`∑[and(2, n)-a(n-1)]` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A187180.P1187614201137253411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1] fun n f1 =>
  (Nat.land 2 n : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187180.P1187614201137253411

namespace A187180

/-- `∑[and(2, n)-a(n-1)]` -/
def P1187614201137253411.Spec : Prop :=
  ∀ n, P1187614201137253411.a n = A187180 (n + 1)

end A187180

/-! ## A187180.P4581437098303169065

`∑[floor(a(n-4))]` with `a(0)=1, a(1)=0, a(2)=1, a(3)=1, a(4)=-1, a(5)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A187180.P4581437098303169065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1, 1, -1, 1] fun n f1 =>
  f1 (n - 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187180.P4581437098303169065

namespace A187180

/-- `∑[floor(a(n-4))]` -/
def P4581437098303169065.Spec : Prop :=
  ∀ n, P4581437098303169065.a n = A187180 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4581437098303169065.correct : P4581437098303169065.Spec := by
  sequence_tactic Tactics.keepers_merged [A187180] [A187180.P4581437098303169065.f1, A187180.P4581437098303169065.a, A187180.P4333977483086420231.a] []

end A187180

/-! ## A187180.P2761928705501408403

`2-floor(-a(n-4))` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A187180.P2761928705501408403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 3, 2] fun n a =>
  2 - (-a (n - 4))

end

end A187180.P2761928705501408403

namespace A187180

/-- `2-floor(-a(n-4))` -/
def P2761928705501408403.Spec : Prop :=
  ∀ n, P2761928705501408403.a n = A187180 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2761928705501408403.correct : P2761928705501408403.Spec := by
  sequence_tactic Tactics.keepers_merged [A187180] [A187180.P2761928705501408403.a, A187180.P4333977483086420231.a] []

end A187180

/-! ## A187180.P14062729911994872793

`2-ceil(-a(n-4))` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=2`

`ceil` is left out, it is the identity on integers.
-/

namespace A187180.P14062729911994872793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 3, 2] fun n a =>
  2 - (-a (n - 4))

end

end A187180.P14062729911994872793

namespace A187180

/-- `2-ceil(-a(n-4))` -/
def P14062729911994872793.Spec : Prop :=
  ∀ n, P14062729911994872793.a n = A187180 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14062729911994872793.correct : P14062729911994872793.Spec := by
  sequence_tactic Tactics.keepers_merged [A187180] [A187180.P14062729911994872793.a, A187180.P4333977483086420231.a] []

end A187180

/-! ## A187180.P9291395956908852864

`2-round(-a(n-4))` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=2`

`round` is left out, it is the identity on integers.
-/

namespace A187180.P9291395956908852864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 3, 2] fun n a =>
  2 - (-a (n - 4))

end

end A187180.P9291395956908852864

namespace A187180

/-- `2-round(-a(n-4))` -/
def P9291395956908852864.Spec : Prop :=
  ∀ n, P9291395956908852864.a n = A187180 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9291395956908852864.correct : P9291395956908852864.Spec := by
  sequence_tactic Tactics.keepers_merged [A187180] [A187180.P9291395956908852864.a, A187180.P4333977483086420231.a] []

end A187180

/-! ## A187180.P4311702341185588913

`n-2*floor(a(n-2)/2)` with `a(0)=1, a(1)=1`
-/

namespace A187180.P4311702341185588913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (n : ℤ) - 2 * ⌊(a (n - 2) : ℚ) / 2⌋

end

end A187180.P4311702341185588913

namespace A187180

/-- `n-2*floor(a(n-2)/2)` -/
def P4311702341185588913.Spec : Prop :=
  ∀ n, P4311702341185588913.a n = A187180 (n + 1)

end A187180

/-! ## A187180.P12461595508684249766

`∑[(-a(n-2))^(n-3)]` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A187180.P12461595508684249766
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 0, 1] fun n f1 =>
  (-f1 (n - 2)) ^ ((n : ℤ) - 3 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187180.P12461595508684249766

namespace A187180

/-- `∑[(-a(n-2))^(n-3)]` -/
def P12461595508684249766.Spec : Prop :=
  ∀ n, P12461595508684249766.a n = (A187180 (n + 1) : ℚ)

end A187180

/-! ## A187180.P13440712878624331862

`∑[1/a(n-4)]` with `a(0)=1, a(1)=0, a(2)=1, a(3)=1, a(4)=-1, a(5)=1`
-/

namespace A187180.P13440712878624331862
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 0, 1, 1, -1, 1] fun n f1 =>
  1 / f1 (n - 4)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187180.P13440712878624331862

namespace A187180

/-- `∑[1/a(n-4)]` -/
def P13440712878624331862.Spec : Prop :=
  ∀ n, P13440712878624331862.a n = (A187180 (n + 1) : ℚ)

end A187180

/-! ## A187180.P8212733916124002341

`∑[a(n-4)^3]` with `a(0)=1, a(1)=0, a(2)=1, a(3)=1, a(4)=-1, a(5)=1`
-/

namespace A187180.P8212733916124002341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1, 1, -1, 1] fun n f1 =>
  f1 (n - 4) ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187180.P8212733916124002341

namespace A187180

/-- `∑[a(n-4)^3]` -/
def P8212733916124002341.Spec : Prop :=
  ∀ n, P8212733916124002341.a n = A187180 (n + 1)

end A187180

/-! ## A187180.P10452878781222307607

`ceil((n+1)*(n+1)/or(5, 2*n))`
-/

namespace A187180.P10452878781222307607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℚ) * ((n + 1 : ℚ) / (Nat.lor 5 (2 * n) : ℚ))⌉

end

end A187180.P10452878781222307607

namespace A187180

/-- `ceil((n+1)*(n+1)/or(5, 2*n))` -/
def P10452878781222307607.Spec : Prop :=
  ∀ n, P10452878781222307607.a n = A187180 (n + 1)

end A187180

/-! ## A187180.P13757461429840401367

`n+2-fp[(2*n)^and(1, n+1)]`
-/

namespace A187180.P13757461429840401367
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n) ^ Nat.land 1 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - (SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℤ)

end

end A187180.P13757461429840401367

namespace A187180

/-- `n+2-fp[(2*n)^and(1, n+1)]` -/
def P13757461429840401367.Spec : Prop :=
  ∀ n, P13757461429840401367.a n = A187180 (n + 1)

end A187180

/-! ## A187180.P2443435297420849920

`n+2-fp[2*n/xor(n, n+1)]`
-/

namespace A187180.P2443435297420849920
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n : ℚ) / (Nat.xor n (n + 1) : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - (SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0 : ℤ)

end

end A187180.P2443435297420849920

namespace A187180

/-- `n+2-fp[2*n/xor(n, n+1)]` -/
def P2443435297420849920.Spec : Prop :=
  ∀ n, P2443435297420849920.a n = A187180 (n + 1)

end A187180

/-!
# A187181: Parse the infinite string 012012012012... into distinct phrases 0, 1, 2, 01, 20, 12, 012, ...; a(n) = length of n-th phrase.

The programs for A187181, the canonical program `A187181.P16622616558857538043` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187181 has offset 1).

The definition of A187181 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A187181.P16622616558857538043

`ogf((1+x^3+x^6+x^7-x^8-x^10+x^11)/(1-x-x^9+x^10))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187181

/-- `ogf((1+x^3+x^6+x^7-x^8-x^10+x^11)/(1-x-x^9+x^10))` -/
def P16622616558857538043.Spec : Prop :=
  ∀ n, P16622616558857538043.a n = A187181 (n + 1)

theorem P16622616558857538043.correct : P16622616558857538043.Spec := by
  intro n
  simp only [A187181, Nat.add_sub_cancel]

end A187181

/-! ## A187181.P16996402979888159769

`∑{digits}[A165301(n+1), A003520(#)]`
-/

namespace A187181.P16996402979888159769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165301 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A003520 x).sum

end

end A187181.P16996402979888159769

namespace A187181

/-- `∑{digits}[A165301(n+1), A003520(#)]` -/
def P16996402979888159769.Spec : Prop :=
  ∀ n, P16996402979888159769.a n = A187181 (n + 1)

end A187181

/-! ## A187181.P7360417211593721901

`char[1]+∑[A049347(A071619(n))]`
-/

namespace A187181.P7360417211593721901
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 (A071619 n).toNat

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A187181.P7360417211593721901

namespace A187181

/-- `char[1]+∑[A049347(A071619(n))]` -/
def P7360417211593721901.Spec : Prop :=
  ∀ n, P7360417211593721901.a n = A187181 (n + 1)

end A187181

/-! ## A187181.P6476450187330902741

`A028310(∑[A049347(A071619(n))])`
-/

namespace A187181.P6476450187330902741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 (A071619 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A187181.P6476450187330902741

namespace A187181

/-- `A028310(∑[A049347(A071619(n))])` -/
def P6476450187330902741.Spec : Prop :=
  ∀ n, P6476450187330902741.a n = A187181 (n + 1)

end A187181

/-! ## A187181.P6830829364054111502

`∑[A049347(A071619(n))]-A159075(n)`
-/

namespace A187181.P6830829364054111502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 (A071619 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A159075 n

end

end A187181.P6830829364054111502

namespace A187181

/-- `∑[A049347(A071619(n))]-A159075(n)` -/
def P6830829364054111502.Spec : Prop :=
  ∀ n, P6830829364054111502.a n = A187181 (n + 1)

end A187181

/-! ## A187181.P9669582455903435212

`∑[A049347(A071619(n))]+A055672(2*n)`
-/

namespace A187181.P9669582455903435212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 (A071619 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + A055672 (2 * n)

end

end A187181.P9669582455903435212

namespace A187181

/-- `∑[A049347(A071619(n))]+A055672(2*n)` -/
def P9669582455903435212.Spec : Prop :=
  ∀ n, P9669582455903435212.a n = A187181 (n + 1)

end A187181

/-!
# A187182: Parse the infinite string 0123012301230123... into distinct phrases 0, 1, 2, 3, 01, 23, 012, ...; a(n) = length of n-th phrase.

The programs for A187182, there is no canonical definition to state claims against.
-/

/-! ## A187182.P4947362552182838223

`∑{digits}[A165302(n+1), gcd(5, #)]`
-/

namespace A187182.P4947362552182838223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165302 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => Nat.gcd 5 x).sum

end

end A187182.P4947362552182838223

/-! ## A187182.P12601191998071435624

`∑{digits}[A165302(n+1), A000164(#)]`
-/

namespace A187182.P12601191998071435624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165302 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000164 x).sum

end

end A187182.P12601191998071435624

/-! ## A187182.P2345047619289165737

`∑{digits}[A165302(n+1), A000322(#)]`
-/

namespace A187182.P2345047619289165737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165302 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000322 x).sum

end

end A187182.P2345047619289165737

/-! ## A187182.P13493079623941862575

`∑{digits}[A165302(n+1), A001263(#)]`
-/

namespace A187182.P13493079623941862575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165302 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A001263 x).sum

end

end A187182.P13493079623941862575

/-! ## A187182.P16224375748564013084

`∑{digits}[A165302(n+1), A008277(#)]`
-/

namespace A187182.P16224375748564013084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165302 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A008277 x).sum

end

end A187182.P16224375748564013084

/-!
# A187183: Parse the infinite string 012340123401234012340... into distinct phrases 0, 1, 2, 3, 4, 01, 23, 40, 12, ...; a(n) = length of n-th phrase.

The programs for A187183, there is no canonical definition to state claims against.
-/

/-! ## A187183.P17606031154281193

`∑{digits}[A165303(n+1), A000164(#)]`
-/

namespace A187183.P17606031154281193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165303 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000164 x).sum

end

end A187183.P17606031154281193

/-! ## A187183.P3694897218776869310

`∑{digits}[A165303(n+1), A003639(#)]`
-/

namespace A187183.P3694897218776869310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165303 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A003639 x).sum

end

end A187183.P3694897218776869310

/-! ## A187183.P4858891966710371433

`∑{digits}[A165303(n+1), A007732(#)]`
-/

namespace A187183.P4858891966710371433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165303 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A007732 x).sum

end

end A187183.P4858891966710371433

/-! ## A187183.P14862115334882709098

`∑{digits}[A165303(n+1), A007737(#)]`
-/

namespace A187183.P14862115334882709098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165303 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A007737 x).sum

end

end A187183.P14862115334882709098

/-! ## A187183.P10868547236449592641

`∑{digits}[A165303(n+1), A179775(#)]`
-/

namespace A187183.P10868547236449592641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165303 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A179775 x).sum

end

end A187183.P10868547236449592641

/-!
# A187184: Parse the infinite string 0123450123450123450... into distinct phrases 0, 1, 2, 3, 4, 5, 01, 23, 45, 012, 34, ...; a(n) = length of n-th phrase.

The programs for A187184, there is no canonical definition to state claims against.
-/

/-! ## A187184.P16390834815074248732

`∑{digits}[A165304(n+1), A000164(#)]`
-/

namespace A187184.P16390834815074248732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165304 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000164 x).sum

end

end A187184.P16390834815074248732

/-! ## A187184.P6217858817596480357

`∑{digits}[A165304(n+1), A003639(#)]`
-/

namespace A187184.P6217858817596480357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165304 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A003639 x).sum

end

end A187184.P6217858817596480357

/-! ## A187184.P16342656086108317786

`∑{digits}[A165304(n+1), A007732(#)]`
-/

namespace A187184.P16342656086108317786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165304 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A007732 x).sum

end

end A187184.P16342656086108317786

/-! ## A187184.P7011719825654257463

`∑{digits}[A165304(n+1), A007737(#)]`
-/

namespace A187184.P7011719825654257463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165304 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A007737 x).sum

end

end A187184.P7011719825654257463

/-! ## A187184.P2190885385113277176

`∑{digits}[A165304(n+1), A043290(#)]`
-/

namespace A187184.P2190885385113277176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165304 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A043290 x).sum

end

end A187184.P2190885385113277176

/-!
# A187185: Parse the infinite string 0123456012345601234560... into distinct phrases 0, 1, 2, 3, 4, 5, 6, 01, 23, 45, 60, 12, 34, 56, 012, ...; a(n) = length of n-th phrase.

The programs for A187185, there is no canonical definition to state claims against.
-/

/-! ## A187185.P8574217885733532923

`∑[char[7*A338211(n)]]`
-/

namespace A187185.P8574217885733532923
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A338211 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187185.P8574217885733532923

/-! ## A187185.P18150969347390508025

`∑[char[7*A394901(n)]]`
-/

namespace A187185.P18150969347390508025
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A394901 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187185.P18150969347390508025

/-! ## A187185.P38357984567811121

`∑[char[7*A377941(n+1)]]`
-/

namespace A187185.P38357984567811121
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A377941 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187185.P38357984567811121

/-! ## A187185.P2087648152880791046

`∑[char[7*A377942(n+1)]]`
-/

namespace A187185.P2087648152880791046
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A377942 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A187185.P2087648152880791046

/-!
# A187186: Parse the infinite string 0123456701234567012345670... into distinct phrases 0, 1, 2, 3, 4, 5, 6, 7, 01, 23, 45, 67, 012, 34, ...; a(n) = length of n-th phrase.

The programs for A187186, there is no canonical definition to state claims against.
-/

/-! ## A187186.P18356023482026956353

`∑{digits}[A165306(n+1), A057427(#)]`
-/

namespace A187186.P18356023482026956353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165306 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A057427 x).sum

end

end A187186.P18356023482026956353

/-! ## A187186.P1369529355044434186

`∑{digits}[A165306(n+1), A121657(#)]`
-/

namespace A187186.P1369529355044434186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165306 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A121657 x).sum

end

end A187186.P1369529355044434186

/-! ## A187186.P2130521090550530445

`∑{digits}[A165306(n+1), A152847(#)]`
-/

namespace A187186.P2130521090550530445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165306 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A152847 x).sum

end

end A187186.P2130521090550530445

/-! ## A187186.P12388958724177541007

`∑{digits}[A165306(n+1), A262432(#)]`
-/

namespace A187186.P12388958724177541007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165306 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A262432 x).sum

end

end A187186.P12388958724177541007

/-!
# A187187: Parse the infinite string 0123456780123456780123456780... into distinct phrases 0, 1, 2, 3, 4, 5, 6, 7, 8, 01, 23, 45, 67, 80, 12, 34, 56, 78, 012, ...; a(n) = length of n-th phrase.

The programs for A187187, there is no canonical definition to state claims against.
-/

/-! ## A187187.P6132041622149448489

`∑{digits}[A165307(n+1), A008406(#)]`
-/

namespace A187187.P6132041622149448489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165307 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A008406 x).sum

end

end A187187.P6132041622149448489

/-! ## A187187.P15642785476295953048

`∑{digits}[A165307(n+1), A039735(#)]`
-/

namespace A187187.P15642785476295953048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165307 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A039735 x).sum

end

end A187187.P15642785476295953048

/-! ## A187187.P17479202442407280468

`∑{digits}[A165307(n+1), A043562(#)]`
-/

namespace A187187.P17479202442407280468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165307 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A043562 x).sum

end

end A187187.P17479202442407280468

/-! ## A187187.P6431663435634847511

`∑{digits}[A165307(n+1), A055642(#)]`
-/

namespace A187187.P6431663435634847511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165307 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A055642 x).sum

end

end A187187.P6431663435634847511

/-! ## A187187.P12405814830619723916

`∑{digits}[A165307(n+1), A187188(#)]`
-/

namespace A187187.P12405814830619723916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165307 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A187188 x).sum

end

end A187187.P12405814830619723916

/-!
# A187188: Parse the infinite string 0123456789012345678901234567890... into distinct phrases 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 01, 23, 45, 67, 89, 012, 34, 56, 78, 90, 12, 345, ...; a(n) = length of n-th phrase.

The programs for A187188, there is no canonical definition to state claims against.
-/

/-! ## A187188.P11410614953358041064

`A043568(A010785(n)*A282318(n+2))`
-/

namespace A187188.P11410614953358041064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043568 (A010785 n * A282318 (n + 2)).toNat

end

end A187188.P11410614953358041064

/-!
# A187189: T(n,k) = Number of n-turn rook's tours on a k X k board summed over all starting positions.

The programs for A187189, there is no canonical definition to state claims against.
-/

/-! ## A187189.P4051944754279959608

`A241464(A056152(n+2))+A187286(n+1)`
-/

namespace A187189.P4051944754279959608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241464 (A056152 (n + 2)).toNat + A187286 (n + 1)

end

end A187189.P4051944754279959608

/-! ## A187189.P13512093383830028925

`A308276(A046441(n+1))+A118759(A059268(n)*A187296(n+1))`
-/

namespace A187189.P13512093383830028925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308276 (A046441 (n + 1)).toNat + A118759 (A059268 n * A187296 (n + 1)).toNat

end

end A187189.P13512093383830028925

/-!
# A187190: Number of 3-turn rook's tours on an n X n board summed over all starting positions.

The programs for A187190, the canonical program `A187190.P16522251752936815783` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187190 has offset 1).

The definition of A187190 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187190.P16522251752936815783

`ogf((8x+68x^2+20x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187190

/-- `ogf((8x+68x^2+20x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P16522251752936815783.Spec : Prop :=
  ∀ n, P16522251752936815783.a n = A187190 (n + 1)

theorem P16522251752936815783.correct : P16522251752936815783.Spec := by
  intro n
  simp only [A187190, Nat.add_sub_cancel]

end A187190

/-! ## A187190.P15244722794787744571

`4*(n+1)^4-10*(n+1)^3+6*(n+1)²`
-/

namespace A187190.P15244722794787744571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * (n + 1) ^ 4 : ℤ) - (10 * (n + 1) ^ 3 : ℤ) + (6 * (n + 1) ^ 2 : ℤ)

end

end A187190.P15244722794787744571

namespace A187190

/-- `4*(n+1)^4-10*(n+1)^3+6*(n+1)²` -/
def P15244722794787744571.Spec : Prop :=
  ∀ n, P15244722794787744571.a n = A187190 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15244722794787744571.correct : P15244722794787744571.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A187190, Nat.add_sub_cancel, A187190.P15244722794787744571.a, A187190.P16522251752936815783.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A187190

/-! ## A187190.P13566467071027983299

`lcm(n, Δ[(1-n²)²])-n`
-/

namespace A187190.P13566467071027983299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n ^ 2 : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm (n : ℤ) (f1 (n + 1) - f1 n) : ℤ) - (n : ℤ)

end

end A187190.P13566467071027983299

namespace A187190

/-- `lcm(n, Δ[(1-n²)²])-n` -/
def P13566467071027983299.Spec : Prop :=
  ∀ n, P13566467071027983299.a n = A187190 (n + 1)

end A187190

/-! ## A187190.P18316096832420471742

`2*C(2*n, 2)/(1/(n+1))²`
-/

namespace A187190.P18316096832420471742
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * Nat.choose (2 * n) 2 : ℚ) / (1 / (n + 1 : ℚ)) ^ 2

end

end A187190.P18316096832420471742

namespace A187190

/-- `2*C(2*n, 2)/(1/(n+1))²` -/
def P18316096832420471742.Spec : Prop :=
  ∀ n, P18316096832420471742.a n = (A187190 (n + 1) : ℚ)

end A187190

/-! ## A187190.P9266267643097321766

`and(2*(n+1)²*C(2*n, 2), -2)`
-/

namespace A187190.P9266267643097321766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (2 * (n + 1) ^ 2 * Nat.choose (2 * n) 2 : ℤ) (-2)

end

end A187190.P9266267643097321766

namespace A187190

/-- `and(2*(n+1)²*C(2*n, 2), -2)` -/
def P9266267643097321766.Spec : Prop :=
  ∀ n, P9266267643097321766.a n = A187190 (n + 1)

end A187190

/-! ## A187190.P6971744701941038252

`lcm(2*n, (n+1)*(2-(2*n+1)*2*n))`
-/

namespace A187190.P6971744701941038252
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (2 * n : ℤ) ((n + 1 : ℤ) * (2 - ((2 * n + 1) * (2 * n) : ℤ)))

end

end A187190.P6971744701941038252

namespace A187190

/-- `lcm(2*n, (n+1)*(2-(2*n+1)*2*n))` -/
def P6971744701941038252.Spec : Prop :=
  ∀ n, (P6971744701941038252.a n : ℤ) = A187190 (n + 1)

end A187190

/-! ## A187190.P16745246083604110375

`n*record[Δ[(n*(2-n))²]]-n`
-/

namespace A187190.P16745246083604110375
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * (2 - (n : ℤ))) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℤ)

end

end A187190.P16745246083604110375

namespace A187190

/-- `n*record[Δ[(n*(2-n))²]]-n` -/
def P16745246083604110375.Spec : Prop :=
  ∀ n, P16745246083604110375.a n = A187190 (n + 1)

end A187190

/-! ## A187190.P5508502795992355400

`A279905(Δ[n²])/2`
-/

namespace A187190.P5508502795992355400
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A279905 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A187190.P5508502795992355400

namespace A187190

/-- `A279905(Δ[n²])/2` -/
def P5508502795992355400.Spec : Prop :=
  ∀ n, P5508502795992355400.a n = (A187190 (n + 1) : ℚ)

end A187190

/-! ## A187190.P13404989531411597466

`∑{#}[n, ((#+#)*2*n+n-1)*2*n]`
-/

namespace A187190.P13404989531411597466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (((k + k) * (2 * n) : ℤ) + ((n : ℤ) - 1)) * (2 * n : ℤ)

end

end A187190.P13404989531411597466

namespace A187190

/-- `∑{#}[n, ((#+#)*2*n+n-1)*2*n]` -/
def P13404989531411597466.Spec : Prop :=
  ∀ n, P13404989531411597466.a n = A187190 (n + 1)

end A187190

/-!
# A187191: Number of 4-turn rook's tours on an n X n board summed over all starting positions.

The programs for A187191, the canonical program `A187191.P14870004376443903265` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187191 has offset 1).

The definition of A187191 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187191.P3282873118277108012

`ogf((8x+240x^2+600x^3+112x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A187191.P3282873118277108012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 8, 240, 600, 112] [1, -6, 15, -20, 15, -6, 1] n

end

end A187191.P3282873118277108012

namespace A187191

/-- `ogf((8x+240x^2+600x^3+112x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P3282873118277108012.Spec : Prop :=
  ∀ n, P3282873118277108012.a n = A187191 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3282873118277108012.correct : P3282873118277108012.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187191] [A187191.P3282873118277108012.a, A187191.P14870004376443903265.a] [A000217, A000217.P10269402890581615239.a, A260260, A260260.P14420548649296281513.a]

end A187191

/-! ## A187191.P4120478342741271414

`8*(n+1)^5-34*(n+1)^4+48*(n+1)^3-22*(n+1)²`
-/

namespace A187191.P4120478342741271414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 * (n + 1) ^ 5 : ℤ) - (34 * (n + 1) ^ 4 : ℤ) + (48 * (n + 1) ^ 3 : ℤ) - (22 * (n + 1) ^ 2 : ℤ)

end

end A187191.P4120478342741271414

namespace A187191

/-- `8*(n+1)^5-34*(n+1)^4+48*(n+1)^3-22*(n+1)²` -/
def P4120478342741271414.Spec : Prop :=
  ∀ n, P4120478342741271414.a n = A187191 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4120478342741271414.correct : P4120478342741271414.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A187191] [A187191.P4120478342741271414.a, A187191.P14870004376443903265.a] [A000217, A000217.P10269402890581615239.a, A260260, A260260.P14420548649296281513.a]

end A187191

/-! ## A187191.P14870004376443903265

`(A260260(n)+A000217(n))*(n+1)²`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A187191

/-- `(A260260(n)+A000217(n))*(n+1)²` -/
def P14870004376443903265.Spec : Prop :=
  ∀ n, P14870004376443903265.a n = A187191 (n + 1)

theorem P14870004376443903265.correct : P14870004376443903265.Spec := by
  intro n
  simp only [A187191, Nat.add_sub_cancel]

end A187191

/-! ## A187191.P12816356801760326898

`(A057566(2*n)-n²)*2*(n+1)²`
-/

namespace A187191.P12816356801760326898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A057566 (2 * n) - (n ^ 2 : ℤ)) * (2 * (n + 1) ^ 2 : ℤ)

end

end A187191.P12816356801760326898

namespace A187191

/-- `(A057566(2*n)-n²)*2*(n+1)²` -/
def P12816356801760326898.Spec : Prop :=
  ∀ n, P12816356801760326898.a n = A187191 (n + 1)

end A187191

/-! ## A187191.P1320963676720225568

`∑[2*lcm(n, 3*n+1)]*A014848(A004273(n))`
-/

namespace A187191.P1320963676720225568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.lcm n (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A014848 (A004273 n).toNat

end

end A187191.P1320963676720225568

namespace A187191

/-- `∑[2*lcm(n, 3*n+1)]*A014848(A004273(n))` -/
def P1320963676720225568.Spec : Prop :=
  ∀ n, P1320963676720225568.a n = A187191 (n + 1)

end A187191

/-! ## A187191.P5196957593124654233

`A014848(A004273(n))*A035006(n+1)`
-/

namespace A187191.P5196957593124654233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014848 (A004273 n).toNat * A035006 (n + 1)

end

end A187191.P5196957593124654233

namespace A187191

/-- `A014848(A004273(n))*A035006(n+1)` -/
def P5196957593124654233.Spec : Prop :=
  ∀ n, P5196957593124654233.a n = A187191 (n + 1)

end A187191

/-! ## A187191.P8976524990316922059

`n*(n+1)²*A000124(eq[n, n*n%4])`
-/

namespace A187191.P8976524990316922059
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (n % 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n * (n + 1) ^ 2 : ℤ) * A000124 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A187191.P8976524990316922059

namespace A187191

/-- `n*(n+1)²*A000124(eq[n, n*n%4])` -/
def P8976524990316922059.Spec : Prop :=
  ∀ n, P8976524990316922059.a n = A187191 (n + 1)

end A187191

/-!
# A187192: Number of 5-turn rook's tours on an n X n board summed over all starting positions.

The programs for A187192, the canonical program `A187192.P9941186061569523802` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A187192 has offset 1).

The definition of A187192 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A187192.P9941186061569523802

`16*(n+1)^6-98*(n+1)^5+228*(n+1)^4-238*(n+1)^3+92*(n+1)²`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A187192

/-- `16*(n+1)^6-98*(n+1)^5+228*(n+1)^4-238*(n+1)^3+92*(n+1)²` -/
def P9941186061569523802.Spec : Prop :=
  ∀ n, P9941186061569523802.a n = A187192 (n + 1)

theorem P9941186061569523802.correct : P9941186061569523802.Spec := by
  intro n
  simp only [A187192, Nat.add_sub_cancel]

end A187192

/-! ## A187192.P13221470691899070217

`A187189(A167499(n+3))`
-/

namespace A187192.P13221470691899070217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187189 (A167499 (n + 3)).toNat

end

end A187192.P13221470691899070217

namespace A187192

/-- `A187189(A167499(n+3))` -/
def P13221470691899070217.Spec : Prop :=
  ∀ n, P13221470691899070217.a n = A187192 (n + 1)

end A187192

/-!
# A187193: Number of 6-turn rook's tours on an n X n board summed over all starting positions.

The programs for A187193, there is no canonical definition to state claims against.
-/

/-! ## A187193.P15285913672140177397

`A187189(A056115(n)+21)`
-/

namespace A187193.P15285913672140177397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187189 (A056115 n + 21).toNat

end

end A187193.P15285913672140177397

/-!
# A187194: Number of 7-turn rook's tours on an n X n board summed over all starting positions.

The programs for A187194, there is no canonical definition to state claims against.
-/

/-! ## A187194.P2026781014577901146

`A187189(A167487(n+5))`
-/

namespace A187194.P2026781014577901146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187189 (A167487 (n + 5)).toNat

end

end A187194.P2026781014577901146

/-!
# A187195: Number of 8-turn rook's tours on an n X n board summed over all starting positions.

The programs for A187195, there is no canonical definition to state claims against.
-/

/-! ## A187195.P16385138106668017691

`A187189(eq[13, A066657(n)])`
-/

namespace A187195.P16385138106668017691
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187189 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A187195.P16385138106668017691

/-!
# A187196: McKay-Thompson series of class 12E for the Monster group with a(0) = -2.

The programs for A187196, there is no canonical definition to state claims against.
-/

/-! ## A187196.P9944621027586040705

`∑{#}[n, A058574(#)*A058574(n-#)]`
-/

namespace A187196.P9944621027586040705
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A058574 k * A058574 (n - k)

end

end A187196.P9944621027586040705

/-!
# A187197: McKay-Thompson series of class 12E for the Monster group with a(0) = 2.

The programs for A187197, there is no canonical definition to state claims against.
-/

/-! ## A187197.P13924289384988112821

`∑{#}[n, A112165(#)*A112165(n-#)]`
-/

namespace A187197.P13924289384988112821
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A112165 k * A112165 (n - k)

end

end A187197.P13924289384988112821

/-!
# A187199: Parse the Kolakoski sequence A000002 into distinct phrases 1, 2, 21, 12, 122, 1221, 121, 12212, 11, ...; a(n) = length of n-th phrase.

The programs for A187199, there is no canonical definition to state claims against.
-/

/-! ## A187199.P9297863809834451109

`A007302(A316961(n)+A071922(n))`
-/

namespace A187199.P9297863809834451109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007302 (A316961 n + A071922 n).toNat

end

end A187199.P9297863809834451109

