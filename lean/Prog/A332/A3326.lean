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
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C047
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
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B001.C015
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
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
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
import Tactics.Generated.keepers_merged
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers
import Tactics.Generated.unfold_ring
import Tactics.generating_function
import Tactics.recursion_induction
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A332600: Triangle read by rows: T(n,k) = number of edges in a "frame" of size n X k (see Comments in A331457 for definition).

The programs for A332600, there is no canonical definition to state claims against.
-/

/-! ## A332600.P4839540926429046190

`A331454(n+1)-A112802(A006318(n))`
-/

namespace A332600.P4839540926429046190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331454 (n + 1) - A112802 (A006318 n).toNat

end

end A332600.P4839540926429046190

/-!
# A332601: An RNA-type Riordan lower-triangular matrix, read by rows.

The programs for A332601, there is no canonical definition to state claims against.
-/

/-! ## A332601.P10588422585157926279

`A002024(A003056(A290319(n)))`
-/

namespace A332601.P10588422585157926279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A003056 (A290319 n).toNat).toNat

end

end A332601.P10588422585157926279

/-! ## A332601.P6674468466782224288

`A188187(A102702(n))+A128175(n+1)`
-/

namespace A332601.P6674468466782224288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188187 (A102702 n).toNat + A128175 (n + 1)

end

end A332601.P6674468466782224288

/-! ## A332601.P1480399665060798756

`or(A128175(n+1), A316829(A036647(n)))`
-/

namespace A332601.P1480399665060798756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A128175 (n + 1)) (A316829 (A036647 n).toNat)

end

end A332601.P1480399665060798756

/-! ## A332601.P5634596137939572090

`or(A095076(A286781(n)), A128175(n+1))`
-/

namespace A332601.P5634596137939572090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A095076 (A286781 n).toNat) (A128175 (n + 1))

end

end A332601.P5634596137939572090

/-! ## A332601.P8087534813578405074

`or(A128175(n+1), A275305(A284182(n)))`
-/

namespace A332601.P8087534813578405074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A128175 (n + 1)) (A275305 (A284182 n).toNat)

end

end A332601.P8087534813578405074

/-!
# A332602: Tridiagonal matrix M read by antidiagonals: main diagonal is 1,2,2,2,2,..., two adjacent diagonals are 1,1,1,1,1,...

The programs for A332602, the canonical program `A332602.P14134738075230605135` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332602 has offset 0).

The definition of A332602 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A332602.P14134738075230605135

`T(n-2,k-1)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=0, a(4)=2`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332602

/-- `T(n-2,k-1)` -/
def P14134738075230605135.Spec : Prop :=
  ∀ n, (P14134738075230605135.a n : ℤ) = A332602 n

theorem P14134738075230605135.correct : P14134738075230605135.Spec := by
  intro n
  simp only [A332602]

end A332602

/-! ## A332602.P3141249337227269259

`C(2, ceil(sqrt(2*n))²-2*n)`
-/

namespace A332602.P3141249337227269259
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (⌈Real.sqrt (2 * n : ℝ)⌉ ^ 2 - (2 * n : ℤ)).toNat

end

end A332602.P3141249337227269259

namespace A332602

/-- `C(2, ceil(sqrt(2*n))²-2*n)` -/
def P3141249337227269259.Spec : Prop :=
  ∀ n, (P3141249337227269259.a n : ℤ) = A332602 n

end A332602

/-! ## A332602.P3095760006878188462

`abs(Δ[A397085(2*n)])`
-/

namespace A332602.P3095760006878188462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397085 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A332602.P3095760006878188462

namespace A332602

/-- `abs(Δ[A397085(2*n)])` -/
def P3095760006878188462.Spec : Prop :=
  ∀ n, P3095760006878188462.a n = A332602 n

end A332602

/-! ## A332602.P9194196418184823642

`round(acot(A145895(2*n)))`
-/

namespace A332602.P9194196418184823642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (SequenceMachineLib.acot (A145895 (2 * n) : ℝ))

end

end A332602.P9194196418184823642

namespace A332602

/-- `round(acot(A145895(2*n)))` -/
def P9194196418184823642.Spec : Prop :=
  ∀ n, P9194196418184823642.a n = A332602 n

end A332602

/-! ## A332602.P2525567756417915682

`floor((3-acot(n))/A143182(n))`
-/

namespace A332602.P2525567756417915682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 - SequenceMachineLib.acot (n : ℝ)) / (A143182 n : ℝ)⌋

end

end A332602.P2525567756417915682

namespace A332602

/-- `floor((3-acot(n))/A143182(n))` -/
def P2525567756417915682.Spec : Prop :=
  ∀ n, P2525567756417915682.a n = A332602 n

end A332602

/-! ## A332602.P14681399309771528011

`A007877(A115284(n))`
-/

namespace A332602.P14681399309771528011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007877 (A115284 n).toNat

end

end A332602.P14681399309771528011

namespace A332602

/-- `A007877(A115284(n))` -/
def P14681399309771528011.Spec : Prop :=
  ∀ n, P14681399309771528011.a n = A332602 n

end A332602

/-! ## A332602.P12305087806331681388

`A130713(A350962(n))`
-/

namespace A332602.P12305087806331681388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130713 (A350962 n).toNat

end

end A332602.P12305087806331681388

namespace A332602

/-- `A130713(A350962(n))` -/
def P12305087806331681388.Spec : Prop :=
  ∀ n, P12305087806331681388.a n = A332602 n

end A332602

/-! ## A332602.P16063023411675462644

`and(A115284(n), A115381(n))`
-/

namespace A332602.P16063023411675462644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A115284 n) (A115381 n)

end

end A332602.P16063023411675462644

namespace A332602

/-- `and(A115284(n), A115381(n))` -/
def P16063023411675462644.Spec : Prop :=
  ∀ n, P16063023411675462644.a n = A332602 n

end A332602

/-! ## A332602.P2656873516421177594

`A035002(n+1)%A040003(n)`
-/

namespace A332602.P2656873516421177594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A035002 (n + 1)) (A040003 n)

end

end A332602.P2656873516421177594

namespace A332602

/-- `A035002(n+1)%A040003(n)` -/
def P2656873516421177594.Spec : Prop :=
  ∀ n, P2656873516421177594.a n = A332602 n

end A332602

/-! ## A332602.P15404033040461032637

`and(A035002(n+1), A115381(n))`
-/

namespace A332602.P15404033040461032637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A035002 (n + 1)) (A115381 n)

end

end A332602.P15404033040461032637

namespace A332602

/-- `and(A035002(n+1), A115381(n))` -/
def P15404033040461032637.Spec : Prop :=
  ∀ n, P15404033040461032637.a n = A332602 n

end A332602

/-! ## A332602.P3726022787452623480

`and(A035002(n+1), A176040(n))`
-/

namespace A332602.P3726022787452623480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A035002 (n + 1)) (A176040 n)

end

end A332602.P3726022787452623480

namespace A332602

/-- `and(A035002(n+1), A176040(n))` -/
def P3726022787452623480.Spec : Prop :=
  ∀ n, P3726022787452623480.a n = A332602 n

end A332602

/-! ## A332602.P14224437567307650840

`and(A035002(n+1), A153284(n+1))`
-/

namespace A332602.P14224437567307650840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A035002 (n + 1)) (A153284 (n + 1))

end

end A332602.P14224437567307650840

namespace A332602

/-- `and(A035002(n+1), A153284(n+1))` -/
def P14224437567307650840.Spec : Prop :=
  ∀ n, P14224437567307650840.a n = A332602 n

end A332602

/-! ## A332602.P4588415695407844277

`Δ[A316355(A316355(n²))]`
-/

namespace A332602.P4588415695407844277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316355 (A316355 (n ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332602.P4588415695407844277

namespace A332602

/-- `Δ[A316355(A316355(n²))]` -/
def P4588415695407844277.Spec : Prop :=
  ∀ n, P4588415695407844277.a n = A332602 n

end A332602

/-!
# A332603: Working over the alphabet {1,2,3}, start with a(1) = 1; then a(n+1) is made by inserting a letter into a(n) at the rightmost possible position which makes a squarefree word (and the smallest letter if multiple letters are possible at that place).

The programs for A332603, there is no canonical definition to state claims against.
-/

/-! ## A332603.P6904423805903675087

`A129308(5^n+1)+10*a(n-1)` with `a(0)=1`
-/

namespace A332603.P6904423805903675087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A129308 (5 ^ n + 1) + 10 * a (n - 1)

end

end A332603.P6904423805903675087

/-! ## A332603.P11686187945293492758

`A000027(A007814(n+1)+10*a(n-1)+1)` with `a(0)=1`
-/

namespace A332603.P11686187945293492758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000027 (A007814 (n + 1) + (10 * a (n - 1) + 1)).toNat

end

end A332603.P11686187945293492758

/-!
# A332604: Limiting word over the alphabet {1,2,3} defined by the process in A332603, or, in case that process terminates, the final term in A332603.

The programs for A332604, there is no canonical definition to state claims against.
-/

/-! ## A332604.P18246428684581583526

`A127246(A191697(n+1))`
-/

namespace A332604.P18246428684581583526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127246 (A191697 (n + 1)).toNat

end

end A332604.P18246428684581583526

/-!
# A332606: Number of triangles in the graph formed by drawing the lines connecting any two of the 2*(n+2) perimeter points of a 3 X (n+1) rectangular grid of points (or equally, a 2 X n grid of squares).

The programs for A332606, there is no canonical definition to state claims against.
-/

/-! ## A332606.P16783612037370303051

`record[A335701(1+n)]`
-/

namespace A332606.P16783612037370303051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335701 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332606.P16783612037370303051

/-! ## A332606.P3260280617442719955

`A332610(∑[n]+2)`
-/

namespace A332606.P3260280617442719955
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332610 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A332606.P3260280617442719955

/-! ## A332606.P18397895270353374891

`record[A332610(n+2)/A212943(n+1)]`
-/

namespace A332606.P18397895270353374891
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332610 (n + 2) : ℚ) / (A212943 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332606.P18397895270353374891

/-! ## A332606.P1885372911058975028

`A324042(n+1)+record[Δ[A332610(n+1)]]`
-/

namespace A332606.P1885372911058975028
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332610 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324042 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332606.P1885372911058975028

/-! ## A332606.P16955717527050616353

`record[A332610(A024000(n)+A008805(n))]`
-/

namespace A332606.P16955717527050616353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332610 (A024000 n + A008805 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332606.P16955717527050616353

/-!
# A332607: Number of quadrilaterals in the graph formed by drawing the lines connecting any two of the 2*(n+2) perimeter points of a 3 X (n+1) rectangular grid of points (or equally, a 2 X n grid of squares).

The programs for A332607, there is no canonical definition to state claims against.
-/

/-! ## A332607.P6945680236964795251

`record[A335701(n+2)%(A335701(n+1)+2)]`
-/

namespace A332607.P6945680236964795251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A335701 (n + 2)) (A335701 (n + 1) + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332607.P6945680236964795251

/-! ## A332607.P3395852310195008542

`A332611(∑[n]+2)`
-/

namespace A332607.P3395852310195008542
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332611 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A332607.P3395852310195008542

/-! ## A332607.P13900136336876012601

`record[A010054(n)*A332611(n+2)]`
-/

namespace A332607.P13900136336876012601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A332611 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332607.P13900136336876012601

/-! ## A332607.P16651114738626174545

`record[A332611(n+2)/A013609(n)]`
-/

namespace A332607.P16651114738626174545
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332611 (n + 2) : ℚ) / (A013609 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332607.P16651114738626174545

/-! ## A332607.P8516961878673652585

`record[A332611(n+2)/A080852(n)]`
-/

namespace A332607.P8516961878673652585
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332611 (n + 2) : ℚ) / (A080852 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332607.P8516961878673652585

/-!
# A332608: Number of pentagons in the graph formed by drawing the lines connecting any two of the 2*(n+2) perimeter points of a 3 X (n+1) rectangular grid of points (or equally, a 2 X n grid of squares).

The programs for A332608, there is no canonical definition to state claims against.
-/

/-! ## A332608.P8432540670771488413

`∑[A211008(∑[A140690(n+1)])]`
-/

namespace A332608.P8432540670771488413
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140690 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211008 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332608.P8432540670771488413

/-!
# A332610: Triangle read by rows: T(m,n) = number of triangular regions in a "frame" of size m X n with m >= n >= 1 (see Comments in A331457 for definition of frame).

The programs for A332610, there is no canonical definition to state claims against.
-/

/-! ## A332610.P4297172688409568054

`A130575(A269505(2*(n+2)))+A003072(n+1)`
-/

namespace A332610.P4297172688409568054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130575 (A269505 (2 * (n + 2))).toNat + A003072 (n + 1)

end

end A332610.P4297172688409568054

/-!
# A332612: a(n) = Sum_{ i=2..n-1, j=1..i-1, gcd(i,j)=1 } (n-i)*(n-j).

The programs for A332612, there is no canonical definition to state claims against.
-/

/-! ## A332612.P5894270492516524228

`A344993(n)/4-∑[n]`
-/

namespace A332612.P5894270492516524228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344993 n : ℚ) / 4 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ)

end

end A332612.P5894270492516524228

/-! ## A332612.P12907427661730063606

`A290131(n+1)/2-n²`
-/

namespace A332612.P12907427661730063606
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A290131 (n + 1) : ℚ) / 2 - (n ^ 2 : ℚ)

end

end A332612.P12907427661730063606

/-! ## A332612.P2897069236677693885

`(A344993(n)-A046092(n))/4`
-/

namespace A332612.P2897069236677693885
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344993 n - A046092 n : ℚ) / 4

end

end A332612.P2897069236677693885

/-! ## A332612.P2295319704891511846

`A306302(n)/2-(n²+n)`
-/

namespace A332612.P2295319704891511846
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A306302 n : ℚ) / 2 - (n ^ 2 + n : ℚ)

end

end A332612.P2295319704891511846

/-! ## A332612.P10892974979122680501

`(A115005(n+1)-n)/2-n²`
-/

namespace A332612.P10892974979122680501
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115005 (n + 1) - (n : ℤ) : ℚ) / 2 - (n ^ 2 : ℚ)

end

end A332612.P10892974979122680501

/-! ## A332612.P1718349712418758988

`A001489(n)-(n²-A306302(n)/2)`
-/

namespace A332612.P1718349712418758988
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001489 n : ℚ) - ((n ^ 2 : ℚ) - (A306302 n : ℚ) / 2)

end

end A332612.P1718349712418758988

/-! ## A332612.P7575924677711674228

`A331754(n+1)-n²`
-/

namespace A332612.P7575924677711674228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331754 (n + 1) - (n ^ 2 : ℤ)

end

end A332612.P7575924677711674228

/-! ## A332612.P15034252100683084647

`A331756(n)-(n²+n)`
-/

namespace A332612.P15034252100683084647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331756 n - (n ^ 2 + n : ℤ)

end

end A332612.P15034252100683084647

/-! ## A332612.P12420843944280794989

`A355902(n)-A005563(n)`
-/

namespace A332612.P12420843944280794989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355902 n - A005563 n

end

end A332612.P12420843944280794989

/-! ## A332612.P1015839399671498869

`A306302(n)-(A355902(n)+n²)`
-/

namespace A332612.P1015839399671498869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306302 n - (A355902 n + (n ^ 2 : ℤ))

end

end A332612.P1015839399671498869

/-!
# A332616: a(n) = value of the cubic form A^3 + B^3 + C^3 - 3ABC evaluated at row n of the table in A331195.

The programs for A332616, the canonical program `A332616.P3784539761157873667` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332616 has offset 0).

The definition of A332616 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A056556, A056557, A056558, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A332616.P3784539761157873667

`A056556(n)^3+A056557(n)^3+A056558(n)^3-3*A056556(n)*A056557(n)*A056558(n)`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A332616

/-- `A056556(n)^3+A056557(n)^3+A056558(n)^3-3*A056556(n)*A056557(n)*A056558(n)` -/
def P3784539761157873667.Spec : Prop :=
  ∀ n, P3784539761157873667.a n = A332616 n

theorem P3784539761157873667.correct : P3784539761157873667.Spec := by
  intro n
  simp only [A332616]

end A332616

/-!
# A332617: a(n) = Sum_{k=1..n} J_n(k), where J is the Jordan function, J_n(k) = k^n * Product_{p|k, p prime} (1 - 1/p^n).

The programs for A332617, there is no canonical definition to state claims against.
-/

/-! ## A332617.P15811243105453440973

`A004526(A298347(∑[n+1]))`
-/

namespace A332617.P15811243105453440973
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A298347 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A332617.P15811243105453440973

/-!
# A332618: a(n) = Sum_{d|n} lcm(d, n/d) / gcd(d, n/d).

The programs for A332618, the canonical program `A332618.P6641430668381378913` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332618 has offset 1).

The definition of A332618 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A332618.anchor (n : ℕ) : (A332618 (n + 1) : ℚ) = ∑ d ∈ Nat.divisors (n + 1 : ℕ), (Int.lcm (d : ℤ) (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))) : ℚ) / (Int.gcd (d : ℤ) (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))) : ℚ)` in `Proof.A332.A332618`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A332618.P17478461919662236400

`(n+1)*∑{d}[n+1, 1/gcd(#, (n+1)/#)²]`
-/

namespace A332618.P17478461919662236400
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * (∑ d ∈ Nat.divisors (f1 n), 1 / (Int.gcd (d : ℤ) (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))) ^ 2 : ℚ))

end

end A332618.P17478461919662236400

namespace A332618

/-- `(n+1)*∑{d}[n+1, 1/gcd(#, (n+1)/#)²]` -/
def P17478461919662236400.Spec : Prop :=
  ∀ n, P17478461919662236400.a n = (A332618 (n + 1) : ℚ)

end A332618

/-! ## A332618.P6641430668381378913

`∑{d}[n+1, lcm(#, (n+1)/#)/gcd(#, (n+1)/#)]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332618

/-- `∑{d}[n+1, lcm(#, (n+1)/#)/gcd(#, (n+1)/#)]` -/
def P6641430668381378913.Spec : Prop :=
  ∀ n, P6641430668381378913.a n = (A332618 (n + 1) : ℚ)

end A332618

/-! ## A332618.P6378507186616629856

`∑{d}[n+1, (n+1)/gcd(#, (n+1)/#)²]`
-/

namespace A332618.P6378507186616629856
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (n + 1 : ℚ) / (Int.gcd (d : ℤ) (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))) ^ 2 : ℚ)

end

end A332618.P6378507186616629856

namespace A332618

/-- `∑{d}[n+1, (n+1)/gcd(#, (n+1)/#)²]` -/
def P6378507186616629856.Spec : Prop :=
  ∀ n, P6378507186616629856.a n = (A332618 (n + 1) : ℚ)

end A332618

/-! ## A332618.P5692756275660546440

`∑{d}[n+1, (n+1)/A008833(#)]`
-/

namespace A332618.P5692756275660546440
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (n + 1 : ℚ) / (A008833 d : ℚ)

end

end A332618.P5692756275660546440

namespace A332618

/-- `∑{d}[n+1, (n+1)/A008833(#)]` -/
def P5692756275660546440.Spec : Prop :=
  ∀ n, P5692756275660546440.a n = (A332618 (n + 1) : ℚ)

end A332618

/-! ## A332618.P9127030210996977257

`∑{d}[n+1, (n+1)/A000188(#)²]`
-/

namespace A332618.P9127030210996977257
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (n + 1 : ℚ) / (A000188 d ^ 2 : ℚ)

end

end A332618.P9127030210996977257

namespace A332618

/-- `∑{d}[n+1, (n+1)/A000188(#)²]` -/
def P9127030210996977257.Spec : Prop :=
  ∀ n, P9127030210996977257.a n = (A332618 (n + 1) : ℚ)

end A332618

/-! ## A332618.P889850453131664193

`∑{d}[n+1, #*A007913((n+1)/#)]`
-/

namespace A332618.P889850453131664193
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A007913 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332618.P889850453131664193

namespace A332618

/-- `∑{d}[n+1, #*A007913((n+1)/#)]` -/
def P889850453131664193.Spec : Prop :=
  ∀ n, P889850453131664193.a n = A332618 (n + 1)

end A332618

/-! ## A332618.P5905024029798791488

`∑{d}[n+1, A000010(#)*A069088((n+1)/#)]`
-/

namespace A332618.P5905024029798791488
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A069088 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332618.P5905024029798791488

namespace A332618

/-- `∑{d}[n+1, A000010(#)*A069088((n+1)/#)]` -/
def P5905024029798791488.Spec : Prop :=
  ∀ n, P5905024029798791488.a n = A332618 (n + 1)

end A332618

/-! ## A332618.P10138926312832321866

`∑{d}[n+1, A046951(#)*A078439((n+1)/#)]`
-/

namespace A332618.P10138926312832321866
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A046951 d * A078439 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332618.P10138926312832321866

namespace A332618

/-- `∑{d}[n+1, A046951(#)*A078439((n+1)/#)]` -/
def P10138926312832321866.Spec : Prop :=
  ∀ n, P10138926312832321866.a n = A332618 (n + 1)

end A332618

/-! ## A332618.P1436896410974946715

`∑{d}[n+1, A048250(#)*A206369((n+1)/#)]`
-/

namespace A332618.P1436896410974946715
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A048250 d * A206369 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332618.P1436896410974946715

namespace A332618

/-- `∑{d}[n+1, A048250(#)*A206369((n+1)/#)]` -/
def P1436896410974946715.Spec : Prop :=
  ∀ n, P1436896410974946715.a n = A332618 (n + 1)

end A332618

/-! ## A332618.P6872697959173493259

`∑{d}[n+1, A008836(#)*A357938((n+1)/#)]`
-/

namespace A332618.P6872697959173493259
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008836 d * A357938 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332618.P6872697959173493259

namespace A332618

/-- `∑{d}[n+1, A008836(#)*A357938((n+1)/#)]` -/
def P6872697959173493259.Spec : Prop :=
  ∀ n, P6872697959173493259.a n = A332618 (n + 1)

end A332618

/-! ## A332618.P14747651614141430313

`∑{d}[n+1, A064950(#)*A323363((n+1)/#)]`
-/

namespace A332618.P14747651614141430313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A064950 d * A323363 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332618.P14747651614141430313

namespace A332618

/-- `∑{d}[n+1, A064950(#)*A323363((n+1)/#)]` -/
def P14747651614141430313.Spec : Prop :=
  ∀ n, P14747651614141430313.a n = A332618 (n + 1)

end A332618

/-! ## A332618.P2630875781781402245

`∑{d}[n+1, A074722(#)*A319132((n+1)/#)]`
-/

namespace A332618.P2630875781781402245
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A074722 d * A319132 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332618.P2630875781781402245

namespace A332618

/-- `∑{d}[n+1, A074722(#)*A319132((n+1)/#)]` -/
def P2630875781781402245.Spec : Prop :=
  ∀ n, P2630875781781402245.a n = A332618 (n + 1)

end A332618

/-! ## A332618.P7093838771070918204

`∑{d}[n+1, A072861(#)*A328639((n+1)/#)]`
-/

namespace A332618.P7093838771070918204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A072861 d * A328639 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332618.P7093838771070918204

namespace A332618

/-- `∑{d}[n+1, A072861(#)*A328639((n+1)/#)]` -/
def P7093838771070918204.Spec : Prop :=
  ∀ n, P7093838771070918204.a n = A332618 (n + 1)

end A332618

/-! ## A332618.P4438251425663809919

`∑{d}[n+1, A332619(#)*A346612((n+1)/#)]`
-/

namespace A332618.P4438251425663809919
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A332619 d * A346612 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332618.P4438251425663809919

namespace A332618

/-- `∑{d}[n+1, A332619(#)*A346612((n+1)/#)]` -/
def P4438251425663809919.Spec : Prop :=
  ∀ n, P4438251425663809919.a n = A332618 (n + 1)

end A332618

/-! ## A332618.P9975251505539573821

`∑{d}[n+1, A349374(#)*A349432((n+1)/#)]`
-/

namespace A332618.P9975251505539573821
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A349374 d * A349432 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332618.P9975251505539573821

namespace A332618

/-- `∑{d}[n+1, A349374(#)*A349432((n+1)/#)]` -/
def P9975251505539573821.Spec : Prop :=
  ∀ n, P9975251505539573821.a n = A332618 (n + 1)

end A332618

/-!
# A332619: a(n) = Sum_{d|n} lcm(d, n/d) / d.

The programs for A332619, the canonical program `A332619.P6246933012095852910` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332619 has offset 1).

The definition of A332619 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332619.P6246933012095852910

`∑{d}[n+1, #/gcd(#, (n+1)/#)]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332619

/-- `∑{d}[n+1, #/gcd(#, (n+1)/#)]` -/
def P6246933012095852910.Spec : Prop :=
  ∀ n, P6246933012095852910.a n = (A332619 (n + 1) : ℚ)

end A332619

/-! ## A332619.P15851761746771494633

`∑{d}[n+1, lcm(#, (n+1)/#)/#]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A332619.P15851761746771494633
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (Int.lcm (d : ℤ) (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))) : ℚ) / (d : ℚ)

end

end A332619.P15851761746771494633

namespace A332619

/-- `∑{d}[n+1, lcm(#, (n+1)/#)/#]` -/
def P15851761746771494633.Spec : Prop :=
  ∀ n, P15851761746771494633.a n = (A332619 (n + 1) : ℚ)

end A332619

/-! ## A332619.P17857113375375343318

`∑{d}[n+1, A010052(#)*A034448((n+1)/#)]`
-/

namespace A332619.P17857113375375343318
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A010052 d * A034448 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332619.P17857113375375343318

namespace A332619

/-- `∑{d}[n+1, A010052(#)*A034448((n+1)/#)]` -/
def P17857113375375343318.Spec : Prop :=
  ∀ n, P17857113375375343318.a n = A332619 (n + 1)

end A332619

/-! ## A332619.P15008649607578495319

`∑{d}[n+1, A007913(#)*A055210((n+1)/#)]`
-/

namespace A332619.P15008649607578495319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007913 d * A055210 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332619.P15008649607578495319

namespace A332619

/-- `∑{d}[n+1, A007913(#)*A055210((n+1)/#)]` -/
def P15008649607578495319.Spec : Prop :=
  ∀ n, P15008649607578495319.a n = A332619 (n + 1)

end A332619

/-! ## A332619.P17347440914514970781

`∑{d}[n+1, A046951(#)*A254503((n+1)/#)]`
-/

namespace A332619.P17347440914514970781
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A046951 d * A254503 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332619.P17347440914514970781

namespace A332619

/-- `∑{d}[n+1, A046951(#)*A254503((n+1)/#)]` -/
def P17347440914514970781.Spec : Prop :=
  ∀ n, P17347440914514970781.a n = A332619 (n + 1)

end A332619

/-! ## A332619.P545687887714146976

`∑{d}[n+1, A008836(#)*A328485((n+1)/#)]`
-/

namespace A332619.P545687887714146976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008836 d * A328485 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332619.P545687887714146976

namespace A332619

/-- `∑{d}[n+1, A008836(#)*A328485((n+1)/#)]` -/
def P545687887714146976.Spec : Prop :=
  ∀ n, P545687887714146976.a n = A332619 (n + 1)

end A332619

/-! ## A332619.P7643074808968399702

`∑{d}[n+1, A064840(#)*A323363((n+1)/#)]`
-/

namespace A332619.P7643074808968399702
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A064840 d * A323363 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332619.P7643074808968399702

namespace A332619

/-- `∑{d}[n+1, A064840(#)*A323363((n+1)/#)]` -/
def P7643074808968399702.Spec : Prop :=
  ∀ n, P7643074808968399702.a n = A332619 (n + 1)

end A332619

/-! ## A332619.P1097188764430396742

`∑{d}[n+1, A206369(#)*A344326((n+1)/#)]`
-/

namespace A332619.P1097188764430396742
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A206369 d * A344326 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332619.P1097188764430396742

namespace A332619

/-- `∑{d}[n+1, A206369(#)*A344326((n+1)/#)]` -/
def P1097188764430396742.Spec : Prop :=
  ∀ n, P1097188764430396742.a n = A332619 (n + 1)

end A332619

/-! ## A332619.P1996849339012987299

`∑{d}[n+1, A107749(#)*A258998((n+1)/#)]`
-/

namespace A332619.P1996849339012987299
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A107749 d * A258998 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332619.P1996849339012987299

namespace A332619

/-- `∑{d}[n+1, A107749(#)*A258998((n+1)/#)]` -/
def P1996849339012987299.Spec : Prop :=
  ∀ n, P1996849339012987299.a n = A332619 (n + 1)

end A332619

/-!
# A332620: a(n) = Sum_{k=1..n} n^(n/gcd(n, k)).

The programs for A332620, the canonical program `A332620.P9818349894681788199` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332620 has offset 1).

The definition of A332620 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332620.P14016621695760856578

`∑{#}[n, (n+1)^((n+1)/gcd(n+1, #))]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A332620.P14016621695760856578
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (n + 1 : ℝ) ^ ((n + 1 : ℚ) / (Nat.gcd (n + 1) k : ℚ) : ℝ)

end

end A332620.P14016621695760856578

namespace A332620

/-- `∑{#}[n, (n+1)^((n+1)/gcd(n+1, #))]` -/
def P14016621695760856578.Spec : Prop :=
  ∀ n, P14016621695760856578.a n = (A332620 (n + 1) : ℝ)

end A332620

/-! ## A332620.P2719784559537414124

`∑{#}[n, (n+1)^((n+1)/gcd(n+1, #+1))]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A332620.P2719784559537414124
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (n + 1 : ℝ) ^ ((n + 1 : ℚ) / (Nat.gcd (n + 1) (k + 1) : ℚ) : ℝ)

end

end A332620.P2719784559537414124

namespace A332620

/-- `∑{#}[n, (n+1)^((n+1)/gcd(n+1, #+1))]` -/
def P2719784559537414124.Spec : Prop :=
  ∀ n, P2719784559537414124.a n = (A332620 (n + 1) : ℝ)

end A332620

/-! ## A332620.P17975101176435284537

`∑{#}[n, (n+1)^(lcm(n+1, #+1)/(#+1))]`
-/

namespace A332620.P17975101176435284537
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (n + 1 : ℝ) ^ ((Nat.lcm (n + 1) (k + 1) : ℚ) / (k + 1 : ℚ) : ℝ)

end

end A332620.P17975101176435284537

namespace A332620

/-- `∑{#}[n, (n+1)^(lcm(n+1, #+1)/(#+1))]` -/
def P17975101176435284537.Spec : Prop :=
  ∀ n, P17975101176435284537.a n = (A332620 (n + 1) : ℝ)

end A332620

/-! ## A332620.P9421151351947772314

`(n+1)*A332621(n+1)`
-/

namespace A332620.P9421151351947772314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A332621 (n + 1)

end

end A332620.P9421151351947772314

namespace A332620

/-- `(n+1)*A332621(n+1)` -/
def P9421151351947772314.Spec : Prop :=
  ∀ n, P9421151351947772314.a n = A332620 (n + 1)

end A332620

/-! ## A332620.P9818349894681788199

`∑{d}[n+1, A000010(#)*(n+1)^#]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A332620

/-- `∑{d}[n+1, A000010(#)*(n+1)^#]` -/
def P9818349894681788199.Spec : Prop :=
  ∀ n, P9818349894681788199.a n = A332620 (n + 1)

theorem P9818349894681788199.correct : P9818349894681788199.Spec := by
  intro n
  simp only [A332620, Nat.add_sub_cancel]

end A332620

/-! ## A332620.P11313001225469903398

`lcm(n+1, A332621(n-log2(1/2)))`
-/

namespace A332620.P11313001225469903398
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 1 : ℤ) (A332621 (SequenceMachineLib.roundAway ((n : ℝ) - Real.logb 2 ((1 : ℚ) / 2 : ℝ))).toNat)

end

end A332620.P11313001225469903398

namespace A332620

/-- `lcm(n+1, A332621(n-log2(1/2)))` -/
def P11313001225469903398.Spec : Prop :=
  ∀ n, (P11313001225469903398.a n : ℤ) = A332620 (n + 1)

end A332620

/-!
# A332621: a(n) = (1/n) * Sum_{k=1..n} n^(n/gcd(n, k)).

The programs for A332621, the canonical program `A332621.P3005205726190185130` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332621 has offset 1).

The definition of A332621 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332621.P3005205726190185130

`1/(n+1)*∑{#}[n, (n+1)^((n+1)/gcd(n+1, #))]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332621

/-- `1/(n+1)*∑{#}[n, (n+1)^((n+1)/gcd(n+1, #))]` -/
def P3005205726190185130.Spec : Prop :=
  ∀ n, P3005205726190185130.a n = (A332621 (n + 1) : ℝ)

end A332621

/-! ## A332621.P16430008168596655921

`1/(n+1)*∑{#}[n, (n+1)^((n+1)/gcd(n+1, #+1))]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A332621.P16430008168596655921
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (1 / (n + 1 : ℚ) : ℝ) * (∑ k ∈ Finset.range (f1 n + 1), (n + 1 : ℝ) ^ ((n + 1 : ℚ) / (Nat.gcd (n + 1) (k + 1) : ℚ) : ℝ))

end

end A332621.P16430008168596655921

namespace A332621

/-- `1/(n+1)*∑{#}[n, (n+1)^((n+1)/gcd(n+1, #+1))]` -/
def P16430008168596655921.Spec : Prop :=
  ∀ n, P16430008168596655921.a n = (A332621 (n + 1) : ℝ)

end A332621

/-! ## A332621.P1255652719265078990

`1/(n+1)*∑{#}[n, (n+1)^(lcm(n+1, #+1)/(#+1))]`
-/

namespace A332621.P1255652719265078990
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (1 / (n + 1 : ℚ) : ℝ) * (∑ k ∈ Finset.range (f1 n + 1), (n + 1 : ℝ) ^ ((Nat.lcm (n + 1) (k + 1) : ℚ) / (k + 1 : ℚ) : ℝ))

end

end A332621.P1255652719265078990

namespace A332621

/-- `1/(n+1)*∑{#}[n, (n+1)^(lcm(n+1, #+1)/(#+1))]` -/
def P1255652719265078990.Spec : Prop :=
  ∀ n, P1255652719265078990.a n = (A332621 (n + 1) : ℝ)

end A332621

/-! ## A332621.P4626182078239262608

`A332620(n+1)/(n+1)`
-/

namespace A332621.P4626182078239262608
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332620 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A332621.P4626182078239262608

namespace A332621

/-- `A332620(n+1)/(n+1)` -/
def P4626182078239262608.Spec : Prop :=
  ∀ n, P4626182078239262608.a n = (A332621 (n + 1) : ℚ)

end A332621

/-! ## A332621.P10203435986295208525

`1/(n+1)*∑{d}[n+1, A000010(#)*(n+1)^#]`
-/

namespace A332621.P10203435986295208525
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 1 : ℚ) * ((∑ d ∈ Nat.divisors (f1 n), A000010 d * ((n + 1) ^ d : ℤ) : ℤ) : ℚ)

end

end A332621.P10203435986295208525

namespace A332621

/-- `1/(n+1)*∑{d}[n+1, A000010(#)*(n+1)^#]` -/
def P10203435986295208525.Spec : Prop :=
  ∀ n, P10203435986295208525.a n = (A332621 (n + 1) : ℚ)

end A332621

/-! ## A332621.P5029147065536902079

`∑{d}[n+1, (n+1)^#*A000010(#)]/(n+1)`
-/

namespace A332621.P5029147065536902079
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), ((n + 1) ^ d : ℤ) * A000010 d : ℤ) : ℚ) / (n + 1 : ℚ)

end

end A332621.P5029147065536902079

namespace A332621

/-- `∑{d}[n+1, (n+1)^#*A000010(#)]/(n+1)` -/
def P5029147065536902079.Spec : Prop :=
  ∀ n, P5029147065536902079.a n = (A332621 (n + 1) : ℚ)

end A332621

/-!
# A332622: Numbers where records occur for the product of exponential divisors function (A157488).

The programs for A332622, there is no canonical definition to state claims against.
-/

/-! ## A332622.P2080701120419000939

`record[A345199(∑[A046816(n)²])]`
-/

namespace A332622.P2080701120419000939
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046816 n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345199 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332622.P2080701120419000939

/-! ## A332622.P5836179439590144747

`record[A000005(∑[A292086(2*n+3)])]`
-/

namespace A332622.P5836179439590144747
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292086 (2 * n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332622.P5836179439590144747

/-! ## A332622.P8943384549052148335

`eq[gcd(n, A039163(n+1)), A110655(n)]`
-/

namespace A332622.P8943384549052148335
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A039163 (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110655 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A332622.P8943384549052148335

/-!
# A332623: a(n) = Sum_{k=1..n} ceiling(n/k)^2.

The programs for A332623, the canonical program `A332623.P1035682136629917064` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332623 has offset 1).

The definition of A332623 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, ceil((n+1)/(#+1))²]` (program `A332623.P1035682136629917064`, by `A332623.P1035682136629917064.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A332623.P1035682136629917064

`∑{#}[n, ceil((n+1)/(#+1))²]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332623

/-- `∑{#}[n, ceil((n+1)/(#+1))²]` -/
def P1035682136629917064.Spec : Prop :=
  ∀ n, P1035682136629917064.a n = A332623 (n + 1)

theorem P1035682136629917064.correct : P1035682136629917064.Spec := by
  intro n
  simp only [A332623, Nat.add_sub_cancel]

end A332623

/-! ## A332623.P15828207625324670651

`∑[∑{d}[n, 2*#+1]+1]`
-/

namespace A332623.P15828207625324670651
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), (2 * d + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332623.P15828207625324670651

namespace A332623

/-- `∑[∑{d}[n, 2*#+1]+1]` -/
def P15828207625324670651.Spec : Prop :=
  ∀ n, (P15828207625324670651.a n : ℤ) = A332623 (n + 1)

end A332623

/-! ## A332623.P2195628942469728307

`∑[∑{d}[n, #+1+#]]+n+1`
-/

namespace A332623.P2195628942469728307
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), (d + 1 + d)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1)

end

end A332623.P2195628942469728307

namespace A332623

/-- `∑[∑{d}[n, #+1+#]]+n+1` -/
def P2195628942469728307.Spec : Prop :=
  ∀ n, (P2195628942469728307.a n : ℤ) = A332623 (n + 1)

end A332623

/-! ## A332623.P6720440094212816320

`a(n-1)+∑{d}[n, #+1+#]+1` with `a(0)=1`
-/

namespace A332623.P6720440094212816320
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (∑ d ∈ Nat.divisors (f1 n), (d + 1 + d) + 1)

end

end A332623.P6720440094212816320

namespace A332623

/-- `a(n-1)+∑{d}[n, #+1+#]+1` -/
def P6720440094212816320.Spec : Prop :=
  ∀ n, (P6720440094212816320.a n : ℤ) = A332623 (n + 1)

end A332623

/-! ## A332623.P795303474317803476

`n-1+A257644(n)+A160664(n)`
-/

namespace A332623.P795303474317803476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1 + (A257644 n + A160664 n)

end

end A332623.P795303474317803476

namespace A332623

/-- `n-1+A257644(n)+A160664(n)` -/
def P795303474317803476.Spec : Prop :=
  ∀ n, P795303474317803476.a n = A332623 (n + 1)

end A332623

/-! ## A332623.P5517591991011648736

`∑[A008619(∑{d}[n, A016825(#)])]`
-/

namespace A332623.P5517591991011648736
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (∑ d ∈ Nat.divisors (f2 n), A016825 d).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332623.P5517591991011648736

namespace A332623

/-- `∑[A008619(∑{d}[n, A016825(#)])]` -/
def P5517591991011648736.Spec : Prop :=
  ∀ n, P5517591991011648736.a n = A332623 (n + 1)

end A332623

/-! ## A332623.P6789698387229858916

`2*A257644(n)-A320226(n)`
-/

namespace A332623.P6789698387229858916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A257644 n - A320226 n

end

end A332623.P6789698387229858916

namespace A332623

/-- `2*A257644(n)-A320226(n)` -/
def P6789698387229858916.Spec : Prop :=
  ∀ n, P6789698387229858916.a n = A332623 (n + 1)

end A332623

/-! ## A332623.P5448858619297582566

`A005843(A257644(n))-A320226(n)`
-/

namespace A332623.P5448858619297582566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A257644 n).toNat - A320226 n

end

end A332623.P5448858619297582566

namespace A332623

/-- `A005843(A257644(n))-A320226(n)` -/
def P5448858619297582566.Spec : Prop :=
  ∀ n, P5448858619297582566.a n = A332623 (n + 1)

end A332623

/-!
# A332624: a(n) = Sum_{k=1..n} ceiling(n/k)^n.

The programs for A332624, the canonical program `A332624.P11594546772381366609` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332624 has offset 1).

The definition of A332624 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, ceil((n+1)/(#+1))^(n+1)]` (program `A332624.P11594546772381366609`, by `A332624.P11594546772381366609.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A332624.P11594546772381366609

`∑{#}[n, ceil((n+1)/(#+1))^(n+1)]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332624

/-- `∑{#}[n, ceil((n+1)/(#+1))^(n+1)]` -/
def P11594546772381366609.Spec : Prop :=
  ∀ n, P11594546772381366609.a n = A332624 (n + 1)

theorem P11594546772381366609.correct : P11594546772381366609.Spec := by
  intro n
  simp only [A332624, Nat.add_sub_cancel]

end A332624

/-!
# A332625: Number of simple graphs on n unlabeled nodes with domination number 2.

The programs for A332625, there is no canonical definition to state claims against.
-/

/-! ## A332625.P17448268244176562823

`A263284(∑[char[1]+n]+1)%A000666(n)`
-/

namespace A332625.P17448268244176562823
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A263284 (∑ j ∈ Finset.range (n + 1), f1 j + 1)) (A000666 n)

end

end A332625.P17448268244176562823

/-! ## A332625.P6077745433889081417

`A263284(A133263(n))-A000007(n)`
-/

namespace A332625.P6077745433889081417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263284 (A133263 n).toNat - A000007 n

end

end A332625.P6077745433889081417

/-! ## A332625.P16546668274730783854

`A263284(A133263(n))-A010894(n)`
-/

namespace A332625.P16546668274730783854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263284 (A133263 n).toNat - A010894 (n + 21)

end

end A332625.P16546668274730783854

/-! ## A332625.P3692613757749960340

`A263284(A133263(n))-A014382(n)`
-/

namespace A332625.P3692613757749960340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263284 (A133263 n).toNat - A014382 n

end

end A332625.P3692613757749960340

/-! ## A332625.P16727055359953300807

`A263284(A133263(n))%A046662(n)`
-/

namespace A332625.P16727055359953300807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A263284 (A133263 n).toNat) (A046662 n)

end

end A332625.P16727055359953300807

/-!
# A332626: Sum of least integers of prime signatures over all partitions of n into distinct parts.

The programs for A332626, there is no canonical definition to state claims against.
-/

/-! ## A332626.P6572573842316470849

`record[gcd(2*n, A121725(n))]`
-/

namespace A332626.P6572573842316470849
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * n : ℤ) (A121725 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332626.P6572573842316470849

/-! ## A332626.P10958567339488267913

`∏{e}[∏[or(1, 2^n)], A132736(#)]`
-/

namespace A332626.P10958567339488267913
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 ^ n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A132736 (Nat.factorization (f1 n) p)

end

end A332626.P10958567339488267913

/-!
# A332627: a(n) = Sum_{k=0..n} (-1)^(n-k) * binomial(n,k) * k! * k^n.

The programs for A332627, the canonical program `A332627.P12197602707987224149` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332627 has offset 0).

The definition of A332627 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A332627.anchor (n : ℕ) : (A332627 n : ℚ) = ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (Nat.factorial k : ℚ) * (k ^ n : ℚ)` in `Proof.A332.A332627`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A332627.P12197602707987224149

`∑{#}[n, (-1)^(n-#)*C(n, #)*#!*#^n]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332627

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*#!*#^n]` -/
def P12197602707987224149.Spec : Prop :=
  ∀ n, P12197602707987224149.a n = (A332627 n : ℚ)

end A332627

/-! ## A332627.P9491656075602680637

`n!*∑{#}[n, (-1)^(n-#)*#^n/(n-#)!]`
-/

namespace A332627.P9491656075602680637
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) * (∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (k ^ n : ℚ) / (Nat.factorial ((n : ℤ) - (k : ℤ)).toNat : ℚ))

end

end A332627.P9491656075602680637

namespace A332627

/-- `n!*∑{#}[n, (-1)^(n-#)*#^n/(n-#)!]` -/
def P9491656075602680637.Spec : Prop :=
  ∀ n, P9491656075602680637.a n = (A332627 n : ℚ)

end A332627

/-! ## A332627.P8055643395769749072

`∑{#}[n, (-1)^#*n!*(n-#)^n/#!]`
-/

namespace A332627.P8055643395769749072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((-1) ^ k * (Nat.factorial n : ℤ) * ((n : ℤ) - (k : ℤ)) ^ n : ℚ) / (Nat.factorial k : ℚ)

end

end A332627.P8055643395769749072

namespace A332627

/-- `∑{#}[n, (-1)^#*n!*(n-#)^n/#!]` -/
def P8055643395769749072.Spec : Prop :=
  ∀ n, P8055643395769749072.a n = (A332627 n : ℚ)

end A332627

/-!
# A332635: a(n) = n!! mod prime(n).

The programs for A332635, the canonical program `A332635.P10474287959970127323` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332635 has offset 1).

The definition of A332635 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A332635.P16460297863284029917

`A006882(n+1)%p?[A007989(n)]`
-/

namespace A332635.P16460297863284029917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007989 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006882 (n + 1)) (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A332635.P16460297863284029917

namespace A332635

/-- `A006882(n+1)%p?[A007989(n)]` -/
def P16460297863284029917.Spec : Prop :=
  ∀ n, P16460297863284029917.a n = A332635 (n + 1)

end A332635

/-! ## A332635.P10474287959970127323

`and(abs(1-n)-n, A006882(n+1))%A000040(n+1)`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A332635

/-- `and(abs(1-n)-n, A006882(n+1))%A000040(n+1)` -/
def P10474287959970127323.Spec : Prop :=
  ∀ n, P10474287959970127323.a n = A332635 (n + 1)

theorem P10474287959970127323.correct : P10474287959970127323.Spec := by
  intro n
  simp only [A332635, Nat.add_sub_cancel]

end A332635

/-! ## A332635.P3512702659632058801

`(A008578(n+2)+A006882(n+1))%A008578(n+2)`
-/

namespace A332635.P3512702659632058801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008578 (n + 2) + A006882 (n + 1)) (A008578 (n + 2))

end

end A332635.P3512702659632058801

namespace A332635

/-- `(A008578(n+2)+A006882(n+1))%A008578(n+2)` -/
def P3512702659632058801.Spec : Prop :=
  ∀ n, P3512702659632058801.a n = A332635 (n + 1)

end A332635

/-! ## A332635.P9419350336342891188

`A248809(∑[n])%A000040(n+1)`
-/

namespace A332635.P9419350336342891188
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A248809 (∑ j ∈ Finset.range (n + 1), f1 j)) (A000040 (n + 1))

end

end A332635.P9419350336342891188

namespace A332635

/-- `A248809(∑[n])%A000040(n+1)` -/
def P9419350336342891188.Spec : Prop :=
  ∀ n, P9419350336342891188.a n = A332635 (n + 1)

end A332635

/-! ## A332635.P10909091870396702941

`A230698(∑[n+1])%A000040(n+1)`
-/

namespace A332635.P10909091870396702941
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A230698 (∑ j ∈ Finset.range (n + 1), f1 j)) (A000040 (n + 1))

end

end A332635.P10909091870396702941

namespace A332635

/-- `A230698(∑[n+1])%A000040(n+1)` -/
def P10909091870396702941.Spec : Prop :=
  ∀ n, P10909091870396702941.a n = A332635 (n + 1)

end A332635

/-!
# A332636: Two-parameter family of recursively defined triangles, T(m,t), whose rows right-padded with zeros appear in the limiting sequence of families of certain linear recursive sequences. The data presents the sequence of triangles T(2,t) by ascending antidiagonals.

The programs for A332636, there is no canonical definition to state claims against.
-/

/-! ## A332636.P8511828479583258093

`A131851(A029099(A257257(n+1))²)`
-/

namespace A332636.P8511828479583258093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131851 (A029099 (A257257 (n + 1)).toNat ^ 2).toNat

end

end A332636.P8511828479583258093

/-! ## A332636.P16017303007751893004

`A281727(A271075(n+1))`
-/

namespace A332636.P16017303007751893004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281727 (A271075 (n + 1)).toNat

end

end A332636.P16017303007751893004

/-! ## A332636.P862666440637254750

`A087204(A346793(n+1))`
-/

namespace A332636.P862666440637254750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087204 (A346793 (n + 1)).toNat

end

end A332636.P862666440637254750

/-! ## A332636.P6240194753257033539

`A135392(A157727(A000045(A115346(n))))`
-/

namespace A332636.P6240194753257033539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135392 (A157727 (A000045 (A115346 n).toNat).toNat).toNat

end

end A332636.P6240194753257033539

/-! ## A332636.P9813818125144764730

`A099837(A000045(A000045(A004695(A104765(n+1)))))`
-/

namespace A332636.P9813818125144764730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099837 (A000045 (A000045 (A004695 (A104765 (n + 1)).toNat).toNat).toNat).toNat

end

end A332636.P9813818125144764730

/-!
# A332637: The number of n X n replace matrices: binary matrices A where the i-th row contains exactly i zeros and A[i,j] >= A[j,i] for all i < j.

The programs for A332637, there is no canonical definition to state claims against.
-/

/-! ## A332637.P3474170242509718385

`A098235(A222523(n)+1)`
-/

namespace A332637.P3474170242509718385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098235 (A222523 n + 1).toNat

end

end A332637.P3474170242509718385

/-!
# A332638: Number of integer partitions of n whose negated run-lengths are unimodal.

The programs for A332638, there is no canonical definition to state claims against.
-/

/-! ## A332638.P17568287639775599096

`A000041(n)-A332639(n)`
-/

namespace A332638.P17568287639775599096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A332639 n

end

end A332638.P17568287639775599096

/-! ## A332638.P5669917317411949798

`sqrt(A001255(n))-A332639(n)`
-/

namespace A332638.P5669917317411949798
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001255 n : ℝ) - (A332639 n : ℝ)

end

end A332638.P5669917317411949798

/-! ## A332638.P3409591993656116231

`∑[A002865(n)]-A332639(n)`
-/

namespace A332638.P3409591993656116231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A332639 n

end

end A332638.P3409591993656116231

/-! ## A332638.P14076497935902281448

`A000065(n)+1-A332639(n)`
-/

namespace A332638.P14076497935902281448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000065 n + (1 - A332639 n)

end

end A332638.P14076497935902281448

/-! ## A332638.P5792239163792976517

`A389680(A008630(n))`
-/

namespace A332638.P5792239163792976517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389680 (A008630 n).toNat

end

end A332638.P5792239163792976517

/-!
# A332639: Number of integer partitions of n whose negated run-lengths are not unimodal.

The programs for A332639, there is no canonical definition to state claims against.
-/

/-! ## A332639.P6239404402993336501

`A000041(n)-A332638(n)`
-/

namespace A332639.P6239404402993336501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A332638 n

end

end A332639.P6239404402993336501

/-! ## A332639.P18436550535441351972

`sqrt(A001255(n))-A332638(n)`
-/

namespace A332639.P18436550535441351972
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001255 n : ℝ) - (A332638 n : ℝ)

end

end A332639.P18436550535441351972

/-! ## A332639.P9017268721697981902

`∑[A002865(n)]-A332638(n)`
-/

namespace A332639.P9017268721697981902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A332638 n

end

end A332639.P9017268721697981902

/-! ## A332639.P8606156284128443962

`A332640(n)+A332641(n)-A332281(n)`
-/

namespace A332639.P8606156284128443962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332640 n + (A332641 n - A332281 n)

end

end A332639.P8606156284128443962

/-!
# A332640: Number of integer partitions of n such that neither the run-lengths nor the negated run-lengths are unimodal.

The programs for A332640, there is no canonical definition to state claims against.
-/

/-! ## A332640.P1923776499421168503

`A000041(n)-A332746(n)`
-/

namespace A332640.P1923776499421168503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A332746 n

end

end A332640.P1923776499421168503

/-! ## A332640.P18439447036522801914

`A332281(n)+A332639(n)-A332641(n)`
-/

namespace A332640.P18439447036522801914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332281 n + (A332639 n - A332641 n)

end

end A332640.P18439447036522801914

/-! ## A332640.P13357886989663689456

`A332281(n)+A332745(n)-A332638(n)`
-/

namespace A332640.P13357886989663689456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332281 n + (A332745 n - A332638 n)

end

end A332640.P13357886989663689456

/-! ## A332640.P6589341689578679087

`A332639(n)+A332745(n)-A332280(n)`
-/

namespace A332640.P6589341689578679087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332639 n + (A332745 n - A332280 n)

end

end A332640.P6589341689578679087

/-!
# A332641: Number of integer partitions of n whose run-lengths are neither weakly increasing nor weakly decreasing.

The programs for A332641, there is no canonical definition to state claims against.
-/

/-! ## A332641.P16272373864299520132

`A000041(n)-A332745(n)`
-/

namespace A332641.P16272373864299520132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A332745 n

end

end A332641.P16272373864299520132

/-! ## A332641.P4983036734991887847

`sqrt(A001255(n))-A332745(n)`
-/

namespace A332641.P4983036734991887847
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001255 n : ℝ) - (A332745 n : ℝ)

end

end A332641.P4983036734991887847

/-! ## A332641.P12231904016039090263

`∑[A002865(n)]-A332745(n)`
-/

namespace A332641.P12231904016039090263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A332745 n

end

end A332641.P12231904016039090263

/-! ## A332641.P6158579227758958471

`A332281(n)+A332639(n)-A332640(n)`
-/

namespace A332641.P6158579227758958471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332281 n + (A332639 n - A332640 n)

end

end A332641.P6158579227758958471

/-!
# A332642: Numbers whose negated unsorted prime signature is not unimodal.

The programs for A332642, there is no canonical definition to state claims against.
-/

/-! ## A332642.P18131179037848115100

`record[A243074(A332831(n+1))]`
-/

namespace A332642.P18131179037848115100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243074 (A332831 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332642.P18131179037848115100

/-! ## A332642.P11312947088912714614

`∩[A332725(n+1), A332831(n+1)]`
-/

namespace A332642.P11312947088912714614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332725 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332831 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332642.P11312947088912714614

/-! ## A332642.P18111876811810489935

`A332831(record[A334725(n+1)/A363332(n+1)])`
-/

namespace A332642.P18111876811810489935
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A334725 (n + 1) : ℚ) / (A363332 (n + 1) : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332831 (SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))).toNat

end

end A332642.P18111876811810489935

/-! ## A332642.P2931359242066959362

`A332831(∑[runs[A122539(n)]])`
-/

namespace A332642.P2931359242066959362
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122539 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332831 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A332642.P2931359242066959362

/-! ## A332642.P3300087515257161162

`filter[A340512(2*n+1), A065202(#)]`
-/

namespace A332642.P3300087515257161162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340512 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A065202 (f1 j).toNat = 1) n)

end

end A332642.P3300087515257161162

/-!
# A332644: Largest of the least integers of prime signatures over all partitions of n into distinct parts.

The programs for A332644, the canonical program `A332644.P7124613951883106852` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332644 has offset 0).

The definition of A332644 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 109 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A332644.P7124613951883106852

`a(n-1)*A037126(n)` with `a(0)=1`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A332644

/-- `a(n-1)*A037126(n)` -/
def P7124613951883106852.Spec : Prop :=
  ∀ n, P7124613951883106852.a n = A332644 n

theorem P7124613951883106852.correct : P7124613951883106852.Spec := by
  intro n
  simp only [A332644]

end A332644

/-! ## A332644.P12311412914117006730

`A002110(row(n))*a(n-row(n))` with `a(0)=1`
-/

namespace A332644.P12311412914117006730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002110 (SequenceMachineLib.triRow n) * a (n - SequenceMachineLib.triRow n)

end

end A332644.P12311412914117006730

namespace A332644

/-- `A002110(row(n))*a(n-row(n))` -/
def P12311412914117006730.Spec : Prop :=
  ∀ n, P12311412914117006730.a n = A332644 n

end A332644

/-! ## A332644.P18238376531886755008

`A000040(col(n-1)+1)*a(n-1)` with `a(0)=1`
-/

namespace A332644.P18238376531886755008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000040 (SequenceMachineLib.triCol ((n : ℤ) - 1).toNat + 1) * a (n - 1)

end

end A332644.P18238376531886755008

namespace A332644

/-- `A000040(col(n-1)+1)*a(n-1)` -/
def P18238376531886755008.Spec : Prop :=
  ∀ n, P18238376531886755008.a n = A332644 n

end A332644

/-! ## A332644.P6799765667023717917

`∏[A008578(A131818(n+1))]`
-/

namespace A332644.P6799765667023717917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A131818 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A332644.P6799765667023717917

namespace A332644

/-- `∏[A008578(A131818(n+1))]` -/
def P6799765667023717917.Spec : Prop :=
  ∀ n, P6799765667023717917.a n = A332644 n

end A332644

/-! ## A332644.P13203577916288757504

`a(n-1)*A000040(A002260(n))` with `a(0)=1`
-/

namespace A332644.P13203577916288757504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A000040 (A002260 n).toNat

end

end A332644.P13203577916288757504

namespace A332644

/-- `a(n-1)*A000040(A002260(n))` -/
def P13203577916288757504.Spec : Prop :=
  ∀ n, P13203577916288757504.a n = A332644 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13203577916288757504.correct : P13203577916288757504.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A332644] [A332644.P13203577916288757504.a, A332644.P7124613951883106852.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A002260, A002260.P9170571874073898642.a, A037126, A037126.P12409953000028740775.a]

end A332644

/-! ## A332644.P750495577454833311

`a(n-1)*A000040(A004736(A056943(n)+1))` with `a(0)=1`
-/

namespace A332644.P750495577454833311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A000040 (A004736 (A056943 n + 1).toNat).toNat

end

end A332644.P750495577454833311

namespace A332644

/-- `a(n-1)*A000040(A004736(A056943(n)+1))` -/
def P750495577454833311.Spec : Prop :=
  ∀ n, P750495577454833311.a n = A332644 n

end A332644

/-! ## A332644.P16375324966700243262

`∏[A037126(n+1)]/A037126(n+1)`
-/

namespace A332644.P16375324966700243262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037126 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A037126 (n + 1) : ℚ)

end

end A332644.P16375324966700243262

namespace A332644

/-- `∏[A037126(n+1)]/A037126(n+1)` -/
def P16375324966700243262.Spec : Prop :=
  ∀ n, P16375324966700243262.a n = (A332644 n : ℚ)

end A332644

/-! ## A332644.P8360190330187262447

`record[A362227(n)]`
-/

namespace A332644.P8360190330187262447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362227 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332644.P8360190330187262447

namespace A332644

/-- `record[A362227(n)]` -/
def P8360190330187262447.Spec : Prop :=
  ∀ n, P8360190330187262447.a n = A332644 n

end A332644

/-! ## A332644.P7840763842081434478

`A362227(A089633(n))`
-/

namespace A332644.P7840763842081434478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362227 (A089633 n).toNat

end

end A332644.P7840763842081434478

namespace A332644

/-- `A362227(A089633(n))` -/
def P7840763842081434478.Spec : Prop :=
  ∀ n, P7840763842081434478.a n = A332644 n

end A332644

/-! ## A332644.P14304711475742861527

`∏[A015919(A000120(A209492(n)))]`
-/

namespace A332644.P14304711475742861527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015919 (A000120 (A209492 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A332644.P14304711475742861527

namespace A332644

/-- `∏[A015919(A000120(A209492(n)))]` -/
def P14304711475742861527.Spec : Prop :=
  ∀ n, P14304711475742861527.a n = A332644 n

end A332644

/-!
# A332646: Numbers m with a divisor d such that d^tau(d) = m.

The programs for A332646, there is no canonical definition to state claims against.
-/

/-! ## A332646.P16559135335976462834

`eq[1, char[∏{d}[n, #]]]²`
-/

namespace A332646.P16559135335976462834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f4 n), d

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n ^ 2

end

end A332646.P16559135335976462834

/-! ## A332646.P17455326683060224653

`A174895(n+1)²`
-/

namespace A332646.P17455326683060224653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174895 (n + 1) ^ 2

end

end A332646.P17455326683060224653

/-! ## A332646.P16739690626276171071

`A174895(Δ[n²]-n)^2`
-/

namespace A332646.P16739690626276171071
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174895 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat ^ 2

end

end A332646.P16739690626276171071

/-! ## A332646.P13172648256416303753

`(eq[0, A174898(n+1)]+1)²`
-/

namespace A332646.P13172648256416303753
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174898 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) ^ 2

end

end A332646.P13172648256416303753

/-! ## A332646.P17078976922783425840

`(lt[0, A174897(n+1)]+1)²`
-/

namespace A332646.P17078976922783425840
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174897 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1) ^ 2

end

end A332646.P17078976922783425840

/-!
# A332647: a(n) = 2*a(n-1) + a(n-3) with a(0) = 3, a(1) = 2, a(2) = 4.

The programs for A332647, the canonical program `A332647.P17706881803089414025` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332647 has offset 0).

The definition of A332647 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+a(n-3)` (program `A332647.P17706881803089414025`, by `A332647.P17706881803089414025.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A332647.P13062559578211985819

`ogf((3-4x)/(1-2x-x^3))`
-/

namespace A332647.P13062559578211985819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -4] [1, -2, 0, -1] n

end

end A332647.P13062559578211985819

namespace A332647

/-- `ogf((3-4x)/(1-2x-x^3))` -/
def P13062559578211985819.Spec : Prop :=
  ∀ n, P13062559578211985819.a n = A332647 n

/-- Found by the tactic `generating_function`. -/
theorem P13062559578211985819.correct : P13062559578211985819.Spec := by
  sequence_tactic Tactics.generating_function [A332647] [A332647.P13062559578211985819.a, A332647.P17706881803089414025.a] [] {numerator := [3, -4], denominator := [1, -2, 0, -1], expansion := "program", seeds := 3, shifts := [1, 3], features := []}

end A332647

/-! ## A332647.P17706881803089414025

`2*a(n-1)+a(n-3)` with `a(0)=3, a(1)=2, a(2)=4`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332647

/-- `2*a(n-1)+a(n-3)` -/
def P17706881803089414025.Spec : Prop :=
  ∀ n, (P17706881803089414025.a n : ℤ) = A332647 n

theorem P17706881803089414025.correct : P17706881803089414025.Spec := by
  intro n
  simp only [A332647]

end A332647

/-! ## A332647.P15877648551988011319

`a(n-1)+a(n-1)+a(n-3)` with `a(0)=3, a(1)=2, a(2)=4`
-/

namespace A332647.P15877648551988011319
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 2, 4] fun n a =>
  a (n - 1) + (a (n - 1) + a (n - 3))

end

end A332647.P15877648551988011319

namespace A332647

/-- `a(n-1)+a(n-1)+a(n-3)` -/
def P15877648551988011319.Spec : Prop :=
  ∀ n, (P15877648551988011319.a n : ℤ) = A332647 n

/-- Found by the tactic `unfold_ring`. -/
theorem P15877648551988011319.correct : P15877648551988011319.Spec := by
  sequence_tactic Tactics.unfold_ring [A332647] [A332647.P15877648551988011319.a, A332647.P17706881803089414025.a] []

end A332647

/-! ## A332647.P15940990553892713791

`A008998(n)+A332491(n)-A052980(n)`
-/

namespace A332647.P15940990553892713791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008998 n + (A332491 n - A052980 n)

end

end A332647.P15940990553892713791

namespace A332647

/-- `A008998(n)+A332491(n)-A052980(n)` -/
def P15940990553892713791.Spec : Prop :=
  ∀ n, P15940990553892713791.a n = A332647 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15940990553892713791.correct : P15940990553892713791.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A332647] [A332647.P15940990553892713791.a, A332647.P17706881803089414025.a] [A008998, A008998.P11318023901438216252.a, A052980, A052980.P17488372593154462851.a, A332491, A332491.P14381136416238455480.a]

end A332647

/-! ## A332647.P4806165057693204677

`3*a(n-1)-(a(n-1)-a(n-3))` with `a(0)=3, a(1)=2, a(2)=4`
-/

namespace A332647.P4806165057693204677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 2, 4] fun n a =>
  3 * a (n - 1) - (a (n - 1) - a (n - 3))

end

end A332647.P4806165057693204677

namespace A332647

/-- `3*a(n-1)-(a(n-1)-a(n-3))` -/
def P4806165057693204677.Spec : Prop :=
  ∀ n, P4806165057693204677.a n = A332647 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4806165057693204677.correct : P4806165057693204677.Spec := by
  sequence_tactic Tactics.keepers_merged [A332647] [A332647.P4806165057693204677.a, A332647.P17706881803089414025.a] []

end A332647

/-! ## A332647.P8693376726001828492

`A193641(n+1)+A332491(n)-A052980(n+1)`
-/

namespace A332647.P8693376726001828492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193641 (n + 1) + (A332491 n - A052980 (n + 1))

end

end A332647.P8693376726001828492

namespace A332647

/-- `A193641(n+1)+A332491(n)-A052980(n+1)` -/
def P8693376726001828492.Spec : Prop :=
  ∀ n, P8693376726001828492.a n = A332647 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8693376726001828492.correct : P8693376726001828492.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A332647] [A332647.P8693376726001828492.a, A332647.P17706881803089414025.a] [A052980, A052980.P17488372593154462851.a, A193641, A193641.P7593706893453398985.a, A332491, A332491.P14381136416238455480.a]

end A332647

/-! ## A332647.P10934544189734499647

`Δ[A080204(n+2)]-1-A080204(n+2)`
-/

namespace A332647.P10934544189734499647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080204 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1 - A080204 (n + 2)

end

end A332647.P10934544189734499647

namespace A332647

/-- `Δ[A080204(n+2)]-1-A080204(n+2)` -/
def P10934544189734499647.Spec : Prop :=
  ∀ n, P10934544189734499647.a n = A332647 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10934544189734499647.correct : P10934544189734499647.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A332647] [A332647.P10934544189734499647.f1, A332647.P10934544189734499647.a, A332647.P17706881803089414025.a] [A080204, A080204.P9660020606088513651.a]

end A332647

/-!
# A332648: Array read by antidiagonals: T(n,k) is the number of rooted unlabeled k-gonal cacti having n polygons.

The programs for A332648, there is no canonical definition to state claims against.
-/

/-! ## A332648.P8844453200193440666

`A002223(n+1)%A206916(A257493(n))`
-/

namespace A332648.P8844453200193440666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002223 (n + 1)) (A206916 (A257493 n).toNat)

end

end A332648.P8844453200193440666

/-! ## A332648.P13609276424641896767

`A070939(C(A257493(n), A006928(n+1)))`
-/

namespace A332648.P13609276424641896767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (Nat.choose (A257493 n).toNat (A006928 (n + 1)).toNat)

end

end A332648.P13609276424641896767

/-! ## A332648.P2053006855280033432

`or(A225099(A189435(n+1)), A295679(n))`
-/

namespace A332648.P2053006855280033432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A225099 (A189435 (n + 1)).toNat) (A295679 n)

end

end A332648.P2053006855280033432

/-! ## A332648.P8471521067265933575

`or(A059841(A171275(2*(n+2))), A287216(n))`
-/

namespace A332648.P8471521067265933575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A059841 (A171275 (2 * (n + 2))).toNat) (A287216 n)

end

end A332648.P8471521067265933575

/-! ## A332648.P14914321381880329183

`or(A188014(∏{d}[n+1, #]/(n+1)), A295679(n))`
-/

namespace A332648.P14914321381880329183
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A188014 (SequenceMachineLib.roundAway (((∏ d ∈ Nat.divisors (f1 n), d : ℕ) : ℚ) / (n + 1 : ℚ))).toNat) (A295679 n)

end

end A332648.P14914321381880329183

/-!
# A332649: Array read by antidiagonals: T(n,k) is the number of unlabeled k-gonal cacti having n polygons.

The programs for A332649, there is no canonical definition to state claims against.
-/

/-! ## A332649.P10112159085270212273

`A303694(n)-A038146(A303694(n))`
-/

namespace A332649.P10112159085270212273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303694 n - A038146 (A303694 n).toNat

end

end A332649.P10112159085270212273

/-! ## A332649.P12208046447431189143

`A369929(n)+A051731(A060948(n+1))`
-/

namespace A332649.P12208046447431189143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369929 n + A051731 (A060948 (n + 1)).toNat

end

end A332649.P12208046447431189143

/-! ## A332649.P3910927963939551378

`A285481(A341033(n))-char[A096819(n+1)²]`
-/

namespace A332649.P3910927963939551378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096819 (n + 1) ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285481 (A341033 n).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A332649.P3910927963939551378

/-! ## A332649.P7881066496737680090

`A010888(A303694(n)^A335162(n))`
-/

namespace A332649.P7881066496737680090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010888 (SequenceMachineLib.roundAway ((A303694 n : ℚ) ^ (A335162 n : ℤ))).toNat

end

end A332649.P7881066496737680090

/-!
# A332650: Number of polygonal cacti on 2n-1 unlabeled nodes with every polygon having an odd prime number of edges.

The programs for A332650, there is no canonical definition to state claims against.
-/

/-! ## A332650.P4631186332311225377

`A226190(A245311(n))+A004526(n)`
-/

namespace A332650.P4631186332311225377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226190 (A245311 n).toNat + A004526 n

end

end A332650.P4631186332311225377

/-! ## A332650.P14665371431541808867

`A194640(A240611(n))+A046079(n+1)`
-/

namespace A332650.P14665371431541808867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194640 (A240611 n).toNat + A046079 (n + 1)

end

end A332650.P14665371431541808867

/-! ## A332650.P2950623087250136834

`A184402(a(n-1))` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A332650.P2950623087250136834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  A184402 (a (n - 1)).toNat

end

end A332650.P2950623087250136834

/-!
# A332652: a(n) = Sum_{k=1..n} n^(k/gcd(n, k)).

The programs for A332652, the canonical program `A332652.P17598970292343374324` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332652 has offset 1).

The definition of A332652 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332652.P17598970292343374324

`∑{#}[n, (n+1)^(lcm(n+1, #+1)/(n+1))]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332652

/-- `∑{#}[n, (n+1)^(lcm(n+1, #+1)/(n+1))]` -/
def P17598970292343374324.Spec : Prop :=
  ∀ n, P17598970292343374324.a n = (A332652 (n + 1) : ℝ)

end A332652

/-! ## A332652.P10538546131484980465

`∑{#}[n, (n+1)^((#+1)/gcd(n+1, #+1))]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A332652.P10538546131484980465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (n + 1 : ℝ) ^ ((k + 1 : ℚ) / (Nat.gcd (n + 1) (k + 1) : ℚ) : ℝ)

end

end A332652.P10538546131484980465

namespace A332652

/-- `∑{#}[n, (n+1)^((#+1)/gcd(n+1, #+1))]` -/
def P10538546131484980465.Spec : Prop :=
  ∀ n, P10538546131484980465.a n = (A332652 (n + 1) : ℝ)

end A332652

/-! ## A332652.P12989270912057378414

`(n+1)*A332653(n+1)`
-/

namespace A332652.P12989270912057378414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A332653 (n + 1)

end

end A332652.P12989270912057378414

namespace A332652

/-- `(n+1)*A332653(n+1)` -/
def P12989270912057378414.Spec : Prop :=
  ∀ n, P12989270912057378414.a n = A332652 (n + 1)

end A332652

/-!
# A332653: a(n) = (1/n) * Sum_{k=1..n} n^(k/gcd(n, k)).

The programs for A332653, the canonical program `A332653.P13431930946481438392` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332653 has offset 1).

The definition of A332653 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332653.P13431930946481438392

`1/(n+1)*∑{#}[n, (n+1)^(lcm(n+1, #+1)/(n+1))]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332653

/-- `1/(n+1)*∑{#}[n, (n+1)^(lcm(n+1, #+1)/(n+1))]` -/
def P13431930946481438392.Spec : Prop :=
  ∀ n, P13431930946481438392.a n = (A332653 (n + 1) : ℝ)

end A332653

/-! ## A332653.P3890977887978969728

`1/(n+1)*∑{#}[n, (n+1)^((#+1)/gcd(n+1, #+1))]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A332653.P3890977887978969728
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (1 / (n + 1 : ℚ) : ℝ) * (∑ k ∈ Finset.range (f1 n + 1), (n + 1 : ℝ) ^ ((k + 1 : ℚ) / (Nat.gcd (n + 1) (k + 1) : ℚ) : ℝ))

end

end A332653.P3890977887978969728

namespace A332653

/-- `1/(n+1)*∑{#}[n, (n+1)^((#+1)/gcd(n+1, #+1))]` -/
def P3890977887978969728.Spec : Prop :=
  ∀ n, P3890977887978969728.a n = (A332653 (n + 1) : ℝ)

end A332653

/-! ## A332653.P5500905380079176354

`A332652(n+1)/(n+1)`
-/

namespace A332653.P5500905380079176354
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332652 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A332653.P5500905380079176354

namespace A332653

/-- `A332652(n+1)/(n+1)` -/
def P5500905380079176354.Spec : Prop :=
  ∀ n, P5500905380079176354.a n = (A332653 (n + 1) : ℚ)

end A332653

/-!
# A332654: a(n) = Sum_{k=1..n} (k/gcd(n, k))^2.

The programs for A332654, the canonical program `A332654.P6413281417416953509` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332654 has offset 1).

The definition of A332654 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332654.P6413281417416953509

`∑{#}[n, (lcm(n+1, #+1)/(n+1))²]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332654

/-- `∑{#}[n, (lcm(n+1, #+1)/(n+1))²]` -/
def P6413281417416953509.Spec : Prop :=
  ∀ n, P6413281417416953509.a n = (A332654 (n + 1) : ℚ)

end A332654

/-! ## A332654.P15543415013121518741

`∑{#}[n, ((#+1)/gcd(n+1, #+1))²]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A332654.P15543415013121518741
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((k + 1 : ℚ) / (Nat.gcd (n + 1) (k + 1) : ℚ)) ^ 2

end

end A332654.P15543415013121518741

namespace A332654

/-- `∑{#}[n, ((#+1)/gcd(n+1, #+1))²]` -/
def P15543415013121518741.Spec : Prop :=
  ∀ n, P15543415013121518741.a n = (A332654 (n + 1) : ℚ)

end A332654

/-! ## A332654.P16211876401857691026

`∑{d}[1+n, A053818(#)]`
-/

namespace A332654.P16211876401857691026
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A053818 d

end

end A332654.P16211876401857691026

namespace A332654

/-- `∑{d}[1+n, A053818(#)]` -/
def P16211876401857691026.Spec : Prop :=
  ∀ n, P16211876401857691026.a n = A332654 (n + 1)

end A332654

/-! ## A332654.P9652828595213197568

`∑{d}[n+1, A000330(#)*A046970((n+1)/#)]`
-/

namespace A332654.P9652828595213197568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000330 d * A046970 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332654.P9652828595213197568

namespace A332654

/-- `∑{d}[n+1, A000330(#)*A046970((n+1)/#)]` -/
def P9652828595213197568.Spec : Prop :=
  ∀ n, P9652828595213197568.a n = A332654 (n + 1)

end A332654

/-! ## A332654.P18151089603679131220

`∑{d}[n+1, A023900(#)*A344509((n+1)/#)]`
-/

namespace A332654.P18151089603679131220
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A023900 d * A344509 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332654.P18151089603679131220

namespace A332654

/-- `∑{d}[n+1, A023900(#)*A344509((n+1)/#)]` -/
def P18151089603679131220.Spec : Prop :=
  ∀ n, P18151089603679131220.a n = A332654 (n + 1)

end A332654

/-! ## A332654.P1625636676650944575

`∑{d}[n+1, A320941(#)*A334657((n+1)/#)]`
-/

namespace A332654.P1625636676650944575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A320941 d * A334657 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332654.P1625636676650944575

namespace A332654

/-- `∑{d}[n+1, A320941(#)*A334657((n+1)/#)]` -/
def P1625636676650944575.Spec : Prop :=
  ∀ n, P1625636676650944575.a n = A332654 (n + 1)

end A332654

/-!
# A332655: a(n) = Sum_{k=1..n} (k/gcd(n, k))^n.

The programs for A332655, the canonical program `A332655.P15772485708115434884` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332655 has offset 1).

The definition of A332655 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332655.P15772485708115434884

`∑{#}[n, (lcm(n+1, #+1)/(n+1))^(n+1)]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332655

/-- `∑{#}[n, (lcm(n+1, #+1)/(n+1))^(n+1)]` -/
def P15772485708115434884.Spec : Prop :=
  ∀ n, P15772485708115434884.a n = (A332655 (n + 1) : ℚ)

end A332655

/-! ## A332655.P9869961697751004976

`∑{#}[n, ((#+1)/gcd(n+1, #+1))^(n+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A332655.P9869961697751004976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((k + 1 : ℚ) / (Nat.gcd (n + 1) (k + 1) : ℚ)) ^ (n + 1)

end

end A332655.P9869961697751004976

namespace A332655

/-- `∑{#}[n, ((#+1)/gcd(n+1, #+1))^(n+1)]` -/
def P9869961697751004976.Spec : Prop :=
  ∀ n, P9869961697751004976.a n = (A332655 (n + 1) : ℚ)

end A332655

/-!
# A332656: Number of decompositions of 2n into unordered sums of two odd primes, including at least one twin prime.

The programs for A332656, there is no canonical definition to state claims against.
-/

/-! ## A332656.P5412494813216674162

`A002375(n+1)+1-A304118(3*n+4)`
-/

namespace A332656.P5412494813216674162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002375 (n + 1) + 1 - A304118 (3 * n + 4)

end

end A332656.P5412494813216674162

/-! ## A332656.P13204688156668517214

`A002375(n+1)-A353474(A089047(n+5))`
-/

namespace A332656.P13204688156668517214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002375 (n + 1) - A353474 (A089047 (n + 5)).toNat

end

end A332656.P13204688156668517214

/-! ## A332656.P3532074048031844480

`A002375(n+1)-A010054(A183422(3*n+2))`
-/

namespace A332656.P3532074048031844480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002375 (n + 1) - A010054 (A183422 (3 * n + 2)).toNat

end

end A332656.P3532074048031844480

/-! ## A332656.P3946435944196397544

`A061358(2*(n+1))-A010815(A085800(n+5))`
-/

namespace A332656.P3946435944196397544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061358 (2 * (n + 1)) - A010815 (A085800 (n + 5)).toNat

end

end A332656.P3946435944196397544

/-!
# A332657: Alternate adding and multiplying prime numbers: a(2n) = a(2n-1) * prime(2n+1) and a(2n-1) = a(2n) + prime(2n-2) for n >= 1.

The programs for A332657, there is no canonical definition to state claims against.
-/

/-! ## A332657.P11245774336833551846

`A248633(A274062(n+1)-char[3])`
-/

namespace A332657.P11245774336833551846
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248633 (A274062 (n + 1) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)).toNat

end

end A332657.P11245774336833551846

/-!
# A332658: a(n) = Sum_{k=1..n} mu(gcd(n, k)) * lcm(n, k) / gcd(n, k).

The programs for A332658, the canonical program `A332658.P8845079109785442543` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332658 has offset 1).

The definition of A332658 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332658.P8845079109785442543

`∑{d}[n+1, A007427((n+1)/#)*A056789(#)]`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A332658

/-- `∑{d}[n+1, A007427((n+1)/#)*A056789(#)]` -/
def P8845079109785442543.Spec : Prop :=
  ∀ n, P8845079109785442543.a n = A332658 (n + 1)

theorem P8845079109785442543.correct : P8845079109785442543.Spec := by
  intro n
  simp only [A332658, Nat.add_sub_cancel]

end A332658

/-! ## A332658.P10351749122613559919

`∑{#}[n, A008683(gcd(n+1, #+1))*lcm(n+1, #+1)/gcd(n+1, #+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A332658.P10351749122613559919
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A008683 (Nat.gcd (n + 1) (k + 1)) * (Nat.lcm (n + 1) (k + 1) : ℤ) : ℚ) / (Nat.gcd (n + 1) (k + 1) : ℚ)

end

end A332658.P10351749122613559919

namespace A332658

/-- `∑{#}[n, A008683(gcd(n+1, #+1))*lcm(n+1, #+1)/gcd(n+1, #+1)]` -/
def P10351749122613559919.Spec : Prop :=
  ∀ n, P10351749122613559919.a n = (A332658 (n + 1) : ℚ)

end A332658

/-! ## A332658.P1013407679279759083

`∑{d}[n+1, A046692(#)*A051193((n+1)/#)]`
-/

namespace A332658.P1013407679279759083
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A046692 d * A051193 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332658.P1013407679279759083

namespace A332658

/-- `∑{d}[n+1, A046692(#)*A051193((n+1)/#)]` -/
def P1013407679279759083.Spec : Prop :=
  ∀ n, P1013407679279759083.a n = A332658 (n + 1)

end A332658

/-! ## A332658.P6073562699586745338

`∑{d}[n+1, A002411(#)*A053822((n+1)/#)]`
-/

namespace A332658.P6073562699586745338
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A002411 d * A053822 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332658.P6073562699586745338

namespace A332658

/-- `∑{d}[n+1, A002411(#)*A053822((n+1)/#)]` -/
def P6073562699586745338.Spec : Prop :=
  ∀ n, P6073562699586745338.a n = A332658 (n + 1)

end A332658

/-!
# A332660: Alternate adding and multiplying Fibonacci numbers: a(0) = F(0) + F(1), for n >= 0, a(2n+1) = a(2n) * F(2n+2), a(2n+2) = a(2n+1) + F(2n+3).

The programs for A332660, there is no canonical definition to state claims against.
-/

/-! ## A332660.P9307081260395893584

`A143587(a(n-1))` with `a(0)=1, a(1)=1, a(2)=3, a(3)=9`
-/

namespace A332660.P9307081260395893584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3, 9] fun n a =>
  A143587 (a (n - 1)).toNat

end

end A332660.P9307081260395893584

/-! ## A332660.P663228290278883130

`A274076(a(n-1))` with `a(0)=1, a(1)=1, a(2)=3, a(3)=9`
-/

namespace A332660.P663228290278883130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3, 9] fun n a =>
  A274076 (a (n - 1)).toNat

end

end A332660.P663228290278883130

/-!
# A332661: a(1)=1; a(n+1) is the smallest palindrome not already in the sequence such that the product of a(n+1) and a(n) is also a palindrome.

The programs for A332661, there is no canonical definition to state claims against.
-/

/-! ## A332661.P3137644923686622836

`A064216(n+1)+A002262(A203715(n+1))`
-/

namespace A332661.P3137644923686622836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064216 (n + 1) + A002262 (A203715 (n + 1)).toNat

end

end A332661.P3137644923686622836

/-! ## A332661.P11800327359108375005

`A233972(A256268(3*n+1))+A061196(n)`
-/

namespace A332661.P11800327359108375005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233972 (A256268 (3 * n + 1)).toNat + A061196 n

end

end A332661.P11800327359108375005

/-!
# A332662: Put-and-count: An enumeration of N X N where N = {0, 1, 2, ...}. The terms are interleaved x and y coordinates. Or: A row-wise storage scheme for sequences of regular triangles.

The programs for A332662, there is no canonical definition to state claims against.
-/

/-! ## A332662.P10690718092924681128

`A292638(A234286(n+1))%A000196(n+3)`
-/

namespace A332662.P10690718092924681128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A292638 (A234286 (n + 1)).toNat) (A000196 (n + 3))

end

end A332662.P10690718092924681128

/-! ## A332662.P12818161794749717574

`val(A319528(A261392(n+1)), 3)`
-/

namespace A332662.P12818161794749717574
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A319528 (A261392 (n + 1)).toNat).toNat 3

end

end A332662.P12818161794749717574

/-! ## A332662.P15435813731277709094

`A007949(∑{d}[A261392(n+1), #])`
-/

namespace A332662.P15435813731277709094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261392 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007949 (∑ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A332662.P15435813731277709094

/-! ## A332662.P7743846167557800664

`and(A133880(2*n), A293768(A152046(n)))`
-/

namespace A332662.P7743846167557800664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A133880 (2 * n)) (A293768 (A152046 n).toNat)

end

end A332662.P7743846167557800664

/-! ## A332662.P9159456172720020475

`A322975(A005420(n+2)-A000005(n+5))`
-/

namespace A332662.P9159456172720020475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322975 (A005420 (n + 2) - A000005 (n + 5)).toNat

end

end A332662.P9159456172720020475

/-!
# A332663: Even bisection of A332662: the x-coordinates of an enumeration of N X N.

The programs for A332663, the canonical program `A332663.P9658537387938696632` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332663 has offset 0).

The definition of A332663 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A124171, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A332663.P9658537387938696632

`A124171(n+1)-1`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A332663

/-- `A124171(n+1)-1` -/
def P9658537387938696632.Spec : Prop :=
  ∀ n, P9658537387938696632.a n = A332663 n

theorem P9658537387938696632.correct : P9658537387938696632.Spec := by
  intro n
  simp only [A332663]

end A332663

/-! ## A332663.P17925650004508764163

`n-C(fp[C(n+1, 3)], 3)`
-/

namespace A332663.P17925650004508764163
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.choose (SequenceMachineLib.nth (fun j => n < f1 j) 0) 3 : ℤ)

end

end A332663.P17925650004508764163

namespace A332663

/-- `n-C(fp[C(n+1, 3)], 3)` -/
def P17925650004508764163.Spec : Prop :=
  ∀ n, P17925650004508764163.a n = A332663 n

end A332663

/-! ## A332663.P3656421683786416318

`n-C(∑[char[C(n, 3)]]+1, 3)`
-/

namespace A332663.P3656421683786416318
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 3

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j + 1) 3 : ℤ)

end

end A332663.P3656421683786416318

namespace A332663

/-- `n-C(∑[char[C(n, 3)]]+1, 3)` -/
def P3656421683786416318.Spec : Prop :=
  ∀ n, P3656421683786416318.a n = A332663 n

end A332663

/-! ## A332663.P14609815352707895284

`(a(n-1)+1)*char[comp[C(n, 3)]]` with `a(0)=0`
-/

namespace A332663.P14609815352707895284
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 3

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (a (n - 1) + 1) * (if ∃ j, f1 j = n then 1 else 0)

end

end A332663.P14609815352707895284

namespace A332663

/-- `(a(n-1)+1)*char[comp[C(n, 3)]]` -/
def P14609815352707895284.Spec : Prop :=
  ∀ n, (P14609815352707895284.a n : ℤ) = A332663 n

end A332663

/-! ## A332663.P16549236721466897013

`n-C(A056556(n)+2, 3)`
-/

namespace A332663.P16549236721466897013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.choose (A056556 n + 2).toNat 3 : ℤ)

end

end A332663.P16549236721466897013

namespace A332663

/-- `n-C(A056556(n)+2, 3)` -/
def P16549236721466897013.Spec : Prop :=
  ∀ n, P16549236721466897013.a n = A332663 n

end A332663

/-! ## A332663.P15018657020544350225

`(a(n-1)+1)*A014306(n)` with `a(0)=0`
-/

namespace A332663.P15018657020544350225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (a (n - 1) + 1) * A014306 n

end

end A332663.P15018657020544350225

namespace A332663

/-- `(a(n-1)+1)*A014306(n)` -/
def P15018657020544350225.Spec : Prop :=
  ∀ n, P15018657020544350225.a n = A332663 n

end A332663

/-! ## A332663.P209831494037461862

`n-A000292(∑[char[C(n, 3)]]-1)`
-/

namespace A332663.P209831494037461862
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 3

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A000292 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A332663.P209831494037461862

namespace A332663

/-- `n-A000292(∑[char[C(n, 3)]]-1)` -/
def P209831494037461862.Spec : Prop :=
  ∀ n, P209831494037461862.a n = A332663 n

end A332663

/-! ## A332663.P13413774920534521478

`n-A000292(A056556(n))`
-/

namespace A332663.P13413774920534521478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A000292 (A056556 n).toNat

end

end A332663.P13413774920534521478

namespace A332663

/-- `n-A000292(A056556(n))` -/
def P13413774920534521478.Spec : Prop :=
  ∀ n, P13413774920534521478.a n = A332663 n

end A332663

/-! ## A332663.P7583555265712275107

`A332662(2*n)`
-/

namespace A332663.P7583555265712275107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332662 (2 * n)

end

end A332663.P7583555265712275107

namespace A332663

/-- `A332662(2*n)` -/
def P7583555265712275107.Spec : Prop :=
  ∀ n, P7583555265712275107.a n = A332663 n

end A332663

/-! ## A332663.P6609501237295092596

`A079071(A014311(n+1))`
-/

namespace A332663.P6609501237295092596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079071 (A014311 (n + 1)).toNat

end

end A332663.P6609501237295092596

namespace A332663

/-- `A079071(A014311(n+1))` -/
def P6609501237295092596.Spec : Prop :=
  ∀ n, P6609501237295092596.a n = A332663 n

end A332663

/-! ## A332663.P14726042320702759249

`A070198(n)%A124171(n+1)`
-/

namespace A332663.P14726042320702759249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070198 n) (A124171 (n + 1))

end

end A332663.P14726042320702759249

namespace A332663

/-- `A070198(n)%A124171(n+1)` -/
def P14726042320702759249.Spec : Prop :=
  ∀ n, P14726042320702759249.a n = A332663 n

end A332663

/-! ## A332663.P15103292463013417902

`A079782(n+1)%A124171(n+1)`
-/

namespace A332663.P15103292463013417902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079782 (n + 1)) (A124171 (n + 1))

end

end A332663.P15103292463013417902

namespace A332663

/-- `A079782(n+1)%A124171(n+1)` -/
def P15103292463013417902.Spec : Prop :=
  ∀ n, P15103292463013417902.a n = A332663 n

end A332663

/-! ## A332663.P2772771632128774960

`A083685(n+1)%A124171(n+1)`
-/

namespace A332663.P2772771632128774960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083685 (n + 1)) (A124171 (n + 1))

end

end A332663.P2772771632128774960

namespace A332663

/-- `A083685(n+1)%A124171(n+1)` -/
def P2772771632128774960.Spec : Prop :=
  ∀ n, P2772771632128774960.a n = A332663 n

end A332663

/-! ## A332663.P14370418340882368645

`A121934(n+1)%A124171(n+1)`
-/

namespace A332663.P14370418340882368645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A121934 (n + 1)) (A124171 (n + 1))

end

end A332663.P14370418340882368645

namespace A332663

/-- `A121934(n+1)%A124171(n+1)` -/
def P14370418340882368645.Spec : Prop :=
  ∀ n, P14370418340882368645.a n = A332663 n

end A332663

/-! ## A332663.P3063561289127590872

`A030494(n+1)%A124171(n+1)`
-/

namespace A332663.P3063561289127590872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030494 (n + 1)) (A124171 (n + 1))

end

end A332663.P3063561289127590872

namespace A332663

/-- `A030494(n+1)%A124171(n+1)` -/
def P3063561289127590872.Spec : Prop :=
  ∀ n, P3063561289127590872.a n = A332663 n

end A332663

/-! ## A332663.P8732140128442313754

`A072828(n+1)%A124171(n+1)`
-/

namespace A332663.P8732140128442313754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072828 (n + 1)) (A124171 (n + 1))

end

end A332663.P8732140128442313754

namespace A332663

/-- `A072828(n+1)%A124171(n+1)` -/
def P8732140128442313754.Spec : Prop :=
  ∀ n, P8732140128442313754.a n = A332663 n

end A332663

/-!
# A332666: Denominators of higher order Bernoulli numbers.

The programs for A332666, there is no canonical definition to state claims against.
-/

/-! ## A332666.P3237751908134446624

`A002790(Δ[n²])`
-/

namespace A332666.P3237751908134446624
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002790 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A332666.P3237751908134446624

/-! ## A332666.P7539612811461242272

`2*(n+1)*A165299(2*n+1)`
-/

namespace A332666.P7539612811461242272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) * A165299 (2 * n + 1)

end

end A332666.P7539612811461242272

/-!
# A332668: Number of strict integer partitions of n without three consecutive parts in arithmetic progression.

The programs for A332668, there is no canonical definition to state claims against.
-/

/-! ## A332668.P1144353139545390756

`A325852(n)+A235127(A002991(n))`
-/

namespace A332668.P1144353139545390756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325852 n + A235127 (A002991 n).toNat

end

end A332668.P1144353139545390756

/-! ## A332668.P5129894201518789993

`A341613(A000055(n))+A325852(n)`
-/

namespace A332668.P5129894201518789993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341613 (A000055 n).toNat + A325852 n

end

end A332668.P5129894201518789993

/-! ## A332668.P3767906512928807442

`A157242(n+1)+A325852(n)-A107279(A213003(n))`
-/

namespace A332668.P3767906512928807442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157242 (n + 1) + (A325852 n - A107279 (A213003 n).toNat)

end

end A332668.P3767906512928807442

/-! ## A332668.P12643055315862923048

`A157242(n+1)+A325852(n)-A326291(A016885(n))`
-/

namespace A332668.P12643055315862923048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157242 (n + 1) + (A325852 n - A326291 (A016885 n).toNat)

end

end A332668.P12643055315862923048

/-! ## A332668.P8205961323250822167

`A325852(n)+A056626(A001405(n))`
-/

namespace A332668.P8205961323250822167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325852 n + A056626 (A001405 n).toNat

end

end A332668.P8205961323250822167

/-!
# A332669: Number of compositions of n whose negation is not unimodal.

The programs for A332669, there is no canonical definition to state claims against.
-/

/-! ## A332669.P18134733053861740280

`A011782(n)-A332578(n)`
-/

namespace A332669.P18134733053861740280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n - A332578 n

end

end A332669.P18134733053861740280

/-! ## A332669.P2966862338133592838

`∑[A034008(n)]-A332578(n)`
-/

namespace A332669.P2966862338133592838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034008 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A332578 n

end

end A332669.P2966862338133592838

/-! ## A332669.P9662912559733971612

`A016116(A004273(n))-A332578(n)`
-/

namespace A332669.P9662912559733971612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (A004273 n).toNat - A332578 n

end

end A332669.P9662912559733971612

/-! ## A332669.P2693313854214793060

`A001523(n)+A115981(n)-A332578(n)`
-/

namespace A332669.P2693313854214793060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001523 n + (A115981 n - A332578 n)

end

end A332669.P2693313854214793060

/-! ## A332669.P12424078455932895300

`A332834(n)+A332870(n)-A115981(n)`
-/

namespace A332669.P12424078455932895300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332834 n + (A332870 n - A115981 n)

end

end A332669.P12424078455932895300

/-! ## A332669.P3526023120814010787

`A332726(n)+A332727(n)-A332578(n)`
-/

namespace A332669.P3526023120814010787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332726 n + (A332727 n - A332578 n)

end

end A332669.P3526023120814010787

/-! ## A332669.P12434390287463782069

`Δ[A056469(n)]-A332578(n)`
-/

namespace A332669.P12434390287463782069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056469 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A332578 n

end

end A332669.P12434390287463782069

/-! ## A332669.P8056498538358182001

`Δ[A094373(n)]-A332578(n)`
-/

namespace A332669.P8056498538358182001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094373 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A332578 n

end

end A332669.P8056498538358182001

/-! ## A332669.P11880218539437212367

`Δ[A131577(n)]-A332578(n)`
-/

namespace A332669.P11880218539437212367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A332578 n

end

end A332669.P11880218539437212367

/-!
# A332670: Triangle read by rows where T(n,k) is the number of length-k compositions of n whose negation is unimodal.

The programs for A332670, there is no canonical definition to state claims against.
-/

/-! ## A332670.P14412043688158732890

`A374995(A321615(n))`
-/

namespace A332670.P14412043688158732890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374995 (A321615 n).toNat

end

end A332670.P14412043688158732890

/-! ## A332670.P12904435085518147259

`A368857(A269948(n))`
-/

namespace A332670.P12904435085518147259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368857 (A269948 n).toNat

end

end A332670.P12904435085518147259

/-! ## A332670.P1414128283692463918

`A001222(A253563(A269945(n)))`
-/

namespace A332670.P1414128283692463918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A253563 (A269945 n).toNat).toNat

end

end A332670.P1414128283692463918

/-! ## A332670.P13388909584224402093

`A000120(A048993(n)^A137420(n))`
-/

namespace A332670.P13388909584224402093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (SequenceMachineLib.roundAway ((A048993 n : ℚ) ^ (A137420 n : ℤ))).toNat

end

end A332670.P13388909584224402093

/-! ## A332670.P10205029756792988613

`A000120(A048993(n)^A052307(n))`
-/

namespace A332670.P10205029756792988613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (SequenceMachineLib.roundAway ((A048993 n : ℚ) ^ (A052307 n : ℤ))).toNat

end

end A332670.P10205029756792988613

/-!
# A332671: Number of non-unimodal permutations of the multiset of prime indices of n.

The programs for A332671, the canonical program `A332671.P5386226631447218376` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332671 has offset 1).

The definition of A332671 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A332671.P14978594305377066192

`∑{e}[n+1, #]!/∏{e}[n+1, #!]-A332288(n+1)`
-/

namespace A332671.P14978594305377066192
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), Nat.factorial (Nat.factorization (f2 n) p) : ℕ) : ℚ) - (A332288 (n + 1) : ℚ)

end

end A332671.P14978594305377066192

namespace A332671

/-- `∑{e}[n+1, #]!/∏{e}[n+1, #!]-A332288(n+1)` -/
def P14978594305377066192.Spec : Prop :=
  ∀ n, P14978594305377066192.a n = (A332671 (n + 1) : ℚ)

end A332671

/-! ## A332671.P5386226631447218376

`A008480(n+1)-A332288(n+1)`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A332671

/-- `A008480(n+1)-A332288(n+1)` -/
def P5386226631447218376.Spec : Prop :=
  ∀ n, P5386226631447218376.a n = A332671 (n + 1)

theorem P5386226631447218376.correct : P5386226631447218376.Spec := by
  intro n
  simp only [A332671, Nat.add_sub_cancel]

end A332671

/-! ## A332671.P5054069552613015291

`A335447(n+1)+1-A332288(n+1)`
-/

namespace A332671.P5054069552613015291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335447 (n + 1) + (1 - A332288 (n + 1))

end

end A332671.P5054069552613015291

namespace A332671

/-- `A335447(n+1)+1-A332288(n+1)` -/
def P5054069552613015291.Spec : Prop :=
  ∀ n, P5054069552613015291.a n = A332671 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5054069552613015291.correct : P5054069552613015291.Spec := by
  sequence_tactic Tactics.unfold_references [A332671] [A332671.P5054069552613015291.a, A332671.P5386226631447218376.a] [A008480, A008480.P11368251790691963799.a, A332288, A332288.P15147883188933343980.f1, A332288.P15147883188933343980.a, A335447, A335447.P7231323323693740438.a, A051119, A051119.P33126866714900772.a, A355939, A355939.P3567040578845444235.f1, A355939.P3567040578845444235.f2, A355939.P3567040578845444235.f3, A355939.P3567040578845444235.a, A053585, A053585.P14085926889153451594.a, A006530, A006530.P7497384957521200611.a] {features := []}

end A332671

/-! ## A332671.P18443737979441662080

`A333146(A069799(1+n))`
-/

namespace A332671.P18443737979441662080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333146 (A069799 (1 + n)).toNat

end

end A332671.P18443737979441662080

namespace A332671

/-- `A333146(A069799(1+n))` -/
def P18443737979441662080.Spec : Prop :=
  ∀ n, P18443737979441662080.a n = A332671 (n + 1)

end A332671

/-! ## A332671.P8021129401984692402

`A056076(n+1)%A319004(n+1)`
-/

namespace A332671.P8021129401984692402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A056076 (n + 1)) (A319004 (n + 1))

end

end A332671.P8021129401984692402

namespace A332671

/-- `A056076(n+1)%A319004(n+1)` -/
def P8021129401984692402.Spec : Prop :=
  ∀ n, P8021129401984692402.a n = A332671 (n + 1)

end A332671

/-!
# A332672: Number of non-unimodal permutations of a multiset whose multiplicities are the prime indices of n.

The programs for A332672, the canonical program `A332672.P12069910669757574767` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332672 has offset 1).

The definition of A332672 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A332671, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A332672.P12069910669757574767

`A332671(A181821(n+1))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A332672

/-- `A332671(A181821(n+1))` -/
def P12069910669757574767.Spec : Prop :=
  ∀ n, P12069910669757574767.a n = A332672 (n + 1)

theorem P12069910669757574767.correct : P12069910669757574767.Spec := by
  intro n
  simp only [A332672, Nat.add_sub_cancel]

end A332672

/-! ## A332672.P15293732430590654547

`A318762(n+1)-A332294(n+1)`
-/

namespace A332672.P15293732430590654547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318762 (n + 1) - A332294 (n + 1)

end

end A332672.P15293732430590654547

namespace A332672

/-- `A318762(n+1)-A332294(n+1)` -/
def P15293732430590654547.Spec : Prop :=
  ∀ n, P15293732430590654547.a n = A332672 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15293732430590654547.correct : P15293732430590654547.Spec := by
  sequence_tactic Tactics.offset_window_closers [A332672] [A332672.P15293732430590654547.a, A332672.P12069910669757574767.a] []

end A332672

/-! ## A332672.P5368965549643183181

`A318762(n+1)-A064553(A032742(n+1))`
-/

namespace A332672.P5368965549643183181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318762 (n + 1) - A064553 (A032742 (n + 1)).toNat

end

end A332672.P5368965549643183181

namespace A332672

/-- `A318762(n+1)-A064553(A032742(n+1))` -/
def P5368965549643183181.Spec : Prop :=
  ∀ n, P5368965549643183181.a n = A332672 (n + 1)

end A332672

/-! ## A332672.P12898877934699940392

`A332741(n+1)+A332742(n+1)-A332294(n+1)`
-/

namespace A332672.P12898877934699940392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332741 (n + 1) + (A332742 (n + 1) - A332294 (n + 1))

end

end A332672.P12898877934699940392

namespace A332672

/-- `A332741(n+1)+A332742(n+1)-A332294(n+1)` -/
def P12898877934699940392.Spec : Prop :=
  ∀ n, P12898877934699940392.a n = A332672 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12898877934699940392.correct : P12898877934699940392.Spec := by
  sequence_tactic Tactics.unfold_references [A332672] [A332672.P12898877934699940392.a, A332672.P12069910669757574767.a] [A181821, A181821.P11277667539367847379.a, A332294, A332294.P17472239007547721747.a, A332671, A332671.P5386226631447218376.a, A332741, A332741.P2852046075847775525.a, A332742, A332742.P393402574281145277.a, A008480, A008480.P11368251790691963799.a, A052126, A052126.P1944428405920482243.a, A064553, A064553.P13324500715989758241.a, A108951, A108951.P1294613322156543690.a, A122111, A122111.P18124015185857335041.a, A318762, A318762.P1577526234185032386.a, A332288, A332288.P15147883188933343980.f1, A332288.P15147883188933343980.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A003963, A003963.P6853423646423809573.a, A006530, A006530.P7497384957521200611.a, A051119, A051119.P33126866714900772.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A105560, A105560.P10934841406439867276.a, A355939, A355939.P3567040578845444235.f1, A355939.P3567040578845444235.f2, A355939.P3567040578845444235.f3, A355939.P3567040578845444235.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A008578, A008578.P3639467937083264764.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A053585, A053585.P14085926889153451594.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a] {features := ["choose"]}

end A332672

/-! ## A332672.P16557681001071058500

`A112624(n+1)*A124794(n+1)-A332294(n+1)`
-/

namespace A332672.P16557681001071058500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112624 (n + 1) * A124794 (n + 1) - A332294 (n + 1)

end

end A332672.P16557681001071058500

namespace A332672

/-- `A112624(n+1)*A124794(n+1)-A332294(n+1)` -/
def P16557681001071058500.Spec : Prop :=
  ∀ n, P16557681001071058500.a n = A332672 (n + 1)

end A332672

/-! ## A332672.P9318731154614413973

`A112624(n+1)*A124794(n+1)-A064553(A032742(n+1))`
-/

namespace A332672.P9318731154614413973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112624 (n + 1) * A124794 (n + 1) - A064553 (A032742 (n + 1)).toNat

end

end A332672.P9318731154614413973

namespace A332672

/-- `A112624(n+1)*A124794(n+1)-A064553(A032742(n+1))` -/
def P9318731154614413973.Spec : Prop :=
  ∀ n, P9318731154614413973.a n = A332672 (n + 1)

end A332672

/-! ## A332672.P18295572660410898946

`A318808(2*(1+n))-A332294(n+1)`
-/

namespace A332672.P18295572660410898946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318808 (2 * (1 + n)) - A332294 (n + 1)

end

end A332672.P18295572660410898946

namespace A332672

/-- `A318808(2*(1+n))-A332294(n+1)` -/
def P18295572660410898946.Spec : Prop :=
  ∀ n, P18295572660410898946.a n = A332672 (n + 1)

end A332672

/-! ## A332672.P18239962244513713731

`A318810(2*(n+1))-A332294(n+1)`
-/

namespace A332672.P18239962244513713731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318810 (2 * (n + 1)) - A332294 (n + 1)

end

end A332672.P18239962244513713731

namespace A332672

/-- `A318810(2*(n+1))-A332294(n+1)` -/
def P18239962244513713731.Spec : Prop :=
  ∀ n, P18239962244513713731.a n = A332672 (n + 1)

end A332672

/-! ## A332672.P3074783783977221361

`A318762(n+1)-A064553(A054576(2*(n+1)))`
-/

namespace A332672.P3074783783977221361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318762 (n + 1) - A064553 (A054576 (2 * (n + 1))).toNat

end

end A332672.P3074783783977221361

namespace A332672

/-- `A318762(n+1)-A064553(A054576(2*(n+1)))` -/
def P3074783783977221361.Spec : Prop :=
  ∀ n, P3074783783977221361.a n = A332672 (n + 1)

end A332672

/-!
# A332673: Triangle read by rows where T(n,k) is the number of length-k ordered set partitions of {1..n} whose non-adjacent blocks are pairwise increasing.

The programs for A332673, there is no canonical definition to state claims against.
-/

/-! ## A332673.P4464481157984933546

`A330960(A304336(n))`
-/

namespace A332673.P4464481157984933546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330960 (A304336 n).toNat

end

end A332673.P4464481157984933546

/-! ## A332673.P11401549260796329398

`A121314(n)+A102351(A294609(n))`
-/

namespace A332673.P11401549260796329398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121314 n + A102351 (A294609 n).toNat

end

end A332673.P11401549260796329398

/-! ## A332673.P10428458255795763298

`A131689(n)-A082859(A037954(n))`
-/

namespace A332673.P10428458255795763298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131689 n - A082859 (A037954 n).toNat

end

end A332673.P10428458255795763298

/-! ## A332673.P11806150041656794569

`A131689(n)-A151755(A269939(n))`
-/

namespace A332673.P11806150041656794569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131689 n - A151755 (A269939 n).toNat

end

end A332673.P11806150041656794569

/-! ## A332673.P15914194817965563672

`A057669(n)%A057669(A304334(n))`
-/

namespace A332673.P15914194817965563672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A057669 n) (A057669 (A304334 n).toNat)

end

end A332673.P15914194817965563672

/-!
# A332674: Prime numbers p_k such that p_k == 1 (mod 10) and p_(k+1) == 9 (mod 10).

The programs for A332674, the canonical program `A332674.P11479518678889470787` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332674 has offset 1).

The definition of A332674 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A332674.P4931887384597374382

`A397425(A167487(n+4)-1)`
-/

namespace A332674.P4931887384597374382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397425 (A167487 (n + 4) - 1).toNat

end

end A332674.P4931887384597374382

namespace A332674

/-- `A397425(A167487(n+4)-1)` -/
def P4931887384597374382.Spec : Prop :=
  ∀ n, P4931887384597374382.a n = A332674 (n + 1)

end A332674

/-! ## A332674.P6760109953307513972

`filter[A253970(1+n), A185705(#)]`
-/

namespace A332674.P6760109953307513972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253970 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A185705 (f1 j).toNat = 1) n)

end

end A332674.P6760109953307513972

namespace A332674

/-- `filter[A253970(1+n), A185705(#)]` -/
def P6760109953307513972.Spec : Prop :=
  ∀ n, P6760109953307513972.a n = A332674 (n + 1)

end A332674

/-! ## A332674.P871574039353763652

`∩[A017281(n), A253970(n+1)]`
-/

namespace A332674.P871574039353763652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017281 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253970 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332674.P871574039353763652

namespace A332674

/-- `∩[A017281(n), A253970(n+1)]` -/
def P871574039353763652.Spec : Prop :=
  ∀ n, (P871574039353763652.a n : ℤ) = A332674 (n + 1)

end A332674

/-! ## A332674.P2433486506993834538

`∩[A004615(n+1), A253970(n+1)]`
-/

namespace A332674.P2433486506993834538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004615 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253970 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332674.P2433486506993834538

namespace A332674

/-- `∩[A004615(n+1), A253970(n+1)]` -/
def P2433486506993834538.Spec : Prop :=
  ∀ n, (P2433486506993834538.a n : ℤ) = A332674 (n + 1)

end A332674

/-! ## A332674.P12585306661473779389

`∩[A030430(n+1), A253970(n+1)]`
-/

namespace A332674.P12585306661473779389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253970 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332674.P12585306661473779389

namespace A332674

/-- `∩[A030430(n+1), A253970(n+1)]` -/
def P12585306661473779389.Spec : Prop :=
  ∀ n, (P12585306661473779389.a n : ℤ) = A332674 (n + 1)

end A332674

/-! ## A332674.P11479518678889470787

`∩[A045453(n+1), A253970(n+1)]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A332674

/-- `∩[A045453(n+1), A253970(n+1)]` -/
def P11479518678889470787.Spec : Prop :=
  ∀ n, (P11479518678889470787.a n : ℤ) = A332674 (n + 1)

theorem P11479518678889470787.correct : P11479518678889470787.Spec := by
  intro n
  simp only [A332674, Nat.add_sub_cancel]

end A332674

/-! ## A332674.P16208096588408862754

`∩[A090756(n+1), A253970(n+1)]`
-/

namespace A332674.P16208096588408862754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090756 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253970 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332674.P16208096588408862754

namespace A332674

/-- `∩[A090756(n+1), A253970(n+1)]` -/
def P16208096588408862754.Spec : Prop :=
  ∀ n, (P16208096588408862754.a n : ℤ) = A332674 (n + 1)

end A332674

/-! ## A332674.P10416853284706837080

`∩[A105179(n+1), A253970(n+1)]`
-/

namespace A332674.P10416853284706837080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253970 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332674.P10416853284706837080

namespace A332674

/-- `∩[A105179(n+1), A253970(n+1)]` -/
def P10416853284706837080.Spec : Prop :=
  ∀ n, (P10416853284706837080.a n : ℤ) = A332674 (n + 1)

end A332674

/-! ## A332674.P11501972970465401553

`∩[A225297(n+1), A253970(n+1)]`
-/

namespace A332674.P11501972970465401553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225297 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253970 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332674.P11501972970465401553

namespace A332674

/-- `∩[A225297(n+1), A253970(n+1)]` -/
def P11501972970465401553.Spec : Prop :=
  ∀ n, (P11501972970465401553.a n : ℤ) = A332674 (n + 1)

end A332674

/-! ## A332674.P3552896463147898966

`∩[A253970(n+1), A277588(n+1)]`
-/

namespace A332674.P3552896463147898966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253970 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332674.P3552896463147898966

namespace A332674

/-- `∩[A253970(n+1), A277588(n+1)]` -/
def P3552896463147898966.Spec : Prop :=
  ∀ n, (P3552896463147898966.a n : ℤ) = A332674 (n + 1)

end A332674

/-! ## A332674.P3849743705449759958

`∩[A253970(n+1), A327752(n+1)]`
-/

namespace A332674.P3849743705449759958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253970 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327752 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332674.P3849743705449759958

namespace A332674

/-- `∩[A253970(n+1), A327752(n+1)]` -/
def P3849743705449759958.Spec : Prop :=
  ∀ n, (P3849743705449759958.a n : ℤ) = A332674 (n + 1)

end A332674

/-! ## A332674.P10852007987733925587

`∩[A253970(n+1), A331194(n+1)]`
-/

namespace A332674.P10852007987733925587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253970 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331194 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332674.P10852007987733925587

namespace A332674

/-- `∩[A253970(n+1), A331194(n+1)]` -/
def P10852007987733925587.Spec : Prop :=
  ∀ n, (P10852007987733925587.a n : ℤ) = A332674 (n + 1)

end A332674

/-!
# A332675: Prime numbers p_k such that p_k == 3 (mod 10) and p_(k+1) == 1 (mod 10).

The programs for A332675, there is no canonical definition to state claims against.
-/

/-! ## A332675.P2968867417527689494

`∩[5*n+8, A129809(n+2)]`
-/

namespace A332675.P2968867417527689494
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n + 8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129809 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332675.P2968867417527689494

/-! ## A332675.P7995581456230969659

`filter[A129809(n+2), A185706(#)]`
-/

namespace A332675.P7995581456230969659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129809 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A185706 (f1 j).toNat = 1) n)

end

end A332675.P7995581456230969659

/-! ## A332675.P2558217292685112026

`filter[A129809(n+3), A232990(#)]`
-/

namespace A332675.P2558217292685112026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129809 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A232990 (f1 j).toNat = 1) n)

end

end A332675.P2558217292685112026

/-! ## A332675.P9302874161786629710

`∩[A129809(n+2), A017305(n)]`
-/

namespace A332675.P9302874161786629710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129809 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017305 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332675.P9302874161786629710

/-! ## A332675.P4559612780166190244

`∩[A129809(n+2), A277588(n+2)+2]`
-/

namespace A332675.P4559612780166190244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129809 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277588 (n + 2) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332675.P4559612780166190244

/-!
# A332676: Prime numbers p_k such that p_k == 3 (mod 10) and p_(k+1) == 3 (mod 10).

The programs for A332676, the canonical program `A332676.P3385004995648683764` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332676 has offset 1).

The definition of A332676 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1157 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A332676.P11666885781245406504

`∩[A030431(n+1), A290450(n+1)]`
-/

namespace A332676.P11666885781245406504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290450 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332676.P11666885781245406504

namespace A332676

/-- `∩[A030431(n+1), A290450(n+1)]` -/
def P11666885781245406504.Spec : Prop :=
  ∀ n, (P11666885781245406504.a n : ℤ) = A332676 (n + 1)

end A332676

/-! ## A332676.P15506467091013270214

`∩[A045414(n+1), A290450(n+1)]`
-/

namespace A332676.P15506467091013270214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045414 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290450 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332676.P15506467091013270214

namespace A332676

/-- `∩[A045414(n+1), A290450(n+1)]` -/
def P15506467091013270214.Spec : Prop :=
  ∀ n, (P15506467091013270214.a n : ℤ) = A332676 (n + 1)

end A332676

/-! ## A332676.P3385004995648683764

`∩[5*A024896(n+1)-2, A290450(n+1)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A332676

/-- `∩[5*A024896(n+1)-2, A290450(n+1)]` -/
def P3385004995648683764.Spec : Prop :=
  ∀ n, (P3385004995648683764.a n : ℤ) = A332676 (n + 1)

theorem P3385004995648683764.correct : P3385004995648683764.Spec := by
  intro n
  simp only [A332676, Nat.add_sub_cancel]

end A332676

/-! ## A332676.P12887205877835801680

`∩[A004617(n+1), A290450(n+1)]`
-/

namespace A332676.P12887205877835801680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004617 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290450 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332676.P12887205877835801680

namespace A332676

/-- `∩[A004617(n+1), A290450(n+1)]` -/
def P12887205877835801680.Spec : Prop :=
  ∀ n, (P12887205877835801680.a n : ℤ) = A332676 (n + 1)

end A332676

/-! ## A332676.P8507403314542338823

`∩[A000040(A049508(n+1)), A290450(n+1)]`
-/

namespace A332676.P8507403314542338823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A049508 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290450 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332676.P8507403314542338823

namespace A332676

/-- `∩[A000040(A049508(n+1)), A290450(n+1)]` -/
def P8507403314542338823.Spec : Prop :=
  ∀ n, (P8507403314542338823.a n : ℤ) = A332676 (n + 1)

end A332676

/-! ## A332676.P10869680512983156756

`A000040(∩[A049508(n+1)-1, A049508(n+1)])`
-/

namespace A332676.P10869680512983156756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049508 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049508 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A332676.P10869680512983156756

namespace A332676

/-- `A000040(∩[A049508(n+1)-1, A049508(n+1)])` -/
def P10869680512983156756.Spec : Prop :=
  ∀ n, P10869680512983156756.a n = A332676 (n + 1)

end A332676

/-! ## A332676.P15159961907270663023

`∩[A290450(n+1), A017305(n)]`
-/

namespace A332676.P15159961907270663023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290450 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017305 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332676.P15159961907270663023

namespace A332676

/-- `∩[A290450(n+1), A017305(n)]` -/
def P15159961907270663023.Spec : Prop :=
  ∀ n, (P15159961907270663023.a n : ℤ) = A332676 (n + 1)

end A332676

/-! ## A332676.P16741663382012577967

`∩[A290450(n+1), A017281(n)+2]`
-/

namespace A332676.P16741663382012577967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290450 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017281 n + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332676.P16741663382012577967

namespace A332676

/-- `∩[A290450(n+1), A017281(n)+2]` -/
def P16741663382012577967.Spec : Prop :=
  ∀ n, (P16741663382012577967.a n : ℤ) = A332676 (n + 1)

end A332676

/-! ## A332676.P12317483491737842928

`∩[A045414(n+2), A151799(A045414(n+2))]`
-/

namespace A332676.P12317483491737842928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045414 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (A045414 (n + 2)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332676.P12317483491737842928

namespace A332676

/-- `∩[A045414(n+2), A151799(A045414(n+2))]` -/
def P12317483491737842928.Spec : Prop :=
  ∀ n, (P12317483491737842928.a n : ℤ) = A332676 (n + 1)

end A332676

/-! ## A332676.P11885204737593799032

`filter[A290450(n+1), A185706(#)]`
-/

namespace A332676.P11885204737593799032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290450 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A185706 (f1 j).toNat = 1) n)

end

end A332676.P11885204737593799032

namespace A332676

/-- `filter[A290450(n+1), A185706(#)]` -/
def P11885204737593799032.Spec : Prop :=
  ∀ n, P11885204737593799032.a n = A332676 (n + 1)

end A332676

/-!
# A332677: a(n) is the number of ways n can be obtained by adding some digit of a number k to k.

The programs for A332677, there is no canonical definition to state claims against.
-/

/-! ## A332677.P11964556321860624002

`floor(A074323(n)/A018452(n+1))`
-/

namespace A332677.P11964556321860624002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A074323 n : ℚ) / (A018452 (n + 1) : ℚ)⌋

end

end A332677.P11964556321860624002

/-! ## A332677.P12480887128705105035

`A004216(A027693(A029191(n)²))`
-/

namespace A332677.P12480887128705105035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004216 (A027693 (A029191 n ^ 2).toNat).toNat

end

end A332677.P12480887128705105035

/-! ## A332677.P3776540960640444755

`A001221(A361522(n)+A196933(n))`
-/

namespace A332677.P3776540960640444755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A361522 n + A196933 n).toNat

end

end A332677.P3776540960640444755

/-! ## A332677.P1744915290603215989

`C(A008615(n), A276150(A276085(n+1)))`
-/

namespace A332677.P1744915290603215989
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A008615 n).toNat (A276150 (A276085 (n + 1)).toNat).toNat

end

end A332677.P1744915290603215989

/-! ## A332677.P14529507581696516203

`A029244(n)+A016389(A022166(n))`
-/

namespace A332677.P14529507581696516203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029244 n + A016389 (A022166 n).toNat

end

end A332677.P14529507581696516203

/-!
# A332679: a(n) = (-1)^n * n! * Laguerre(n, 4*n).

The programs for A332679, there is no canonical definition to state claims against.
-/

/-! ## A332679.P3233928971437073072

`A000142(n)*A194960(A186446(n))`
-/

namespace A332679.P3233928971437073072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A194960 (A186446 n).toNat

end

end A332679.P3233928971437073072

/-!
# A332681: a(n) = Sum_{k=1..n} mu(k) * ceiling(n/k)^2.

The programs for A332681, the canonical program `A332681.P13476589494095129683` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332681 has offset 1).

The definition of A332681 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, A008683(#+1)*ceil((n+1)/(#+1))²]` (program `A332681.P13476589494095129683`, by `A332681.P13476589494095129683.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A332681.P13476589494095129683

`∑{#}[n, A008683(#+1)*ceil((n+1)/(#+1))²]`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A332681

/-- `∑{#}[n, A008683(#+1)*ceil((n+1)/(#+1))²]` -/
def P13476589494095129683.Spec : Prop :=
  ∀ n, P13476589494095129683.a n = A332681 (n + 1)

theorem P13476589494095129683.correct : P13476589494095129683.Spec := by
  intro n
  simp only [A332681, Nat.add_sub_cancel]

end A332681

/-! ## A332681.P4293370200577524133

`A049691(n)+∑[∏{e}[n+1, -floor(1/#)]]`
-/

namespace A332681.P4293370200577524133
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (-⌊1 / (Nat.factorization (f2 n) p : ℚ)⌋)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049691 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332681.P4293370200577524133

namespace A332681

/-- `A049691(n)+∑[∏{e}[n+1, -floor(1/#)]]` -/
def P4293370200577524133.Spec : Prop :=
  ∀ n, P4293370200577524133.a n = A332681 (n + 1)

end A332681

/-! ## A332681.P7975831288480724424

`A049691(n)+A002321(n+1)`
-/

namespace A332681.P7975831288480724424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049691 n + A002321 (n + 1)

end

end A332681.P7975831288480724424

namespace A332681

/-- `A049691(n)+A002321(n+1)` -/
def P7975831288480724424.Spec : Prop :=
  ∀ n, P7975831288480724424.a n = A332681 (n + 1)

end A332681

/-! ## A332681.P5567421733344010163

`A049691(n)+∑[A008683(n+1)]`
-/

namespace A332681.P5567421733344010163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049691 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332681.P5567421733344010163

namespace A332681

/-- `A049691(n)+∑[A008683(n+1)]` -/
def P5567421733344010163.Spec : Prop :=
  ∀ n, P5567421733344010163.a n = A332681 (n + 1)

end A332681

/-! ## A332681.P11275047472782938807

`A049691(n)+∑[A007423(n+1)-1]`
-/

namespace A332681.P11275047472782938807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007423 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049691 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332681.P11275047472782938807

namespace A332681

/-- `A049691(n)+∑[A007423(n+1)-1]` -/
def P11275047472782938807.Spec : Prop :=
  ∀ n, P11275047472782938807.a n = A332681 (n + 1)

end A332681

/-! ## A332681.P11091945498488786873

`A049632(n)-∑[A157658(n+1)]`
-/

namespace A332681.P11091945498488786873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157658 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049632 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332681.P11091945498488786873

namespace A332681

/-- `A049632(n)-∑[A157658(n+1)]` -/
def P11091945498488786873.Spec : Prop :=
  ∀ n, P11091945498488786873.a n = A332681 (n + 1)

end A332681

/-! ## A332681.P2859385496775753805

`∑[A008683(n+1)]+A049632(n)-1`
-/

namespace A332681.P2859385496775753805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (A049632 n - 1)

end

end A332681.P2859385496775753805

namespace A332681

/-- `∑[A008683(n+1)]+A049632(n)-1` -/
def P2859385496775753805.Spec : Prop :=
  ∀ n, P2859385496775753805.a n = A332681 (n + 1)

end A332681

/-! ## A332681.P415189595138189704

`A206297(n+1)+A002321(n+1)%(n+1)`
-/

namespace A332681.P415189595138189704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206297 (n + 1) + Int.tmod (A002321 (n + 1)) (n + 1 : ℤ)

end

end A332681.P415189595138189704

namespace A332681

/-- `A206297(n+1)+A002321(n+1)%(n+1)` -/
def P415189595138189704.Spec : Prop :=
  ∀ n, P415189595138189704.a n = A332681 (n + 1)

end A332681

/-! ## A332681.P12461326091333963486

`A004273(A049643(n))+A002321(n+1)`
-/

namespace A332681.P12461326091333963486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A049643 n).toNat + A002321 (n + 1)

end

end A332681.P12461326091333963486

namespace A332681

/-- `A004273(A049643(n))+A002321(n+1)` -/
def P12461326091333963486.Spec : Prop :=
  ∀ n, P12461326091333963486.a n = A332681 (n + 1)

end A332681

/-! ## A332681.P6233445027597897990

`A004273(A049643(n))+∑[A008683(n+1)]`
-/

namespace A332681.P6233445027597897990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A049643 n).toNat + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332681.P6233445027597897990

namespace A332681

/-- `A004273(A049643(n))+∑[A008683(n+1)]` -/
def P6233445027597897990.Spec : Prop :=
  ∀ n, P6233445027597897990.a n = A332681 (n + 1)

end A332681

/-! ## A332681.P13398408891518174638

`A103517(A002088(n))-∑[A157658(n+1)]`
-/

namespace A332681.P13398408891518174638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157658 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 (A002088 n).toNat - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332681.P13398408891518174638

namespace A332681

/-- `A103517(A002088(n))-∑[A157658(n+1)]` -/
def P13398408891518174638.Spec : Prop :=
  ∀ n, P13398408891518174638.a n = A332681 (n + 1)

end A332681

/-!
# A332682: a(n) = Sum_{k=1..n} (-1)^(k+1) * ceiling(n/k).

The programs for A332682, the canonical program `A332682.P10070735383209877155` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332682 has offset 1).

The definition of A332682 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (-1)^(#+2)*ceil((n+1)/(#+1))]` (program `A332682.P10070735383209877155`, by `A332682.P10070735383209877155.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A332682.P10070735383209877155

`∑{#}[n, (-1)^(#+2)*ceil((n+1)/(#+1))]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332682

/-- `∑{#}[n, (-1)^(#+2)*ceil((n+1)/(#+1))]` -/
def P10070735383209877155.Spec : Prop :=
  ∀ n, P10070735383209877155.a n = A332682 (n + 1)

theorem P10070735383209877155.correct : P10070735383209877155.Spec := by
  intro n
  simp only [A332682, Nat.add_sub_cancel]

end A332682

/-! ## A332682.P7283793099848226627

`∑[(-1)^n-∑{d}[n, (-1)^#]]`
-/

namespace A332682.P7283793099848226627
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n - ∑ d ∈ Nat.divisors (f2 n), (-1) ^ d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332682.P7283793099848226627

namespace A332682

/-- `∑[(-1)^n-∑{d}[n, (-1)^#]]` -/
def P7283793099848226627.Spec : Prop :=
  ∀ n, P7283793099848226627.a n = A332682 (n + 1)

end A332682

/-! ## A332682.P15352307557814610725

`∑[∑{d}[n, -(-1)^#]+(-1)^n]`
-/

namespace A332682.P15352307557814610725
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), (-((-1) ^ d)) + (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332682.P15352307557814610725

namespace A332682

/-- `∑[∑{d}[n, -(-1)^#]+(-1)^n]` -/
def P15352307557814610725.Spec : Prop :=
  ∀ n, P15352307557814610725.a n = A332682 (n + 1)

end A332682

/-! ## A332682.P7188219575535918231

`∑[∑{d}[n, #-xor(1, #)]]+(n+1)%2`
-/

namespace A332682.P7188219575535918231
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), ((d : ℤ) - (Nat.xor 1 d : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (((n + 1) % 2 : ℕ) : ℤ)

end

end A332682.P7188219575535918231

namespace A332682

/-- `∑[∑{d}[n, #-xor(1, #)]]+(n+1)%2` -/
def P7188219575535918231.Spec : Prop :=
  ∀ n, P7188219575535918231.a n = A332682 (n + 1)

end A332682

/-! ## A332682.P8659423961221091015

`gcd(2, n)+n-∑[∑{d}[n, (-1)^#]+1]`
-/

namespace A332682.P8659423961221091015
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), (-1) ^ d + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) + ((n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A332682.P8659423961221091015

namespace A332682

/-- `gcd(2, n)+n-∑[∑{d}[n, (-1)^#]+1]` -/
def P8659423961221091015.Spec : Prop :=
  ∀ n, P8659423961221091015.a n = A332682 (n + 1)

end A332682

/-! ## A332682.P2847623643440007249

`or(1, n)-A075997(n)`
-/

namespace A332682.P2847623643440007249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n : ℤ) - A075997 n

end

end A332682.P2847623643440007249

namespace A332682

/-- `or(1, n)-A075997(n)` -/
def P2847623643440007249.Spec : Prop :=
  ∀ n, P2847623643440007249.a n = A332682 (n + 1)

end A332682

/-! ## A332682.P12737053408847003085

`A059851(n)+log2(gcd(2, n))`
-/

namespace A332682.P12737053408847003085
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A059851 n : ℝ) + Real.logb 2 (Nat.gcd 2 n : ℝ)

end

end A332682.P12737053408847003085

namespace A332682

/-- `A059851(n)+log2(gcd(2, n))` -/
def P12737053408847003085.Spec : Prop :=
  ∀ n, P12737053408847003085.a n = (A332682 (n + 1) : ℝ)

end A332682

/-! ## A332682.P293772606513335786

`A325937(n)+a(n-1)` with `a(0)=1`
-/

namespace A332682.P293772606513335786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A325937 n + a (n - 1)

end

end A332682.P293772606513335786

namespace A332682

/-- `A325937(n)+a(n-1)` -/
def P293772606513335786.Spec : Prop :=
  ∀ n, P293772606513335786.a n = A332682 (n + 1)

end A332682

/-! ## A332682.P13858137233302761088

`∑[A325937(abs(1-n)+1)]`
-/

namespace A332682.P13858137233302761088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325937 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332682.P13858137233302761088

namespace A332682

/-- `∑[A325937(abs(1-n)+1)]` -/
def P13858137233302761088.Spec : Prop :=
  ∀ n, P13858137233302761088.a n = A332682 (n + 1)

end A332682

/-! ## A332682.P276008614541117828

`A059841(n)-∑[∑{d}[n, (-1)^#]]`
-/

namespace A332682.P276008614541117828
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), (-1) ^ d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332682.P276008614541117828

namespace A332682

/-- `A059841(n)-∑[∑{d}[n, (-1)^#]]` -/
def P276008614541117828.Spec : Prop :=
  ∀ n, P276008614541117828.a n = A332682 (n + 1)

end A332682

/-! ## A332682.P12551996280454820466

`∑[A033999(n)]-∑[∑{d}[n, (-1)^#]]`
-/

namespace A332682.P12551996280454820466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), (-1) ^ d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ∑ j ∈ Finset.range (n + 1), f2 j

end

end A332682.P12551996280454820466

namespace A332682

/-- `∑[A033999(n)]-∑[∑{d}[n, (-1)^#]]` -/
def P12551996280454820466.Spec : Prop :=
  ∀ n, P12551996280454820466.a n = A332682 (n + 1)

end A332682

/-! ## A332682.P291463071403562210

`A059851(n)+A059841(n)`
-/

namespace A332682.P291463071403562210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059851 n + A059841 n

end

end A332682.P291463071403562210

namespace A332682

/-- `A059851(n)+A059841(n)` -/
def P291463071403562210.Spec : Prop :=
  ∀ n, P291463071403562210.a n = A332682 (n + 1)

end A332682

/-! ## A332682.P2601058459022114170

`A109613(n)-A075997(n)`
-/

namespace A332682.P2601058459022114170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 n - A075997 n

end

end A332682.P2601058459022114170

namespace A332682

/-- `A109613(n)-A075997(n)` -/
def P2601058459022114170.Spec : Prop :=
  ∀ n, P2601058459022114170.a n = A332682 (n + 1)

end A332682

/-! ## A332682.P17901372467403569283

`A059851(n)+∑[A033999(n)]`
-/

namespace A332682.P17901372467403569283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059851 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332682.P17901372467403569283

namespace A332682

/-- `A059851(n)+∑[A033999(n)]` -/
def P17901372467403569283.Spec : Prop :=
  ∀ n, P17901372467403569283.a n = A332682 (n + 1)

end A332682

/-! ## A332682.P7912937745389872794

`A059851(n)+Δ[A110654(n)]`
-/

namespace A332682.P7912937745389872794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059851 n + (f1 (n + 1) - f1 n)

end

end A332682.P7912937745389872794

namespace A332682

/-- `A059851(n)+Δ[A110654(n)]` -/
def P7912937745389872794.Spec : Prop :=
  ∀ n, P7912937745389872794.a n = A332682 (n + 1)

end A332682

/-! ## A332682.P2286593588348037286

`A059851(n)+char[A005843(n)]`
-/

namespace A332682.P2286593588348037286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059851 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A332682.P2286593588348037286

namespace A332682

/-- `A059851(n)+char[A005843(n)]` -/
def P2286593588348037286.Spec : Prop :=
  ∀ n, P2286593588348037286.a n = A332682 (n + 1)

end A332682

/-! ## A332682.P9983920766836108782

`A059851(n)+1-A000035(n)`
-/

namespace A332682.P9983920766836108782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059851 n + (1 - A000035 n)

end

end A332682.P9983920766836108782

namespace A332682

/-- `A059851(n)+1-A000035(n)` -/
def P9983920766836108782.Spec : Prop :=
  ∀ n, P9983920766836108782.a n = A332682 (n + 1)

end A332682

/-! ## A332682.P7982597526704785160

`A275495(n+1)+1-A325937(n+1)`
-/

namespace A332682.P7982597526704785160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275495 (n + 1) + (1 - A325937 (n + 1))

end

end A332682.P7982597526704785160

namespace A332682

/-- `A275495(n+1)+1-A325937(n+1)` -/
def P7982597526704785160.Spec : Prop :=
  ∀ n, P7982597526704785160.a n = A332682 (n + 1)

end A332682

/-! ## A332682.P6235669300009854758

`A059851(n+1)+A059851(n)-A275495(n+1)`
-/

namespace A332682.P6235669300009854758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059851 (n + 1) + (A059851 n - A275495 (n + 1))

end

end A332682.P6235669300009854758

namespace A332682

/-- `A059851(n+1)+A059851(n)-A275495(n+1)` -/
def P6235669300009854758.Spec : Prop :=
  ∀ n, P6235669300009854758.a n = A332682 (n + 1)

end A332682

/-! ## A332682.P6189074977917598654

`A059851(n)+A000035(n+1)`
-/

namespace A332682.P6189074977917598654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059851 n + A000035 (n + 1)

end

end A332682.P6189074977917598654

namespace A332682

/-- `A059851(n)+A000035(n+1)` -/
def P6189074977917598654.Spec : Prop :=
  ∀ n, P6189074977917598654.a n = A332682 (n + 1)

end A332682

/-!
# A332683: a(n) = Sum_{k=1..n, gcd(n, k) = 1} ceiling(n/k).

The programs for A332683, the canonical program `A332683.P18159224603667578435` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332683 has offset 1).

The definition of A332683 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332683.P18159224603667578435

`∑{d}[n+1, A008683((n+1)/#)*A006590(#)]`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A332683

/-- `∑{d}[n+1, A008683((n+1)/#)*A006590(#)]` -/
def P18159224603667578435.Spec : Prop :=
  ∀ n, P18159224603667578435.a n = A332683 (n + 1)

theorem P18159224603667578435.correct : P18159224603667578435.Spec := by
  intro n
  simp only [A332683, Nat.add_sub_cancel]

end A332683

/-! ## A332683.P10016731811092419577

`A116477(n+1)+A109606(n+1)`
-/

namespace A332683.P10016731811092419577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116477 (n + 1) + A109606 (n + 1)

end

end A332683.P10016731811092419577

namespace A332683

/-- `A116477(n+1)+A109606(n+1)` -/
def P10016731811092419577.Spec : Prop :=
  ∀ n, P10016731811092419577.a n = A332683 (n + 1)

end A332683

/-! ## A332683.P3379289815730959820

`A116477(n+1)+Δ[A005728(n)]-1`
-/

namespace A332683.P3379289815730959820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116477 (n + 1) + (f1 (n + 1) - f1 n - 1)

end

end A332683.P3379289815730959820

namespace A332683

/-- `A116477(n+1)+Δ[A005728(n)]-1` -/
def P3379289815730959820.Spec : Prop :=
  ∀ n, P3379289815730959820.a n = A332683 (n + 1)

end A332683

/-! ## A332683.P14970043768767477251

`A000010(n+1)+A116477(n+1)-1`
-/

namespace A332683.P14970043768767477251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) + (A116477 (n + 1) - 1)

end

end A332683.P14970043768767477251

namespace A332683

/-- `A000010(n+1)+A116477(n+1)-1` -/
def P14970043768767477251.Spec : Prop :=
  ∀ n, P14970043768767477251.a n = A332683 (n + 1)

end A332683

/-! ## A332683.P157968017689087593

`A039649(n+1)+A116477(n+1)-2`
-/

namespace A332683.P157968017689087593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039649 (n + 1) + (A116477 (n + 1) - 2)

end

end A332683.P157968017689087593

namespace A332683

/-- `A039649(n+1)+A116477(n+1)-2` -/
def P157968017689087593.Spec : Prop :=
  ∀ n, P157968017689087593.a n = A332683 (n + 1)

end A332683

/-! ## A332683.P15931641626157433394

`A116477(n+1)-A051953(n+1)+n`
-/

namespace A332683.P15931641626157433394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116477 (n + 1) - A051953 (n + 1) + (n : ℤ)

end

end A332683.P15931641626157433394

namespace A332683

/-- `A116477(n+1)-A051953(n+1)+n` -/
def P15931641626157433394.Spec : Prop :=
  ∀ n, P15931641626157433394.a n = A332683 (n + 1)

end A332683

/-! ## A332683.P11173983188310399264

`∑{d}[n+1, A055615(#)*A333465((n+1)/#)]`
-/

namespace A332683.P11173983188310399264
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A055615 d * A333465 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332683.P11173983188310399264

namespace A332683

/-- `∑{d}[n+1, A055615(#)*A333465((n+1)/#)]` -/
def P11173983188310399264.Spec : Prop :=
  ∀ n, P11173983188310399264.a n = A332683 (n + 1)

end A332683

/-! ## A332683.P9208201085433825092

`A116477(n+1)-A024000(A000010(n+1))`
-/

namespace A332683.P9208201085433825092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116477 (n + 1) - A024000 (A000010 (n + 1)).toNat

end

end A332683.P9208201085433825092

namespace A332683

/-- `A116477(n+1)-A024000(A000010(n+1))` -/
def P9208201085433825092.Spec : Prop :=
  ∀ n, P9208201085433825092.a n = A332683 (n + 1)

end A332683

/-! ## A332683.P17764402611431950515

`A116477(n+1)+n-∑{#}[n, 1-floor(1/gcd(n+1, #))]`
-/

namespace A332683.P17764402611431950515
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116477 (n + 1) + ((n : ℤ) - ∑ k ∈ Finset.range (f1 n + 1), (1 - ⌊1 / (Nat.gcd (n + 1) k : ℚ)⌋))

end

end A332683.P17764402611431950515

namespace A332683

/-- `A116477(n+1)+n-∑{#}[n, 1-floor(1/gcd(n+1, #))]` -/
def P17764402611431950515.Spec : Prop :=
  ∀ n, P17764402611431950515.a n = A332683 (n + 1)

end A332683

/-!
# A332684: a(n) = Sum_{k=1..n} mu(gcd(n, k)) * floor(n/k).

The programs for A332684, the canonical program `A332684.P5910017574104406358` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332684 has offset 1).

The definition of A332684 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, A008683(gcd(n+1, #+1))*floor((n+1)/(#+1))]` (program `A332684.P5910017574104406358`, by `A332684.P5910017574104406358.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A332684.P4180406671689879506

`∑{d}[n+1, A007427((n+1)/#)*A006218(#)]`
-/

namespace A332684.P4180406671689879506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007427 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat * A006218 d

end

end A332684.P4180406671689879506

namespace A332684

/-- `∑{d}[n+1, A007427((n+1)/#)*A006218(#)]` -/
def P4180406671689879506.Spec : Prop :=
  ∀ n, P4180406671689879506.a n = A332684 (n + 1)

end A332684

/-! ## A332684.P15559530178044829859

`∑{d}[n+1, A008683((n+1)/#)*A116477(#)]`
-/

namespace A332684.P15559530178044829859
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat * A116477 d

end

end A332684.P15559530178044829859

namespace A332684

/-- `∑{d}[n+1, A008683((n+1)/#)*A116477(#)]` -/
def P15559530178044829859.Spec : Prop :=
  ∀ n, P15559530178044829859.a n = A332684 (n + 1)

end A332684

/-! ## A332684.P5910017574104406358

`∑{#}[n, A008683(gcd(n+1, #+1))*floor((n+1)/(#+1))]`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A332684

/-- `∑{#}[n, A008683(gcd(n+1, #+1))*floor((n+1)/(#+1))]` -/
def P5910017574104406358.Spec : Prop :=
  ∀ n, P5910017574104406358.a n = A332684 (n + 1)

theorem P5910017574104406358.correct : P5910017574104406358.Spec := by
  intro n
  simp only [A332684, Nat.add_sub_cancel]

end A332684

/-! ## A332684.P8972618175803108793

`∑{d}[n+1, A007428(#)*A143356((n+1)/#)]`
-/

namespace A332684.P8972618175803108793
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007428 d * A143356 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332684.P8972618175803108793

namespace A332684

/-- `∑{d}[n+1, A007428(#)*A143356((n+1)/#)]` -/
def P8972618175803108793.Spec : Prop :=
  ∀ n, P8972618175803108793.a n = A332684 (n + 1)

end A332684

/-! ## A332684.P17672660926878531344

`∑{d}[n+1, A046692(#)*A333463((n+1)/#)]`
-/

namespace A332684.P17672660926878531344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A046692 d * A333463 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A332684.P17672660926878531344

namespace A332684

/-- `∑{d}[n+1, A046692(#)*A333463((n+1)/#)]` -/
def P17672660926878531344.Spec : Prop :=
  ∀ n, P17672660926878531344.a n = A332684 (n + 1)

end A332684

/-!
# A332685: a(n) = Sum_{k=1..n} mu(k/gcd(n, k)).

The programs for A332685, the canonical program `A332685.P3824772007712015495` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332685 has offset 1).

The definition of A332685 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, A008683((#+1)/gcd(n+1, #+1))]` (program `A332685.P3824772007712015495`, by `A332685.P3824772007712015495.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A332685.P4374103295792338393

`∑{d}[n+1, A112399(#)]`
-/

namespace A332685.P4374103295792338393
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A112399 d

end

end A332685.P4374103295792338393

namespace A332685

/-- `∑{d}[n+1, A112399(#)]` -/
def P4374103295792338393.Spec : Prop :=
  ∀ n, P4374103295792338393.a n = A332685 (n + 1)

end A332685

/-! ## A332685.P5566430761403905686

`∑{#}[n, A008683(lcm(n+1, #+1)/(n+1))]`
-/

namespace A332685.P5566430761403905686
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A008683 (SequenceMachineLib.roundAway ((Nat.lcm (n + 1) (k + 1) : ℚ) / (n + 1 : ℚ))).toNat

end

end A332685.P5566430761403905686

namespace A332685

/-- `∑{#}[n, A008683(lcm(n+1, #+1)/(n+1))]` -/
def P5566430761403905686.Spec : Prop :=
  ∀ n, P5566430761403905686.a n = A332685 (n + 1)

end A332685

/-! ## A332685.P3824772007712015495

`∑{#}[n, A008683((#+1)/gcd(n+1, #+1))]`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A332685

/-- `∑{#}[n, A008683((#+1)/gcd(n+1, #+1))]` -/
def P3824772007712015495.Spec : Prop :=
  ∀ n, P3824772007712015495.a n = A332685 (n + 1)

theorem P3824772007712015495.correct : P3824772007712015495.Spec := by
  intro n
  simp only [A332685, Nat.add_sub_cancel]

end A332685

/-!
# A332686: a(n) = Sum_{k=1..n} phi(k/gcd(n, k)).

The programs for A332686, the canonical program `A332686.P11805759045295753798` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332686 has offset 1).

The definition of A332686 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, A000010((#+1)/gcd(n+1, #+1))]` (program `A332686.P11805759045295753798`, by `A332686.P11805759045295753798.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A332686.P14691142514204820845

`∑{d}[n+1, A053570(#)]`
-/

namespace A332686.P14691142514204820845
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A053570 d

end

end A332686.P14691142514204820845

namespace A332686

/-- `∑{d}[n+1, A053570(#)]` -/
def P14691142514204820845.Spec : Prop :=
  ∀ n, P14691142514204820845.a n = A332686 (n + 1)

end A332686

/-! ## A332686.P13970498737276641697

`∑{#}[n, A000010(lcm(n+1, #+1)/(n+1))]`
-/

namespace A332686.P13970498737276641697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000010 (SequenceMachineLib.roundAway ((Nat.lcm (n + 1) (k + 1) : ℚ) / (n + 1 : ℚ))).toNat

end

end A332686.P13970498737276641697

namespace A332686

/-- `∑{#}[n, A000010(lcm(n+1, #+1)/(n+1))]` -/
def P13970498737276641697.Spec : Prop :=
  ∀ n, P13970498737276641697.a n = A332686 (n + 1)

end A332686

/-! ## A332686.P11805759045295753798

`∑{#}[n, A000010((#+1)/gcd(n+1, #+1))]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A332686

/-- `∑{#}[n, A000010((#+1)/gcd(n+1, #+1))]` -/
def P11805759045295753798.Spec : Prop :=
  ∀ n, P11805759045295753798.a n = A332686 (n + 1)

theorem P11805759045295753798.correct : P11805759045295753798.Spec := by
  intro n
  simp only [A332686, Nat.add_sub_cancel]

end A332686

/-!
# A332687: a(n) = Sum_{k=1..n} ceiling(n/prime(k)).

The programs for A332687, the canonical program `A332687.P7033067097741737026` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332687 has offset 1).

The definition of A332687 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, ceil((n+1)/A000040(#+1))]` (program `A332687.P7033067097741737026`, by `A332687.P7033067097741737026.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A332687.P7033067097741737026

`∑{#}[n, ceil((n+1)/A000040(#+1))]`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A332687

/-- `∑{#}[n, ceil((n+1)/A000040(#+1))]` -/
def P7033067097741737026.Spec : Prop :=
  ∀ n, P7033067097741737026.a n = A332687 (n + 1)

theorem P7033067097741737026.correct : P7033067097741737026.Spec := by
  intro n
  simp only [A332687, Nat.add_sub_cancel]

end A332687

/-! ## A332687.P4462268945265255808

`n+1-A001221(n+1)+∑{#}[n, A000720(floor((n+1)/(#+1)))]`
-/

namespace A332687.P4462268945265255808
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A001221 (n + 1) + ∑ k ∈ Finset.range (f1 n + 1), A000720 ⌊(n + 1 : ℚ) / (k + 1 : ℚ)⌋.toNat

end

end A332687.P4462268945265255808

namespace A332687

/-- `n+1-A001221(n+1)+∑{#}[n, A000720(floor((n+1)/(#+1)))]` -/
def P4462268945265255808.Spec : Prop :=
  ∀ n, P4462268945265255808.a n = A332687 (n + 1)

end A332687

/-! ## A332687.P17057081320270552118

`∑[∑{e}[∏{p}[n, #], #]+1]`
-/

namespace A332687.P17057081320270552118
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), p

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332687.P17057081320270552118

namespace A332687

/-- `∑[∑{e}[∏{p}[n, #], #]+1]` -/
def P17057081320270552118.Spec : Prop :=
  ∀ n, (P17057081320270552118.a n : ℤ) = A332687 (n + 1)

end A332687

/-! ## A332687.P7923000354231338200

`∑[∑{e}[2*∏{p}[n, #], #]]`
-/

namespace A332687.P7923000354231338200
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∏ p ∈ Nat.primeFactors (f3 n), p)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332687.P7923000354231338200

namespace A332687

/-- `∑[∑{e}[2*∏{p}[n, #], #]]` -/
def P7923000354231338200.Spec : Prop :=
  ∀ n, (P7923000354231338200.a n : ℤ) = A332687 (n + 1)

end A332687

/-! ## A332687.P18029388117085044406

`∑[∑{p}[n, floor(atan(#))]+1]`
-/

namespace A332687.P18029388117085044406
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), ⌊Real.arctan (p : ℝ)⌋ + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332687.P18029388117085044406

namespace A332687

/-- `∑[∑{p}[n, floor(atan(#))]+1]` -/
def P18029388117085044406.Spec : Prop :=
  ∀ n, P18029388117085044406.a n = A332687 (n + 1)

end A332687

/-! ## A332687.P14760923438128129082

`∑[1-∑{p}[n, or(#, -1)]]`
-/

namespace A332687.P14760923438128129082
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ p ∈ Nat.primeFactors (f2 n), Int.lor (p : ℤ) (-1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332687.P14760923438128129082

namespace A332687

/-- `∑[1-∑{p}[n, or(#, -1)]]` -/
def P14760923438128129082.Spec : Prop :=
  ∀ n, P14760923438128129082.a n = A332687 (n + 1)

end A332687

/-! ## A332687.P12714932329328275161

`∑[∑{p}[n, ceil(1/#)]+1]`
-/

namespace A332687.P12714932329328275161
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), ⌈1 / (p : ℚ)⌉ + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332687.P12714932329328275161

namespace A332687

/-- `∑[∑{p}[n, ceil(1/#)]+1]` -/
def P12714932329328275161.Spec : Prop :=
  ∀ n, P12714932329328275161.a n = A332687 (n + 1)

end A332687

/-! ## A332687.P60877666815829614

`∑{e}[2*∏{p}[n, #], #]+a(n-1)` with `a(0)=1`
-/

namespace A332687.P60877666815829614
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∏ p ∈ Nat.primeFactors (f2 n), p)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p + a (n - 1)

end

end A332687.P60877666815829614

namespace A332687

/-- `∑{e}[2*∏{p}[n, #], #]+a(n-1)` -/
def P60877666815829614.Spec : Prop :=
  ∀ n, (P60877666815829614.a n : ℤ) = A332687 (n + 1)

end A332687

/-! ## A332687.P16846421633537193961

`∑[∏{e}[∏{p}[n, (#%2)!+1], #+1]]`
-/

namespace A332687.P16846421633537193961
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorial (p % 2) + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332687.P16846421633537193961

namespace A332687

/-- `∑[∏{e}[∏{p}[n, (#%2)!+1], #+1]]` -/
def P16846421633537193961.Spec : Prop :=
  ∀ n, (P16846421633537193961.a n : ℤ) = A332687 (n + 1)

end A332687

/-! ## A332687.P5330224138462405398

`∑[∑{p}[n+1, ((-1)^#)^10]+1]-∑{p}[n+1, ((-1)^#)^10]`
-/

namespace A332687.P5330224138462405398
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), ((-1) ^ p) ^ 10 + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ∑ p ∈ Nat.primeFactors (f3 n), ((-1) ^ p) ^ 10

end

end A332687.P5330224138462405398

namespace A332687

/-- `∑[∑{p}[n+1, ((-1)^#)^10]+1]-∑{p}[n+1, ((-1)^#)^10]` -/
def P5330224138462405398.Spec : Prop :=
  ∀ n, P5330224138462405398.a n = A332687 (n + 1)

end A332687

/-! ## A332687.P18432893224509361724

`∑[A010553(∏{p}[n, #])]`
-/

namespace A332687.P18432893224509361724
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010553 (∏ p ∈ Nat.primeFactors (f2 n), p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332687.P18432893224509361724

namespace A332687

/-- `∑[A010553(∏{p}[n, #])]` -/
def P18432893224509361724.Spec : Prop :=
  ∀ n, P18432893224509361724.a n = A332687 (n + 1)

end A332687

/-! ## A332687.P17631387709375136125

`∑[A073093(∏{p}[n, #])]`
-/

namespace A332687.P17631387709375136125
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073093 (∏ p ∈ Nat.primeFactors (f2 n), p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332687.P17631387709375136125

namespace A332687

/-- `∑[A073093(∏{p}[n, #])]` -/
def P17631387709375136125.Spec : Prop :=
  ∀ n, P17631387709375136125.a n = A332687 (n + 1)

end A332687

/-! ## A332687.P11978671390281983396

`A083399(n)+a(n-1)` with `a(0)=1`
-/

namespace A332687.P11978671390281983396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A083399 n + a (n - 1)

end

end A332687.P11978671390281983396

namespace A332687

/-- `A083399(n)+a(n-1)` -/
def P11978671390281983396.Spec : Prop :=
  ∀ n, P11978671390281983396.a n = A332687 (n + 1)

end A332687

/-! ## A332687.P6320059425521791972

`a(n-1)+1+A001221(n)` with `a(0)=1`
-/

namespace A332687.P6320059425521791972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 1 + A001221 n

end

end A332687.P6320059425521791972

namespace A332687

/-- `a(n-1)+1+A001221(n)` -/
def P6320059425521791972.Spec : Prop :=
  ∀ n, P6320059425521791972.a n = A332687 (n + 1)

end A332687

/-! ## A332687.P7605952287030964349

`∑[A001221(A028310(n))+1]`
-/

namespace A332687.P7605952287030964349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A028310 n).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332687.P7605952287030964349

namespace A332687

/-- `∑[A001221(A028310(n))+1]` -/
def P7605952287030964349.Spec : Prop :=
  ∀ n, P7605952287030964349.a n = A332687 (n + 1)

end A332687

/-! ## A332687.P8256388354936393870

`A092494(n+1)+A062298(n+1)`
-/

namespace A332687.P8256388354936393870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092494 (n + 1) + A062298 (n + 1)

end

end A332687.P8256388354936393870

namespace A332687

/-- `A092494(n+1)+A062298(n+1)` -/
def P8256388354936393870.Spec : Prop :=
  ∀ n, P8256388354936393870.a n = A332687 (n + 1)

end A332687

/-! ## A332687.P15677784017532128215

`A378993(n+1)+A013939(n+1)`
-/

namespace A332687.P15677784017532128215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378993 (n + 1) + A013939 (n + 1)

end

end A332687.P15677784017532128215

namespace A332687

/-- `A378993(n+1)+A013939(n+1)` -/
def P15677784017532128215.Spec : Prop :=
  ∀ n, P15677784017532128215.a n = A332687 (n + 1)

end A332687

/-! ## A332687.P15824960415938103581

`A082767(n+1)-A001221(n+1)`
-/

namespace A332687.P15824960415938103581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082767 (n + 1) - A001221 (n + 1)

end

end A332687.P15824960415938103581

namespace A332687

/-- `A082767(n+1)-A001221(n+1)` -/
def P15824960415938103581.Spec : Prop :=
  ∀ n, P15824960415938103581.a n = A332687 (n + 1)

end A332687

/-! ## A332687.P13006728214695059121

`∑[A001221(A079892(n+1))]-A001221(n+1)`
-/

namespace A332687.P13006728214695059121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A079892 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A001221 (n + 1)

end

end A332687.P13006728214695059121

namespace A332687

/-- `∑[A001221(A079892(n+1))]-A001221(n+1)` -/
def P13006728214695059121.Spec : Prop :=
  ∀ n, P13006728214695059121.a n = A332687 (n + 1)

end A332687

/-! ## A332687.P3473164474714290374

`A005843(n+1)+A355538(n+1)-A083399(n+1)`
-/

namespace A332687.P3473164474714290374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (n + 1) + (A355538 (n + 1) - A083399 (n + 1))

end

end A332687.P3473164474714290374

namespace A332687

/-- `A005843(n+1)+A355538(n+1)-A083399(n+1)` -/
def P3473164474714290374.Spec : Prop :=
  ∀ n, P3473164474714290374.a n = A332687 (n + 1)

end A332687

/-!
# A332688: Reduced division polynomials associated with elliptic curve y^2 = x^3 + 17 and multiples of point (-2, 3).

The programs for A332688, there is no canonical definition to state claims against.
-/

/-! ## A332688.P14393694668536872756

`A069777(A165896(n))-A293049(n)`
-/

namespace A332688.P14393694668536872756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069777 (A165896 n).toNat - A293049 n

end

end A332688.P14393694668536872756

/-! ## A332688.P3116159244961692956

`A322058(A098995(n+1))-A292889(n)`
-/

namespace A332688.P3116159244961692956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322058 (A098995 (n + 1)).toNat - A292889 n

end

end A332688.P3116159244961692956

/-!
# A332689: Number of distinct areas of integer-sided triangles whose area equals n times their perimeter.

The programs for A332689, there is no canonical definition to state claims against.
-/

/-! ## A332689.P1600476513786470231

`A103146(or(A067080(3*(n+1)), A215366(n+1)))`
-/

namespace A332689.P1600476513786470231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103146 (Int.lor (A067080 (3 * (n + 1))) (A215366 (n + 1))).toNat

end

end A332689.P1600476513786470231

/-! ## A332689.P9794149831448629482

`A000040(or(A352917(n+1), A352921(3*(n+1))))`
-/

namespace A332689.P9794149831448629482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (Int.lor (A352917 (n + 1)) (A352921 (3 * (n + 1)))).toNat

end

end A332689.P9794149831448629482

/-!
# A332690: Sum of all numbers in bijective base-9 numeration with digit sum n.

The programs for A332690, there is no canonical definition to state claims against.
-/

/-! ## A332690.P321031499242707967

`floor(5^n/4)*A171181(2^n)`
-/

namespace A332690.P321031499242707967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(5 ^ n : ℚ) / 4⌋ * A171181 (2 ^ n)

end

end A332690.P321031499242707967

/-! ## A332690.P15485918974152984612

`floor(5^n/4)*A074206(3^n)`
-/

namespace A332690.P15485918974152984612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(5 ^ n : ℚ) / 4⌋ * A074206 (3 ^ n)

end

end A332690.P15485918974152984612

/-! ## A332690.P8221593105558249739

`floor(5^n/4)*A081134(round(2^(n-1)+3^(n-1)))`
-/

namespace A332690.P8221593105558249739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(5 ^ n : ℚ) / 4⌋ * A081134 (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ))).toNat

end

end A332690.P8221593105558249739

/-! ## A332690.P4078088717701326044

`2^(n-1)*A003463(A004904(n+1))`
-/

namespace A332690.P4078088717701326044
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A003463 (A004904 (n + 1)).toNat : ℚ)

end

end A332690.P4078088717701326044

/-!
# A332692: a(n) = n! * Laguerre(n, 2*n).

The programs for A332692, there is no canonical definition to state claims against.
-/

/-! ## A332692.P9521038730080483890

`A295381(A062725(n))`
-/

namespace A332692.P9521038730080483890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295381 (A062725 n).toNat

end

end A332692.P9521038730080483890

/-!
# A332693: a(n) = n! * Laguerre(n, 3*n).

The programs for A332693, there is no canonical definition to state claims against.
-/

/-! ## A332693.P12853461336530017300

`A295381(A139276(n))`
-/

namespace A332693.P12853461336530017300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295381 (A139276 n).toNat

end

end A332693.P12853461336530017300

/-!
# A332696: Sum of the proper divisors of n such that d, n/d and n-d are all squarefree.

The programs for A332696, there is no canonical definition to state claims against.
-/

/-! ## A332696.P4084630638372279818

`and(A050473(n+1), A196287(A133406(n+1)))`
-/

namespace A332696.P4084630638372279818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A050473 (n + 1)) (A196287 (A133406 (n + 1)).toNat)

end

end A332696.P4084630638372279818

/-! ## A332696.P16202554158634928228

`and(A220522(A123065(n+1)), A325249(n+1))`
-/

namespace A332696.P16202554158634928228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A220522 (A123065 (n + 1)).toNat) (A325249 (n + 1))

end

end A332696.P16202554158634928228

/-!
# A332697: a(n) = (n^4 + 5*n^3 + 11*n^2 + 7*n)/6.

The programs for A332697, the canonical program `A332697.P6872290223930306869` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332697 has offset 0).

The definition of A332697 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A332697.anchor (n : ℕ) : (A332697 n : ℚ) = (n ^ 4 + 5 * n ^ 3 + 11 * n ^ 2 + 7 * n : ℚ) / 6` in `Proof.A332.A332697`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A332697.P15075755579270101975

`ogf((4x-x^2+x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A332697.P15075755579270101975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, -1, 1] [1, -5, 10, -10, 5, -1] n

end

end A332697.P15075755579270101975

namespace A332697

/-- `ogf((4x-x^2+x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P15075755579270101975.Spec : Prop :=
  ∀ n, P15075755579270101975.a n = A332697 n

end A332697

/-! ## A332697.P9898383746457771733

`(5*n^3+11*n²+7*n+n^4)/6`
-/

namespace A332697.P9898383746457771733
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * n ^ 3 + 11 * n ^ 2 + 7 * n + n ^ 4 : ℚ) / 6

end

end A332697.P9898383746457771733

namespace A332697

/-- `(5*n^3+11*n²+7*n+n^4)/6` -/
def P9898383746457771733.Spec : Prop :=
  ∀ n, P9898383746457771733.a n = (A332697 n : ℚ)

end A332697

/-! ## A332697.P6872290223930306869

`(n^4+5*n^3+11*n²+7*n)/6`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332697

/-- `(n^4+5*n^3+11*n²+7*n)/6` -/
def P6872290223930306869.Spec : Prop :=
  ∀ n, P6872290223930306869.a n = (A332697 n : ℚ)

end A332697

/-! ## A332697.P14747547615548962434

`∑[∑[C(Δ[n²], 2)]+n]`
-/

namespace A332697.P14747547615548962434
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((f3 (n + 1) : ℤ) - (f3 n : ℤ)).toNat 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332697.P14747547615548962434

namespace A332697

/-- `∑[∑[C(Δ[n²], 2)]+n]` -/
def P14747547615548962434.Spec : Prop :=
  ∀ n, (P14747547615548962434.a n : ℤ) = A332697 n

end A332697

/-! ## A332697.P12687814766972390886

`∑[∑[lcm(n, Δ[n²])]+n]`
-/

namespace A332697.P12687814766972390886
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) ((f3 (n + 1) : ℤ) - (f3 n : ℤ))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332697.P12687814766972390886

namespace A332697

/-- `∑[∑[lcm(n, Δ[n²])]+n]` -/
def P12687814766972390886.Spec : Prop :=
  ∀ n, (P12687814766972390886.a n : ℤ) = A332697 n

end A332697

/-! ## A332697.P10157253970755702879

`∑[∑[∑[a(n-1)+4]]]` with `a(0)=0, a(1)=4, a(2)=7`
-/

namespace A332697.P10157253970755702879
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [0, 4, 7] fun n f3 =>
  f3 (n - 1) + 4

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332697.P10157253970755702879

namespace A332697

/-- `∑[∑[∑[a(n-1)+4]]]` -/
def P10157253970755702879.Spec : Prop :=
  ∀ n, (P10157253970755702879.a n : ℤ) = A332697 n

end A332697

/-! ## A332697.P1568656485568803281

`∑[n]+(n+2)*C(n+2, 3)`
-/

namespace A332697.P1568656485568803281
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 2) * Nat.choose (n + 2) 3

end

end A332697.P1568656485568803281

namespace A332697

/-- `∑[n]+(n+2)*C(n+2, 3)` -/
def P1568656485568803281.Spec : Prop :=
  ∀ n, (P1568656485568803281.a n : ℤ) = A332697 n

end A332697

/-! ## A332697.P5391321123255025844

`∑[∑[n*or(1, 2*n)]]+∑[n]`
-/

namespace A332697.P5391321123255025844
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.lor 1 (2 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f3 j

end

end A332697.P5391321123255025844

namespace A332697

/-- `∑[∑[n*or(1, 2*n)]]+∑[n]` -/
def P5391321123255025844.Spec : Prop :=
  ∀ n, (P5391321123255025844.a n : ℤ) = A332697 n

end A332697

/-! ## A332697.P605154970773994097

`∑[∑[n*xor(1, 2*n)]]+∑[n]`
-/

namespace A332697.P605154970773994097
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.xor 1 (2 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f3 j

end

end A332697.P605154970773994097

namespace A332697

/-- `∑[∑[n*xor(1, 2*n)]]+∑[n]` -/
def P605154970773994097.Spec : Prop :=
  ∀ n, (P605154970773994097.a n : ℤ) = A332697 n

end A332697

/-! ## A332697.P38269047266217064

`(C(n+3, 3)+n+2)*(n-1)+n+3`
-/

namespace A332697.P38269047266217064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 3) 3 + (n + 2) : ℤ) * ((n : ℤ) - 1) + (n + 3 : ℤ)

end

end A332697.P38269047266217064

namespace A332697

/-- `(C(n+3, 3)+n+2)*(n-1)+n+3` -/
def P38269047266217064.Spec : Prop :=
  ∀ n, P38269047266217064.a n = A332697 n

end A332697

/-! ## A332697.P8812960391709355911

`A004320(n)+∑[n]`
-/

namespace A332697.P8812960391709355911
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004320 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A332697.P8812960391709355911

namespace A332697

/-- `A004320(n)+∑[n]` -/
def P8812960391709355911.Spec : Prop :=
  ∀ n, P8812960391709355911.a n = A332697 n

end A332697

/-! ## A332697.P6584287250355432010

`∑[A016061(n)+n]`
-/

namespace A332697.P6584287250355432010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016061 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332697.P6584287250355432010

namespace A332697

/-- `∑[A016061(n)+n]` -/
def P6584287250355432010.Spec : Prop :=
  ∀ n, P6584287250355432010.a n = A332697 n

end A332697

/-! ## A332697.P660720300057902592

`∑[A174723(n+1)-1]`
-/

namespace A332697.P660720300057902592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174723 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332697.P660720300057902592

namespace A332697

/-- `∑[A174723(n+1)-1]` -/
def P660720300057902592.Spec : Prop :=
  ∀ n, P660720300057902592.a n = A332697 n

end A332697

/-! ## A332697.P17619753827883145422

`∑[∑[A000217(2*n)]]+∑[n]`
-/

namespace A332697.P17619753827883145422
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ)

end

end A332697.P17619753827883145422

namespace A332697

/-- `∑[∑[A000217(2*n)]]+∑[n]` -/
def P17619753827883145422.Spec : Prop :=
  ∀ n, P17619753827883145422.a n = A332697 n

end A332697

/-! ## A332697.P11651055433355990365

`∑[∑[A014105(n)+1]]-(n+1)`
-/

namespace A332697.P11651055433355990365
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014105 n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n + 1 : ℤ)

end

end A332697.P11651055433355990365

namespace A332697

/-- `∑[∑[A014105(n)+1]]-(n+1)` -/
def P11651055433355990365.Spec : Prop :=
  ∀ n, P11651055433355990365.a n = A332697 n

end A332697

/-! ## A332697.P15996447172796463259

`A071239(n)+A016061(n)`
-/

namespace A332697.P15996447172796463259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071239 n + A016061 n

end

end A332697.P15996447172796463259

namespace A332697

/-- `A071239(n)+A016061(n)` -/
def P15996447172796463259.Spec : Prop :=
  ∀ n, P15996447172796463259.a n = A332697 n

end A332697

/-! ## A332697.P9023982536647131728

`A162148(n)+A008911(n)`
-/

namespace A332697.P9023982536647131728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162148 n + A008911 n

end

end A332697.P9023982536647131728

namespace A332697

/-- `A162148(n)+A008911(n)` -/
def P9023982536647131728.Spec : Prop :=
  ∀ n, P9023982536647131728.a n = A332697 n

end A332697

/-! ## A332697.P1286083225586886095

`A147656(n)+A071244(n)`
-/

namespace A332697.P1286083225586886095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147656 n + A071244 n

end

end A332697.P1286083225586886095

namespace A332697

/-- `A147656(n)+A071244(n)` -/
def P1286083225586886095.Spec : Prop :=
  ∀ n, P1286083225586886095.a n = A332697 n

end A332697

/-! ## A332697.P15365441160870846358

`A255211(n)+A006484(n)`
-/

namespace A332697.P15365441160870846358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255211 n + A006484 n

end

end A332697.P15365441160870846358

namespace A332697

/-- `A255211(n)+A006484(n)` -/
def P15365441160870846358.Spec : Prop :=
  ∀ n, P15365441160870846358.a n = A332697 n

end A332697

/-! ## A332697.P13841590506208026164

`A257055(n)+A162147(n)`
-/

namespace A332697.P13841590506208026164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257055 n + A162147 n

end

end A332697.P13841590506208026164

namespace A332697

/-- `A257055(n)+A162147(n)` -/
def P13841590506208026164.Spec : Prop :=
  ∀ n, P13841590506208026164.a n = A332697 n

end A332697

/-!
# A332698: a(n) = (8*n^3 + 15*n^2 + 13*n)/6.

The programs for A332698, the canonical program `A332698.P15566740099388016085` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332698 has offset 0).

The definition of A332698 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(8*n^3+15*n²+13*n)/6` (program `A332698.P1950770895372549450`, by `A332698.P1950770895372549450.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A332698.P1950770895372549450

`(8*n^3+15*n²+13*n)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A332698.P1950770895372549450
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (8 * n ^ 3 + 15 * n ^ 2 + 13 * n : ℚ) / 6

end

end A332698.P1950770895372549450

namespace A332698

/-- `(8*n^3+15*n²+13*n)/6` -/
def P1950770895372549450.Spec : Prop :=
  ∀ n, P1950770895372549450.a n = (A332698 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P1950770895372549450.correct : P1950770895372549450.Spec := by
  sequence_tactic Tactics.recursion_induction [A332698] [A332698.P1950770895372549450.a, A332698.P15566740099388016085.a] [] {seeds := 4, shifts := [1, 2, 3, 4], recursive := "canonical"}

end A332698

/-! ## A332698.P15566740099388016085

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=6, a(2)=25, a(3)=65`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332698

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P15566740099388016085.Spec : Prop :=
  ∀ n, P15566740099388016085.a n = A332698 n

theorem P15566740099388016085.correct : P15566740099388016085.Spec := by
  intro n
  simp only [A332698]

end A332698

/-! ## A332698.P10257883551502359342

`A331987(n)+n`
-/

namespace A332698.P10257883551502359342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331987 n + (n : ℤ)

end

end A332698.P10257883551502359342

namespace A332698

/-- `A331987(n)+n` -/
def P10257883551502359342.Spec : Prop :=
  ∀ n, P10257883551502359342.a n = A332698 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10257883551502359342.correct : P10257883551502359342.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A332698] [A332698.P10257883551502359342.a, A332698.P15566740099388016085.a] [A331987, A331987.P16427103461757914771.a]

end A332698

/-! ## A332698.P5086382590277513286

`∑[∑[1+record[lcm(4, n)]]]-1`
-/

namespace A332698.P5086382590277513286
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 4 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A332698.P5086382590277513286

namespace A332698

/-- `∑[∑[1+record[lcm(4, n)]]]-1` -/
def P5086382590277513286.Spec : Prop :=
  ∀ n, P5086382590277513286.a n = A332698 n

end A332698

/-! ## A332698.P4956250681960350949

`∑[or(1, 4*n)*n]+n`
-/

namespace A332698.P4956250681960350949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (4 * n) * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A332698.P4956250681960350949

namespace A332698

/-- `∑[or(1, 4*n)*n]+n` -/
def P4956250681960350949.Spec : Prop :=
  ∀ n, (P4956250681960350949.a n : ℤ) = A332698 n

end A332698

/-! ## A332698.P16827202993788501054

`∑[∑[a(n-1)+8]]-1` with `a(0)=1, a(1)=5`
-/

namespace A332698.P16827202993788501054
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f2 =>
  f2 (n - 1) + 8

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A332698.P16827202993788501054

namespace A332698

/-- `∑[∑[a(n-1)+8]]-1` -/
def P16827202993788501054.Spec : Prop :=
  ∀ n, P16827202993788501054.a n = A332698 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16827202993788501054.correct : P16827202993788501054.Spec := by
  sequence_tactic Tactics.keepers_merged [A332698] [A332698.P16827202993788501054.f2, A332698.P16827202993788501054.f1, A332698.P16827202993788501054.a, A332698.P15566740099388016085.a] []

end A332698

/-! ## A332698.P9069231770435875098

`(2*n)²+a(n-1)+n+1` with `a(0)=0`
-/

namespace A332698.P9069231770435875098
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (2 * n) ^ 2 + (a (n - 1) + (n + 1))

end

end A332698.P9069231770435875098

namespace A332698

/-- `(2*n)²+a(n-1)+n+1` -/
def P9069231770435875098.Spec : Prop :=
  ∀ n, (P9069231770435875098.a n : ℤ) = A332698 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9069231770435875098.correct : P9069231770435875098.Spec := by
  sequence_tactic Tactics.keepers_merged [A332698] [A332698.P9069231770435875098.a, A332698.P15566740099388016085.a] []

end A332698

/-! ## A332698.P2610223897738487254

`a(n-1)+(2*n+1)*2*n-(n-1)` with `a(0)=0`
-/

namespace A332698.P2610223897738487254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (((2 * n + 1) * (2 * n) : ℤ) - ((n : ℤ) - 1))

end

end A332698.P2610223897738487254

namespace A332698

/-- `a(n-1)+(2*n+1)*2*n-(n-1)` -/
def P2610223897738487254.Spec : Prop :=
  ∀ n, P2610223897738487254.a n = A332698 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2610223897738487254.correct : P2610223897738487254.Spec := by
  sequence_tactic Tactics.keepers_merged [A332698] [A332698.P2610223897738487254.a, A332698.P15566740099388016085.a] []

end A332698

/-! ## A332698.P3026253925007459282

`floor(A114254(n)/4)`
-/

namespace A332698.P3026253925007459282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A114254 n : ℚ) / 4⌋

end

end A332698.P3026253925007459282

namespace A332698

/-- `floor(A114254(n)/4)` -/
def P3026253925007459282.Spec : Prop :=
  ∀ n, P3026253925007459282.a n = A332698 n

end A332698

/-! ## A332698.P2442686338006405915

`∑[A007742(n)]+n`
-/

namespace A332698.P2442686338006405915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007742 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A332698.P2442686338006405915

namespace A332698

/-- `∑[A007742(n)]+n` -/
def P2442686338006405915.Spec : Prop :=
  ∀ n, P2442686338006405915.a n = A332698 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2442686338006405915.correct : P2442686338006405915.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A332698] [A332698.P2442686338006405915.f1, A332698.P2442686338006405915.a, A332698.P15566740099388016085.a] [A007742, A007742.P14173437786459717136.a]

end A332698

/-! ## A332698.P16082928886639218690

`A050533(n)+∑[n]`
-/

namespace A332698.P16082928886639218690
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050533 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A332698.P16082928886639218690

namespace A332698

/-- `A050533(n)+∑[n]` -/
def P16082928886639218690.Spec : Prop :=
  ∀ n, P16082928886639218690.a n = A332698 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16082928886639218690.correct : P16082928886639218690.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A332698] [A332698.P16082928886639218690.f1, A332698.P16082928886639218690.a, A332698.P15566740099388016085.a] [A050533, A050533.P9050323563996792105.a]

end A332698

/-! ## A332698.P12512163844669386058

`∑[A033954(n)]-n²`
-/

namespace A332698.P12512163844669386058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033954 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n ^ 2 : ℤ)

end

end A332698.P12512163844669386058

namespace A332698

/-- `∑[A033954(n)]-n²` -/
def P12512163844669386058.Spec : Prop :=
  ∀ n, P12512163844669386058.a n = A332698 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12512163844669386058.correct : P12512163844669386058.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A332698] [A332698.P12512163844669386058.f1, A332698.P12512163844669386058.a, A332698.P15566740099388016085.a] [A033954, A033954.P6740312584908585872.a]

end A332698

/-! ## A332698.P14809525498254242735

`∑[A054567(n+1)]-1`
-/

namespace A332698.P14809525498254242735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054567 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A332698.P14809525498254242735

namespace A332698

/-- `∑[A054567(n+1)]-1` -/
def P14809525498254242735.Spec : Prop :=
  ∀ n, P14809525498254242735.a n = A332698 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14809525498254242735.correct : P14809525498254242735.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A332698] [A332698.P14809525498254242735.f1, A332698.P14809525498254242735.a, A332698.P15566740099388016085.a] [A054567, A054567.P492713919854177401.a]

end A332698

/-! ## A332698.P8043971498472526532

`∑[A005899(n)-1+n]`
-/

namespace A332698.P8043971498472526532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005899 n - 1 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332698.P8043971498472526532

namespace A332698

/-- `∑[A005899(n)-1+n]` -/
def P8043971498472526532.Spec : Prop :=
  ∀ n, P8043971498472526532.a n = A332698 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8043971498472526532.correct : P8043971498472526532.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A332698] [A332698.P8043971498472526532.f1, A332698.P8043971498472526532.a, A332698.P15566740099388016085.a] [A005899, A005899.P4162979677913820766.a]

end A332698

/-! ## A332698.P11343064154361424424

`A200431(n+1)/4+n`
-/

namespace A332698.P11343064154361424424
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A200431 (n + 1) : ℚ) / 4 + (n : ℚ)

end

end A332698.P11343064154361424424

namespace A332698

/-- `A200431(n+1)/4+n` -/
def P11343064154361424424.Spec : Prop :=
  ∀ n, P11343064154361424424.a n = (A332698 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11343064154361424424.correct : P11343064154361424424.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A332698] [A332698.P11343064154361424424.a, A332698.P15566740099388016085.a] [A200431, A200431.P14270568669769682680.a]

end A332698

/-! ## A332698.P2501060232334757694

`∑[∑[A086570(n)+1]-2]`
-/

namespace A332698.P2501060232334757694
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086570 n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332698.P2501060232334757694

namespace A332698

/-- `∑[∑[A086570(n)+1]-2]` -/
def P2501060232334757694.Spec : Prop :=
  ∀ n, P2501060232334757694.a n = A332698 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2501060232334757694.correct : P2501060232334757694.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A332698] [A332698.P2501060232334757694.f2, A332698.P2501060232334757694.f1, A332698.P2501060232334757694.a, A332698.P15566740099388016085.a] [A086570, A086570.P15483017018617119698.a]

end A332698

/-! ## A332698.P1811332814053545560

`∑[xor(1, A004277(n)²)+n]`
-/

namespace A332698.P1811332814053545560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A004277 n ^ 2) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332698.P1811332814053545560

namespace A332698

/-- `∑[xor(1, A004277(n)²)+n]` -/
def P1811332814053545560.Spec : Prop :=
  ∀ n, P1811332814053545560.a n = A332698 n

end A332698

/-! ## A332698.P2990774451033384283

`A177342(n+1)-∑[n+1]`
-/

namespace A332698.P2990774451033384283
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177342 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A332698.P2990774451033384283

namespace A332698

/-- `A177342(n+1)-∑[n+1]` -/
def P2990774451033384283.Spec : Prop :=
  ∀ n, P2990774451033384283.a n = A332698 n

end A332698

/-! ## A332698.P11436805249125107337

`∑[A296363(n+1)/(n+2)]`
-/

namespace A332698.P11436805249125107337
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A296363 (n + 1) : ℚ) / (n + 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332698.P11436805249125107337

namespace A332698

/-- `∑[A296363(n+1)/(n+2)]` -/
def P11436805249125107337.Spec : Prop :=
  ∀ n, P11436805249125107337.a n = (A332698 n : ℚ)

end A332698

/-! ## A332698.P9136162277790662018

`A002492(n)+A000096(n)`
-/

namespace A332698.P9136162277790662018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002492 n + A000096 n

end

end A332698.P9136162277790662018

namespace A332698

/-- `A002492(n)+A000096(n)` -/
def P9136162277790662018.Spec : Prop :=
  ∀ n, P9136162277790662018.a n = A332698 n

end A332698

/-!
# A332699: First row of A332662, also main diagonal of A332667.

The programs for A332699, there is no canonical definition to state claims against.
-/

/-! ## A332699.P17633868620457607260

`∑[gcd(1+n, T(n,k-1))]` with `a(0)=0`
-/

namespace A332699.P17633868620457607260
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  Nat.gcd (1 + n) (SequenceMachineLib.triLeft f1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332699.P17633868620457607260

/-! ## A332699.P39975629245992027

`C(fp[C(n, 2)], 3)+n`
-/

namespace A332699.P39975629245992027
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun j => n < f1 j) 0) 3 + n

end

end A332699.P39975629245992027

/-! ## A332699.P3775845664585607122

`n+∑[n*char[∑[n]]]`
-/

namespace A332699.P3775845664585607122
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (if ∃ j, f2 j = n then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332699.P3775845664585607122

/-! ## A332699.P6691275893800566349

`∑[ceil(sqrt(∑[2*n]))^ceil(char[∑[n]]*acot(n))]`
-/

namespace A332699.P6691275893800566349
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌈Real.sqrt ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℝ)⌉ : ℚ) ^ (⌈((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℝ) * SequenceMachineLib.acot (n : ℝ)⌉ : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332699.P6691275893800566349

/-! ## A332699.P4086559798915934759

`∑[C(ceil(sqrt(∑[2*n])), ceil(char[∑[n]]*acot(n)))]`
-/

namespace A332699.P4086559798915934759
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ⌈Real.sqrt ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℝ)⌉.toNat ⌈((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℝ) * SequenceMachineLib.acot (n : ℝ)⌉.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A332699.P4086559798915934759

/-! ## A332699.P5202729108851017258

`(C(comp[∑[n]]-n, 3)+n)%(2*n+1)²`
-/

namespace A332699.P5202729108851017258
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 3 + n) % (2 * n + 1) ^ 2

end

end A332699.P5202729108851017258

/-! ## A332699.P3444374865159514146

`fo[A332663(n)]`
-/

namespace A332699.P3444374865159514146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332663 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A332699.P3444374865159514146

/-! ## A332699.P17328749413880716405

`eq[0, A056559(n)]`
-/

namespace A332699.P17328749413880716405
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056559 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A332699.P17328749413880716405

/-! ## A332699.P542436273614562998

`fp[A124171(n+1)]`
-/

namespace A332699.P542436273614562998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124171 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A332699.P542436273614562998

/-! ## A332699.P536583962170137386

`fo[A332662(2*n)]`
-/

namespace A332699.P536583962170137386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332662 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A332699.P536583962170137386

