import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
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
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C047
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
import Seq.B001.C013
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
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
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
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A220400: Number of ways to write n as sum of at least 2 consecutive odd positive integers.

The programs for A220400, the canonical program `A220400.P6456087209133966610` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220400 has offset 0).

The definition of A220400 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A220400.P7676129663684225907

`A004526(abs(A325939(A028310(n))))`
-/

namespace A220400.P7676129663684225907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 |A325939 (A028310 n).toNat|.toNat

end

end A220400.P7676129663684225907

namespace A220400

/-- `A004526(abs(A325939(A028310(n))))` -/
def P7676129663684225907.Spec : Prop :=
  ∀ n, P7676129663684225907.a n = A220400 n

end A220400

/-! ## A220400.P6456087209133966610

`A110654(abs(A335021(A028310(n))))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A220400

/-- `A110654(abs(A335021(A028310(n))))` -/
def P6456087209133966610.Spec : Prop :=
  ∀ n, P6456087209133966610.a n = A220400 n

theorem P6456087209133966610.correct : P6456087209133966610.Spec := by
  intro n
  simp only [A220400]

end A220400

/-! ## A220400.P9090648704657558550

`A034178(A028310(n))-A135528(n+1)`
-/

namespace A220400.P9090648704657558550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034178 (A028310 n).toNat - A135528 (n + 1)

end

end A220400.P9090648704657558550

namespace A220400

/-- `A034178(A028310(n))-A135528(n+1)` -/
def P9090648704657558550.Spec : Prop :=
  ∀ n, P9090648704657558550.a n = A220400 n

end A220400

/-! ## A220400.P227502373690204047

`A028310(A277692(n+1))-A065033(A032741(n))`
-/

namespace A220400.P227502373690204047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A277692 (n + 1)).toNat - A065033 (A032741 n).toNat

end

end A220400.P227502373690204047

namespace A220400

/-- `A028310(A277692(n+1))-A065033(A032741(n))` -/
def P227502373690204047.Spec : Prop :=
  ∀ n, P227502373690204047.a n = A220400 n

end A220400

/-! ## A220400.P12434173412170173504

`A230263(A008574(n))-char[A004273(n)]`
-/

namespace A220400.P12434173412170173504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230263 (A008574 n).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A220400.P12434173412170173504

namespace A220400

/-- `A230263(A008574(n))-char[A004273(n)]` -/
def P12434173412170173504.Spec : Prop :=
  ∀ n, P12434173412170173504.a n = A220400 n

end A220400

/-! ## A220400.P17024049370278878622

`A230263(A008574(n))-A135528(n+1)`
-/

namespace A220400.P17024049370278878622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230263 (A008574 n).toNat - A135528 (n + 1)

end

end A220400.P17024049370278878622

namespace A220400

/-- `A230263(A008574(n))-A135528(n+1)` -/
def P17024049370278878622.Spec : Prop :=
  ∀ n, P17024049370278878622.a n = A220400 n

end A220400

/-! ## A220400.P17353086786929452809

`A230263(A008574(n))-char[n*A000035(n)]`
-/

namespace A220400.P17353086786929452809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000035 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230263 (A008574 n).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A220400.P17353086786929452809

namespace A220400

/-- `A230263(A008574(n))-char[n*A000035(n)]` -/
def P17353086786929452809.Spec : Prop :=
  ∀ n, P17353086786929452809.a n = A220400 n

end A220400

/-!
# A220401: The 1996-2002 list of EIA Standard Resistor values, multiplied by 10, arranged in increasing order with duplicates removed.

The programs for A220401, there is no canonical definition to state claims against.
-/

/-! ## A220401.P8100438893707796938

`A140102(n)+A061890(A061906(n))`
-/

namespace A220401.P8100438893707796938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140102 n + A061890 (A061906 n).toNat

end

end A220401.P8100438893707796938

/-! ## A220401.P2992462682906598017

`A140102(n)+A061890(A061827(n+1))`
-/

namespace A220401.P2992462682906598017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140102 n + A061890 (A061827 (n + 1)).toNat

end

end A220401.P2992462682906598017

/-! ## A220401.P3537595600032207649

`eq[46, A235382(A004444(n))]`
-/

namespace A220401.P3537595600032207649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  46

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235382 (A004444 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A220401.P3537595600032207649

/-! ## A220401.P18035446840112516058

`A070939(A007443(n+1))+98`
-/

namespace A220401.P18035446840112516058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A007443 (n + 1)).toNat + 98

end

end A220401.P18035446840112516058

/-! ## A220401.P5734882213369487505

`A070940(A002203(n+1))+99`
-/

namespace A220401.P5734882213369487505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070940 (A002203 (n + 1)).toNat + 99

end

end A220401.P5734882213369487505

/-!
# A220402: Bases with a record -- new or tie -- smallest 'stem value' for which a prime by concatenation of decrements exists.

The programs for A220402, there is no canonical definition to state claims against.
-/

/-! ## A220402.P10306983297741563687

`∑[dr(A338224(A253439(n+1)))]`
-/

namespace A220402.P10306983297741563687
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A338224 (A253439 (n + 1)).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220402.P10306983297741563687

/-! ## A220402.P10957061172934518933

`∑[dr(A332584(2^(comp[∑[n]]-n)))]`
-/

namespace A220402.P10957061172934518933
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A332584 (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - (n : ℤ) : ℤ))).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220402.P10957061172934518933

/-! ## A220402.P16888452176090813650

`∑[A004566(A131507(n)!)]`
-/

namespace A220402.P16888452176090813650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004566 (Nat.factorial (A131507 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220402.P16888452176090813650

/-! ## A220402.P1794968179457966535

`∑[dr(A119873(A098355(n)))]`
-/

namespace A220402.P1794968179457966535
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A119873 (A098355 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220402.P1794968179457966535

/-! ## A220402.P16140642451928582308

`∑[A194980(A263337(n+1))]`
-/

namespace A220402.P16140642451928582308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194980 (A263337 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220402.P16140642451928582308

/-!
# A220403: Equals two maps: number of nX3 binary arrays indicating the locations of corresponding elements equal to exactly two of their horizontal, diagonal and antidiagonal neighbors in a random 0..1 nX3 array.

The programs for A220403, there is no canonical definition to state claims against.
-/

/-! ## A220403.P17360063764067071074

`A220406(∑[n+3]+1)`
-/

namespace A220403.P17360063764067071074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220406 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A220403.P17360063764067071074

/-!
# A220404: Equals two maps: number of nX4 binary arrays indicating the locations of corresponding elements equal to exactly two of their horizontal, diagonal and antidiagonal neighbors in a random 0..1 nX4 array.

The programs for A220404, there is no canonical definition to state claims against.
-/

/-! ## A220404.P9717059763028204256

`A220406(Δ[n²]+∑[n+2]+4)`
-/

namespace A220404.P9717059763028204256
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220406 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + ((∑ j ∈ Finset.range (n + 1), f2 j + 4 : ℕ) : ℤ)).toNat

end

end A220404.P9717059763028204256

/-!
# A220405: Equals two maps: number of n X 5 binary arrays indicating the locations of corresponding elements equal to exactly two of their horizontal, diagonal and antidiagonal neighbors in a random 0..1 n X 5 array.

The programs for A220405, there is no canonical definition to state claims against.
-/

/-! ## A220405.P7013152708241410657

`A220406(∑[n+5]+6)`
-/

namespace A220405.P7013152708241410657
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220406 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A220405.P7013152708241410657

/-!
# A220407: Equals two maps: number of 2 X n binary arrays indicating the locations of corresponding elements equal to exactly two of their horizontal, diagonal and antidiagonal neighbors in a random 0..1 2 X n array.

The programs for A220407, the canonical program `A220407.P6038951387396702128` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220407 has offset 1).

The definition of A220407 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 326 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A220407.P6038951387396702128

`ogf((1+4x-2x^2-22x^3-3x^4+54x^5-2x^6-64x^7+20x^8+32x^9-16x^10)/(1-2x-7x^2+14x^3+19x^4-38x^5-25x^6+50x^7+16x^8-32x^9-4x^10+8x^11))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220407

/-- `ogf((1+4x-2x^2-22x^3-3x^4+54x^5-2x^6-64x^7+20x^8+32x^9-16x^10)/(1-2x-7x^2+14x^3+19x^4-38x^5-25x^6+50x^7+16x^8-32x^9-4x^10+8x^11))` -/
def P6038951387396702128.Spec : Prop :=
  ∀ n, P6038951387396702128.a n = A220407 (n + 1)

theorem P6038951387396702128.correct : P6038951387396702128.Spec := by
  intro n
  simp only [A220407, Nat.add_sub_cancel]

end A220407

/-! ## A220407.P11315716869231523717

`A220406(2+∑[1+n])`
-/

namespace A220407.P11315716869231523717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220406 (2 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A220407.P11315716869231523717

namespace A220407

/-- `A220406(2+∑[1+n])` -/
def P11315716869231523717.Spec : Prop :=
  ∀ n, P11315716869231523717.a n = A220407 (n + 1)

end A220407

/-! ## A220407.P1144588613178402204

`record[A010054(n)*A220406(n+2)]`
-/

namespace A220407.P1144588613178402204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A220406 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220407.P1144588613178402204

namespace A220407

/-- `record[A010054(n)*A220406(n+2)]` -/
def P1144588613178402204.Spec : Prop :=
  ∀ n, P1144588613178402204.a n = A220407 (n + 1)

end A220407

/-! ## A220407.P15116595311712446129

`record[A220406(n+1)/A156366(n)]`
-/

namespace A220407.P15116595311712446129
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220406 (n + 1) : ℚ) / (A156366 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220407.P15116595311712446129

namespace A220407

/-- `record[A220406(n+1)/A156366(n)]` -/
def P15116595311712446129.Spec : Prop :=
  ∀ n, P15116595311712446129.a n = (A220407 (n + 1) : ℚ)

end A220407

/-! ## A220407.P496890614543675106

`record[gcd(A097230(n), A220406(n+1))]`
-/

namespace A220407.P496890614543675106
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A097230 n) (A220406 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220407.P496890614543675106

namespace A220407

/-- `record[gcd(A097230(n), A220406(n+1))]` -/
def P496890614543675106.Spec : Prop :=
  ∀ n, (P496890614543675106.a n : ℤ) = A220407 (n + 1)

end A220407

/-!
# A220408: Equals two maps: number of 3Xn binary arrays indicating the locations of corresponding elements equal to exactly two of their horizontal, diagonal and antidiagonal neighbors in a random 0..1 3Xn array.

The programs for A220408, there is no canonical definition to state claims against.
-/

/-! ## A220408.P476034044811517555

`A220406(∑[n+2]+4)`
-/

namespace A220408.P476034044811517555
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220406 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A220408.P476034044811517555

/-! ## A220408.P12112641975037007536

`record[gcd(A173018(n), A220406(n+4))]`
-/

namespace A220408.P12112641975037007536
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A173018 n) (A220406 (n + 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220408.P12112641975037007536

/-!
# A220409: Equals two maps: number of 4Xn binary arrays indicating the locations of corresponding elements equal to exactly two of their horizontal, diagonal and antidiagonal neighbors in a random 0..1 4Xn array.

The programs for A220409, there is no canonical definition to state claims against.
-/

/-! ## A220409.P17036909543491512589

`A220406(∑[n+3]+7)`
-/

namespace A220409.P17036909543491512589
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220406 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A220409.P17036909543491512589

/-!
# A220410: Equals two maps: number of 5Xn binary arrays indicating the locations of corresponding elements equal to exactly two of their horizontal, diagonal and antidiagonal neighbors in a random 0..1 5Xn array.

The programs for A220410, there is no canonical definition to state claims against.
-/

/-! ## A220410.P10471405140044357320

`A220406(A167499(n+3))`
-/

namespace A220410.P10471405140044357320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220406 (A167499 (n + 3)).toNat

end

end A220410.P10471405140044357320

/-!
# A220411: The denominators of J. L. Fields generalized Bernoulli polynomials.

The programs for A220411, there is no canonical definition to state claims against.
-/

/-! ## A220411.P18115475571226589308

`A122803(n)*A260326(n)`
-/

namespace A220411.P18115475571226589308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122803 n * A260326 n

end

end A220411.P18115475571226589308

/-! ## A220411.P2263024258231246297

`Δ[A084247(n)]*A260326(n)`
-/

namespace A220411.P2263024258231246297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084247 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A260326 n

end

end A220411.P2263024258231246297

/-! ## A220411.P14745763029946232006

`A122803(n)*A290030(2*n)`
-/

namespace A220411.P14745763029946232006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122803 n * A290030 (2 * n)

end

end A220411.P14745763029946232006

/-! ## A220411.P15013885254384555453

`A001898(2*n)/A122803(n)`
-/

namespace A220411.P15013885254384555453
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001898 (2 * n) : ℚ) / (A122803 n : ℚ)

end

end A220411.P15013885254384555453

/-! ## A220411.P12176523647777290647

`A001898(2*n)/A123876(∑[n])`
-/

namespace A220411.P12176523647777290647
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001898 (2 * n) : ℚ) / (A123876 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ)

end

end A220411.P12176523647777290647

/-!
# A220412: Triangle read by rows, the coefficients of J. L. Fields generalized Bernoulli polynomials.

The programs for A220412, there is no canonical definition to state claims against.
-/

/-! ## A220412.P6280936750515243558

`abs(A260327(n)/A130321(n))`
-/

namespace A220412.P6280936750515243558
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A260327 n : ℚ) / (A130321 n : ℚ)|

end

end A220412.P6280936750515243558

/-! ## A220412.P14478764506497479471

`gcd(A000038(n), A260327(n))/A130321(n)`
-/

namespace A220412.P14478764506497479471
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A000038 n) (A260327 n) : ℚ) / (A130321 n : ℚ)

end

end A220412.P14478764506497479471

/-! ## A220412.P7062885302827806415

`lcm(A033999(n), A260327(n))/A130321(n)`
-/

namespace A220412.P7062885302827806415
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A033999 n) (A260327 n) : ℚ) / (A130321 n : ℚ)

end

end A220412.P7062885302827806415

/-!
# A220413: Number of ways to write n=x+y (x>=0, y>=0) with x^3+2*y^3 prime.

The programs for A220413, there is no canonical definition to state claims against.
-/

/-! ## A220413.P18334464930839975189

`A001221(A227036(n)+A056051(n+2))`
-/

namespace A220413.P18334464930839975189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A227036 n + A056051 (n + 2)).toNat

end

end A220413.P18334464930839975189

/-! ## A220413.P843532726708223337

`A026465(A108700(n+1))+A004216(n+1)`
-/

namespace A220413.P843532726708223337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026465 (A108700 (n + 1)).toNat + A004216 (n + 1)

end

end A220413.P843532726708223337

/-! ## A220413.P4000566823964213711

`A135661(n+1)+A026465(A108700(n+1))`
-/

namespace A220413.P4000566823964213711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135661 (n + 1) + A026465 (A108700 (n + 1)).toNat

end

end A220413.P4000566823964213711

/-! ## A220413.P12371882161249492067

`A033264(A096506(n+1)+A001511(n+1))`
-/

namespace A220413.P12371882161249492067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033264 (A096506 (n + 1) + A001511 (n + 1)).toNat

end

end A220413.P12371882161249492067

/-!
# A220414: a(n) = 6*a(n-1) - a(n-2), with a(1) = 13, a(2) = 73.

The programs for A220414, the canonical program `A220414.P6552749068946706164` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220414 has offset 1).

The definition of A220414 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*a(n-1)-a(n-2)` (program `A220414.P6552749068946706164`, by `A220414.P6552749068946706164.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A220414.P17781133199832934657

`ogf((13-5x)/(1-6x+x^2))`
-/

namespace A220414.P17781133199832934657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [13, -5] [1, -6, 1] n

end

end A220414.P17781133199832934657

namespace A220414

/-- `ogf((13-5x)/(1-6x+x^2))` -/
def P17781133199832934657.Spec : Prop :=
  ∀ n, P17781133199832934657.a n = A220414 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17781133199832934657.correct : P17781133199832934657.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A220414, Nat.add_sub_cancel, A220414.P17781133199832934657.a, A220414.P6552749068946706164.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A220414

/-! ## A220414.P6552749068946706164

`6*a(n-1)-a(n-2)` with `a(0)=13, a(1)=73`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220414

/-- `6*a(n-1)-a(n-2)` -/
def P6552749068946706164.Spec : Prop :=
  ∀ n, P6552749068946706164.a n = A220414 (n + 1)

theorem P6552749068946706164.correct : P6552749068946706164.Spec := by
  intro n
  simp only [A220414, Nat.add_sub_cancel]

end A220414

/-! ## A220414.P4339908573269926118

`A060569(2*n+1)`
-/

namespace A220414.P4339908573269926118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060569 (2 * n + 1)

end

end A220414.P4339908573269926118

namespace A220414

/-- `A060569(2*n+1)` -/
def P4339908573269926118.Spec : Prop :=
  ∀ n, P4339908573269926118.a n = A220414 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4339908573269926118.correct : P4339908573269926118.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220414] [A220414.P4339908573269926118.a, A220414.P6552749068946706164.a] [A060569, A060569.P13296775485247044272.a]

end A220414

/-! ## A220414.P17128905954407966257

`A078343(n+1)²+A078343(n+2)²`
-/

namespace A220414.P17128905954407966257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078343 (n + 1) ^ 2 + A078343 (n + 2) ^ 2

end

end A220414.P17128905954407966257

namespace A220414

/-- `A078343(n+1)²+A078343(n+2)²` -/
def P17128905954407966257.Spec : Prop :=
  ∀ n, P17128905954407966257.a n = A220414 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17128905954407966257.correct : P17128905954407966257.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220414] [A220414.P17128905954407966257.a, A220414.P6552749068946706164.a] [A078343, A078343.P1646667795740139049.a]

end A220414

/-! ## A220414.P14606840626247123952

`record[lcm(6, a(n-1))-a(n-2)]` with `a(0)=13, a(1)=5, a(2)=13`
-/

namespace A220414.P14606840626247123952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [13, 5, 13] fun n f1 =>
  (Int.lcm 6 (f1 (n - 1)) : ℤ) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220414.P14606840626247123952

namespace A220414

/-- `record[lcm(6, a(n-1))-a(n-2)]` -/
def P14606840626247123952.Spec : Prop :=
  ∀ n, P14606840626247123952.a n = A220414 (n + 1)

end A220414

/-! ## A220414.P13532413415053636425

`Δ[A275794(n)]`
-/

namespace A220414.P13532413415053636425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275794 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220414.P13532413415053636425

namespace A220414

/-- `Δ[A275794(n)]` -/
def P13532413415053636425.Spec : Prop :=
  ∀ n, P13532413415053636425.a n = A220414 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13532413415053636425.correct : P13532413415053636425.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220414] [A220414.P13532413415053636425.f1, A220414.P13532413415053636425.a, A220414.P6552749068946706164.a] [A275794, A275794.P3495013120308704863.a]

end A220414

/-! ## A220414.P16431514497081126447

`A076294(3*n+2)`
-/

namespace A220414.P16431514497081126447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076294 (3 * n + 2)

end

end A220414.P16431514497081126447

namespace A220414

/-- `A076294(3*n+2)` -/
def P16431514497081126447.Spec : Prop :=
  ∀ n, P16431514497081126447.a n = A220414 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16431514497081126447.correct : P16431514497081126447.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220414] [A220414.P16431514497081126447.a, A220414.P6552749068946706164.a] [A076294, A076294.P5106934118800415370.a]

end A220414

/-! ## A220414.P14521112649416936257

`Δ[A276600(3*n+2)]`
-/

namespace A220414.P14521112649416936257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276600 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220414.P14521112649416936257

namespace A220414

/-- `Δ[A276600(3*n+2)]` -/
def P14521112649416936257.Spec : Prop :=
  ∀ n, P14521112649416936257.a n = A220414 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14521112649416936257.correct : P14521112649416936257.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220414] [A220414.P14521112649416936257.f1, A220414.P14521112649416936257.a, A220414.P6552749068946706164.a] [A276600, A276600.P11426879886233691196.a]

end A220414

/-! ## A220414.P792534090668403714

`A001653(n+1)+Δ[floor((sqrt(2)+1)^(2*n+1))]`
-/

namespace A220414.P792534090668403714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Real.sqrt (2 : ℝ) + 1) ^ (2 * n + 1)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001653 (n + 1) + (f1 (n + 1) - f1 n)

end

end A220414.P792534090668403714

namespace A220414

/-- `A001653(n+1)+Δ[floor((sqrt(2)+1)^(2*n+1))]` -/
def P792534090668403714.Spec : Prop :=
  ∀ n, P792534090668403714.a n = A220414 (n + 1)

end A220414

/-! ## A220414.P13933466735894718717

`Δ[A054488(n)+A002315(n)]`
-/

namespace A220414.P13933466735894718717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054488 n + A002315 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220414.P13933466735894718717

namespace A220414

/-- `Δ[A054488(n)+A002315(n)]` -/
def P13933466735894718717.Spec : Prop :=
  ∀ n, P13933466735894718717.a n = A220414 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13933466735894718717.correct : P13933466735894718717.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220414] [A220414.P13933466735894718717.f1, A220414.P13933466735894718717.a, A220414.P6552749068946706164.a] [A002315, A002315.P5084403563182278193.a, A054488, A054488.P18292712458476479814.a]

end A220414

/-! ## A220414.P7514740299784521955

`Δ[A077413(n)+A001542(n)]`
-/

namespace A220414.P7514740299784521955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077413 n + A001542 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220414.P7514740299784521955

namespace A220414

/-- `Δ[A077413(n)+A001542(n)]` -/
def P7514740299784521955.Spec : Prop :=
  ∀ n, P7514740299784521955.a n = A220414 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7514740299784521955.correct : P7514740299784521955.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220414] [A220414.P7514740299784521955.f1, A220414.P7514740299784521955.a, A220414.P6552749068946706164.a] [A001542, A001542.P12377176778292333708.a, A077413, A077413.P4178834392395573588.a]

end A220414

/-! ## A220414.P6743411935558296511

`Δ[A054490(n)+A038723(n)]`
-/

namespace A220414.P6743411935558296511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054490 n + A038723 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220414.P6743411935558296511

namespace A220414

/-- `Δ[A054490(n)+A038723(n)]` -/
def P6743411935558296511.Spec : Prop :=
  ∀ n, P6743411935558296511.a n = A220414 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6743411935558296511.correct : P6743411935558296511.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220414] [A220414.P6743411935558296511.f1, A220414.P6743411935558296511.a, A220414.P6552749068946706164.a] [A038723, A038723.P8027908001074795467.a, A054490, A054490.P9234763241834996385.a]

end A220414

/-! ## A220414.P16254896787438418606

`Δ[A182190(n)+A054489(n)]`
-/

namespace A220414.P16254896787438418606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182190 n + A054489 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220414.P16254896787438418606

namespace A220414

/-- `Δ[A182190(n)+A054489(n)]` -/
def P16254896787438418606.Spec : Prop :=
  ∀ n, P16254896787438418606.a n = A220414 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16254896787438418606.correct : P16254896787438418606.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220414] [A220414.P16254896787438418606.f1, A220414.P16254896787438418606.a, A220414.P6552749068946706164.a] [A054489, A054489.P2303737746325980003.a, A182190, A182190.P11013254931516319799.a]

end A220414

/-! ## A220414.P7356158736555478351

`Δ[A182189(n)+A077413(n)]`
-/

namespace A220414.P7356158736555478351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182189 n + A077413 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220414.P7356158736555478351

namespace A220414

/-- `Δ[A182189(n)+A077413(n)]` -/
def P7356158736555478351.Spec : Prop :=
  ∀ n, P7356158736555478351.a n = A220414 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7356158736555478351.correct : P7356158736555478351.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220414] [A220414.P7356158736555478351.f1, A220414.P7356158736555478351.a, A220414.P6552749068946706164.a] [A077413, A077413.P4178834392395573588.a, A182189, A182189.P11996278113594985545.a]

end A220414

/-! ## A220414.P1892202156278749680

`A266507(n)+A054490(n+1)`
-/

namespace A220414.P1892202156278749680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266507 n + A054490 (n + 1)

end

end A220414.P1892202156278749680

namespace A220414

/-- `A266507(n)+A054490(n+1)` -/
def P1892202156278749680.Spec : Prop :=
  ∀ n, P1892202156278749680.a n = A220414 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1892202156278749680.correct : P1892202156278749680.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220414] [A220414.P1892202156278749680.a, A220414.P6552749068946706164.a] [A054490, A054490.P9234763241834996385.a, A266507, A266507.P1562368809323703233.a]

end A220414

/-! ## A220414.P12657115542221676448

`A266507(n+1)+A101386(n)`
-/

namespace A220414.P12657115542221676448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266507 (n + 1) + A101386 n

end

end A220414.P12657115542221676448

namespace A220414

/-- `A266507(n+1)+A101386(n)` -/
def P12657115542221676448.Spec : Prop :=
  ∀ n, P12657115542221676448.a n = A220414 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12657115542221676448.correct : P12657115542221676448.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220414] [A220414.P12657115542221676448.a, A220414.P6552749068946706164.a] [A101386, A101386.P15589218914966303647.a, A266507, A266507.P1562368809323703233.a]

end A220414

/-! ## A220414.P4381735671496348539

`A001542(n+2)+A001541(n)`
-/

namespace A220414.P4381735671496348539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001542 (n + 2) + A001541 n

end

end A220414.P4381735671496348539

namespace A220414

/-- `A001542(n+2)+A001541(n)` -/
def P4381735671496348539.Spec : Prop :=
  ∀ n, P4381735671496348539.a n = A220414 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4381735671496348539.correct : P4381735671496348539.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220414] [A220414.P4381735671496348539.a, A220414.P6552749068946706164.a] [A001541, A001541.P3730671586373433410.a, A001542, A001542.P12377176778292333708.a]

end A220414

/-! ## A220414.P10744077367897913591

`A038762(n+1)-A001542(n)`
-/

namespace A220414.P10744077367897913591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038762 (n + 1) - A001542 n

end

end A220414.P10744077367897913591

namespace A220414

/-- `A038762(n+1)-A001542(n)` -/
def P10744077367897913591.Spec : Prop :=
  ∀ n, P10744077367897913591.a n = A220414 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10744077367897913591.correct : P10744077367897913591.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220414] [A220414.P10744077367897913591.a, A220414.P6552749068946706164.a] [A001542, A001542.P12377176778292333708.a, A038762, A038762.P13220051109249100831.a]

end A220414

/-! ## A220414.P4265238578570225904

`A275794(n+1)-A275794(n)`
-/

namespace A220414.P4265238578570225904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275794 (n + 1) - A275794 n

end

end A220414.P4265238578570225904

namespace A220414

/-- `A275794(n+1)-A275794(n)` -/
def P4265238578570225904.Spec : Prop :=
  ∀ n, P4265238578570225904.a n = A220414 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4265238578570225904.correct : P4265238578570225904.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220414] [A220414.P4265238578570225904.a, A220414.P6552749068946706164.a] [A275794, A275794.P3495013120308704863.a]

end A220414

/-! ## A220414.P7142886429410272749

`A077444(n+2)-A038761(n)`
-/

namespace A220414.P7142886429410272749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077444 (n + 2) - A038761 n

end

end A220414.P7142886429410272749

namespace A220414

/-- `A077444(n+2)-A038761(n)` -/
def P7142886429410272749.Spec : Prop :=
  ∀ n, P7142886429410272749.a n = A220414 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7142886429410272749.correct : P7142886429410272749.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220414] [A220414.P7142886429410272749.a, A220414.P6552749068946706164.a] [A038761, A038761.P8696052964661000947.a, A077444, A077444.P16963848625483484455.a]

end A220414

/-!
# A220415: Table T(n,k)= floor(n/k)+ floor(k/n), n,k >0 read by antidiagonals.

The programs for A220415, the canonical program `A220415.P3952186541867773544` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220415 has offset 1).

The definition of A220415 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor((col(n)+1)/(row(n)-col(n)+1))+floor((row(n)-col(n)+1)/(col(n)+1))` (program `A220415.P3952186541867773544`, by `A220415.P3952186541867773544.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A220415.P3952186541867773544

`floor((col(n)+1)/(row(n)-col(n)+1))+floor((row(n)-col(n)+1)/(col(n)+1))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220415

/-- `floor((col(n)+1)/(row(n)-col(n)+1))+floor((row(n)-col(n)+1)/(col(n)+1))` -/
def P3952186541867773544.Spec : Prop :=
  ∀ n, P3952186541867773544.a n = A220415 (n + 1)

theorem P3952186541867773544.correct : P3952186541867773544.Spec := by
  intro n
  simp only [A220415, Nat.add_sub_cancel]

end A220415

/-! ## A220415.P16944097517019212038

`floor((row(n)-col(n)+1)/(col(n)+1))+floor((col(n)+1)/(row(n)-col(n)+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A220415.P16944097517019212038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 : ℚ) / (SequenceMachineLib.triCol n + 1 : ℚ)⌋ + ⌊(SequenceMachineLib.triCol n + 1 : ℚ) / ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 : ℚ)⌋

end

end A220415.P16944097517019212038

namespace A220415

/-- `floor((row(n)-col(n)+1)/(col(n)+1))+floor((col(n)+1)/(row(n)-col(n)+1))` -/
def P16944097517019212038.Spec : Prop :=
  ∀ n, P16944097517019212038.a n = A220415 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P16944097517019212038.correct : P16944097517019212038.Spec := by
  intro n
  simp only [A220415, Nat.add_sub_cancel, A220415.P16944097517019212038.a, A220415.P3952186541867773544.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A220415

/-! ## A220415.P3446082501230133742

`floor(A002260(n+1)/A004736(n+1))+floor(A004736(n+1)/A002260(n+1))`
-/

namespace A220415.P3446082501230133742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A002260 (n + 1) : ℚ) / (A004736 (n + 1) : ℚ)⌋ + ⌊(A004736 (n + 1) : ℚ) / (A002260 (n + 1) : ℚ)⌋

end

end A220415.P3446082501230133742

namespace A220415

/-- `floor(A002260(n+1)/A004736(n+1))+floor(A004736(n+1)/A002260(n+1))` -/
def P3446082501230133742.Spec : Prop :=
  ∀ n, P3446082501230133742.a n = A220415 (n + 1)

end A220415

/-! ## A220415.P309394412051692274

`A204123(n+1)+A003982(n)`
-/

namespace A220415.P309394412051692274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204123 (n + 1) + A003982 n

end

end A220415.P309394412051692274

namespace A220415

/-- `A204123(n+1)+A003982(n)` -/
def P309394412051692274.Spec : Prop :=
  ∀ n, P309394412051692274.a n = A220415 (n + 1)

end A220415

/-! ## A220415.P15382246248645695255

`A204123(n+1)+char[A046092(n)]`
-/

namespace A220415.P15382246248645695255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046092 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204123 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A220415.P15382246248645695255

namespace A220415

/-- `A204123(n+1)+char[A046092(n)]` -/
def P15382246248645695255.Spec : Prop :=
  ∀ n, P15382246248645695255.a n = A220415 (n + 1)

end A220415

/-! ## A220415.P15459256839230296009

`A004199(n+1)+A003988(n+1)`
-/

namespace A220415.P15459256839230296009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004199 (n + 1) + A003988 (n + 1)

end

end A220415.P15459256839230296009

namespace A220415

/-- `A004199(n+1)+A003988(n+1)` -/
def P15459256839230296009.Spec : Prop :=
  ∀ n, P15459256839230296009.a n = A220415 (n + 1)

end A220415

/-! ## A220415.P11148163092340226462

`A003988(n+1)+A003988(A038722(n+1))`
-/

namespace A220415.P11148163092340226462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003988 (n + 1) + A003988 (A038722 (n + 1)).toNat

end

end A220415.P11148163092340226462

namespace A220415

/-- `A003988(n+1)+A003988(A038722(n+1))` -/
def P11148163092340226462.Spec : Prop :=
  ∀ n, P11148163092340226462.a n = A220415 (n + 1)

end A220415

/-! ## A220415.P18337422299635881712

`A004199(n+1)+A004199(A038722(n+1))`
-/

namespace A220415.P18337422299635881712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004199 (n + 1) + A004199 (A038722 (n + 1)).toNat

end

end A220415.P18337422299635881712

namespace A220415

/-- `A004199(n+1)+A004199(A038722(n+1))` -/
def P18337422299635881712.Spec : Prop :=
  ∀ n, P18337422299635881712.a n = A220415 (n + 1)

end A220415

/-! ## A220415.P16354150936656498787

`A003988(n+1)+A003988(A061579(n)+1)`
-/

namespace A220415.P16354150936656498787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003988 (n + 1) + A003988 (A061579 n + 1).toNat

end

end A220415.P16354150936656498787

namespace A220415

/-- `A003988(n+1)+A003988(A061579(n)+1)` -/
def P16354150936656498787.Spec : Prop :=
  ∀ n, P16354150936656498787.a n = A220415 (n + 1)

end A220415

/-! ## A220415.P9685226213970511348

`A004199(n+1)+A004199(A061579(n)+1)`
-/

namespace A220415.P9685226213970511348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004199 (n + 1) + A004199 (A061579 n + 1).toNat

end

end A220415.P9685226213970511348

namespace A220415

/-- `A004199(n+1)+A004199(A061579(n)+1)` -/
def P9685226213970511348.Spec : Prop :=
  ∀ n, P9685226213970511348.a n = A220415 (n + 1)

end A220415

/-! ## A220415.P11903356873852252618

`A004199(n+1)+A004199(A278818(n))`
-/

namespace A220415.P11903356873852252618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004199 (n + 1) + A004199 (A278818 n).toNat

end

end A220415.P11903356873852252618

namespace A220415

/-- `A004199(n+1)+A004199(A278818(n))` -/
def P11903356873852252618.Spec : Prop :=
  ∀ n, P11903356873852252618.a n = A220415 (n + 1)

end A220415

/-!
# A220416: Table T(n,k) = ((n+k-1)*(n+k-2)/2+n)^n, n,k >0 read by antidiagonals.

The programs for A220416, the canonical program `A220416.P5663609671499042840` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220416 has offset 1).

The definition of A220416 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A220416.P5663609671499042840

`(n+1)^A002260(n+1)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A220416

/-- `(n+1)^A002260(n+1)` -/
def P5663609671499042840.Spec : Prop :=
  ∀ n, P5663609671499042840.a n = (A220416 (n + 1) : ℚ)

end A220416

/-! ## A220416.P10191550737242984009

`(1+n)^(1+col(n))`
-/

namespace A220416.P10191550737242984009
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) ^ (1 + SequenceMachineLib.triCol n)

end

end A220416.P10191550737242984009

namespace A220416

/-- `(1+n)^(1+col(n))` -/
def P10191550737242984009.Spec : Prop :=
  ∀ n, (P10191550737242984009.a n : ℤ) = A220416 (n + 1)

end A220416

/-! ## A220416.P10843614572153367084

`root(n+1, 1/(col(n)+1))`
-/

namespace A220416.P10843614572153367084
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) ^ (1 / (1 / (SequenceMachineLib.triCol n + 1 : ℚ) : ℝ))

end

end A220416.P10843614572153367084

namespace A220416

/-- `root(n+1, 1/(col(n)+1))` -/
def P10843614572153367084.Spec : Prop :=
  ∀ n, P10843614572153367084.a n = (A220416 (n + 1) : ℝ)

end A220416

/-! ## A220416.P5302711385229459881

`(n+1)^(1-C(∑[char[∑[n]]], 2)+n)`
-/

namespace A220416.P5302711385229459881
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (1 - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) + (n : ℤ) : ℤ)

end

end A220416.P5302711385229459881

namespace A220416

/-- `(n+1)^(1-C(∑[char[∑[n]]], 2)+n)` -/
def P5302711385229459881.Spec : Prop :=
  ∀ n, P5302711385229459881.a n = (A220416 (n + 1) : ℚ)

end A220416

/-! ## A220416.P12567079533253740870

`(Δ[n²]-n)*(Δ[n²]-n)^col(n)`
-/

namespace A220416.P12567079533253740870
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)) * ((f2 (n + 1) : ℤ) - (f2 n : ℤ) - (n : ℤ)) ^ SequenceMachineLib.triCol n

end

end A220416.P12567079533253740870

namespace A220416

/-- `(Δ[n²]-n)*(Δ[n²]-n)^col(n)` -/
def P12567079533253740870.Spec : Prop :=
  ∀ n, P12567079533253740870.a n = A220416 (n + 1)

end A220416

/-! ## A220416.P4026004478480787948

`(n+1)^(abs(C(row(n)+1, 2)-n)+1)`
-/

namespace A220416.P4026004478480787948
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (|(Nat.choose (SequenceMachineLib.triRow n + 1) 2 : ℤ) - (n : ℤ)| + 1 : ℤ)

end

end A220416.P4026004478480787948

namespace A220416

/-- `(n+1)^(abs(C(row(n)+1, 2)-n)+1)` -/
def P4026004478480787948.Spec : Prop :=
  ∀ n, P4026004478480787948.a n = (A220416 (n + 1) : ℚ)

end A220416

/-! ## A220416.P1939756944150867840

`(n+1)^(n+1-C(floor(1/2+sqrt(2*(n+1))), 2))`
-/

namespace A220416.P1939756944150867840
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ ((n + 1 : ℤ) - (Nat.choose ⌊((1 : ℚ) / 2 : ℝ) + Real.sqrt (2 * (n + 1) : ℝ)⌋.toNat 2 : ℤ) : ℤ)

end

end A220416.P1939756944150867840

namespace A220416

/-- `(n+1)^(n+1-C(floor(1/2+sqrt(2*(n+1))), 2))` -/
def P1939756944150867840.Spec : Prop :=
  ∀ n, P1939756944150867840.a n = (A220416 (n + 1) : ℚ)

end A220416

/-! ## A220416.P8454037235981686

`(n+1)^(1+A002262(n))`
-/

namespace A220416.P8454037235981686
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (1 + A002262 n : ℤ)

end

end A220416.P8454037235981686

namespace A220416

/-- `(n+1)^(1+A002262(n))` -/
def P8454037235981686.Spec : Prop :=
  ∀ n, P8454037235981686.a n = (A220416 (n + 1) : ℚ)

end A220416

/-! ## A220416.P15887689185307204276

`(n+1)^A057555(Δ[n²])`
-/

namespace A220416.P15887689185307204276
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A057555 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℤ)

end

end A220416.P15887689185307204276

namespace A220416

/-- `(n+1)^A057555(Δ[n²])` -/
def P15887689185307204276.Spec : Prop :=
  ∀ n, P15887689185307204276.a n = (A220416 (n + 1) : ℚ)

end A220416

/-! ## A220416.P2189110831016013762

`(n+1)^A097285(Δ[n²])`
-/

namespace A220416.P2189110831016013762
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A097285 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℤ)

end

end A220416.P2189110831016013762

namespace A220416

/-- `(n+1)^A097285(Δ[n²])` -/
def P2189110831016013762.Spec : Prop :=
  ∀ n, P2189110831016013762.a n = (A220416 (n + 1) : ℚ)

end A220416

/-! ## A220416.P7829944625508033940

`(n+1)^A349520(Δ[n²])`
-/

namespace A220416.P7829944625508033940
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A349520 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℤ)

end

end A220416.P7829944625508033940

namespace A220416

/-- `(n+1)^A349520(Δ[n²])` -/
def P7829944625508033940.Spec : Prop :=
  ∀ n, P7829944625508033940.a n = (A220416 (n + 1) : ℚ)

end A220416

/-! ## A220416.P2540846244161903613

`(n+1)^sqrt(A133819(n+1))`
-/

namespace A220416.P2540846244161903613
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) ^ (Real.sqrt (A133819 (n + 1) : ℝ))

end

end A220416.P2540846244161903613

namespace A220416

/-- `(n+1)^sqrt(A133819(n+1))` -/
def P2540846244161903613.Spec : Prop :=
  ∀ n, P2540846244161903613.a n = (A220416 (n + 1) : ℝ)

end A220416

/-! ## A220416.P16876950657293082499

`(n+1)^(A131818(n+2)-1)`
-/

namespace A220416.P16876950657293082499
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A131818 (n + 2) - 1 : ℤ)

end

end A220416.P16876950657293082499

namespace A220416

/-- `(n+1)^(A131818(n+2)-1)` -/
def P16876950657293082499.Spec : Prop :=
  ∀ n, P16876950657293082499.a n = (A220416 (n + 1) : ℚ)

end A220416

/-! ## A220416.P9485010083406093543

`(n+1)^(1-A057944(n)+n)`
-/

namespace A220416.P9485010083406093543
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (1 - A057944 n + (n : ℤ) : ℤ)

end

end A220416.P9485010083406093543

namespace A220416

/-- `(n+1)^(1-A057944(n)+n)` -/
def P9485010083406093543.Spec : Prop :=
  ∀ n, P9485010083406093543.a n = (A220416 (n + 1) : ℚ)

end A220416

/-! ## A220416.P9748814299713662689

`(n+1)^(A132118(n+1)-n)`
-/

namespace A220416.P9748814299713662689
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A132118 (n + 1) - (n : ℤ) : ℤ)

end

end A220416.P9748814299713662689

namespace A220416

/-- `(n+1)^(A132118(n+1)-n)` -/
def P9748814299713662689.Spec : Prop :=
  ∀ n, P9748814299713662689.a n = (A220416 (n + 1) : ℚ)

end A220416

/-! ## A220416.P5515515741067451526

`(n+1)^(A057554(2*n+1)+1)`
-/

namespace A220416.P5515515741067451526
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A057554 (2 * n + 1) + 1 : ℤ)

end

end A220416.P5515515741067451526

namespace A220416

/-- `(n+1)^(A057554(2*n+1)+1)` -/
def P5515515741067451526.Spec : Prop :=
  ∀ n, P5515515741067451526.a n = (A220416 (n + 1) : ℚ)

end A220416

/-! ## A220416.P3490680165392899924

`(n+1)^A026100(A026098(n+1))`
-/

namespace A220416.P3490680165392899924
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A026100 (A026098 (n + 1)).toNat : ℤ)

end

end A220416.P3490680165392899924

namespace A220416

/-- `(n+1)^A026100(A026098(n+1))` -/
def P3490680165392899924.Spec : Prop :=
  ∀ n, P3490680165392899924.a n = (A220416 (n + 1) : ℚ)

end A220416

/-! ## A220416.P2900842108974184229

`runs[row(n)]^col(n)*runs[row(n)]`
-/

namespace A220416.P2900842108974184229
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n) ^ SequenceMachineLib.triCol n * (SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n)

end

end A220416.P2900842108974184229

namespace A220416

/-- `runs[row(n)]^col(n)*runs[row(n)]` -/
def P2900842108974184229.Spec : Prop :=
  ∀ n, (P2900842108974184229.a n : ℤ) = A220416 (n + 1)

end A220416

/-! ## A220416.P4409531787838450232

`(n+1)^A220280(∑[n+1])`
-/

namespace A220416.P4409531787838450232
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A220280 (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ)

end

end A220416.P4409531787838450232

namespace A220416

/-- `(n+1)^A220280(∑[n+1])` -/
def P4409531787838450232.Spec : Prop :=
  ∀ n, P4409531787838450232.a n = (A220416 (n + 1) : ℚ)

end A220416

/-! ## A220416.P7711793758159537467

`(n+1)^A077168(col(n))`
-/

namespace A220416.P7711793758159537467
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A077168 (SequenceMachineLib.triCol n) : ℤ)

end

end A220416.P7711793758159537467

namespace A220416

/-- `(n+1)^A077168(col(n))` -/
def P7711793758159537467.Spec : Prop :=
  ∀ n, P7711793758159537467.a n = (A220416 (n + 1) : ℚ)

end A220416

/-!
# A220417: Table T(n,k) = k^n - n^k, n, k > 0, read by descending antidiagonals.

The programs for A220417, the canonical program `A220417.P9484039458670093074` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220417 has offset 1).

The definition of A220417 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A220417.anchor (n : ℕ) : (A220417 (n + 1) : ℚ) = (((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) ^ (SequenceMachineLib.triCol n + 1) : ℚ) - (SequenceMachineLib.triCol n + 1 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 : ℤ)` in `Proof.A220.A220417`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A220417.P9484039458670093074

`(row(n)-col(n)+1)^(col(n)+1)-(col(n)+1)^(row(n)-col(n)+1)`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220417

/-- `(row(n)-col(n)+1)^(col(n)+1)-(col(n)+1)^(row(n)-col(n)+1)` -/
def P9484039458670093074.Spec : Prop :=
  ∀ n, P9484039458670093074.a n = (A220417 (n + 1) : ℚ)

end A220417

/-! ## A220417.P2111861501532602898

`A004736(n+1)^A002260(n+1)-A002260(n+1)^A004736(n+1)`
-/

namespace A220417.P2111861501532602898
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004736 (n + 1) : ℚ) ^ (A002260 (n + 1) : ℤ) - (A002260 (n + 1) : ℚ) ^ (A004736 (n + 1) : ℤ)

end

end A220417.P2111861501532602898

namespace A220417

/-- `A004736(n+1)^A002260(n+1)-A002260(n+1)^A004736(n+1)` -/
def P2111861501532602898.Spec : Prop :=
  ∀ n, P2111861501532602898.a n = (A220417 (n + 1) : ℚ)

end A220417

/-! ## A220417.P10745993690388716007

`(row(n)-col(n)+1)^(col(n)+1)-A051129(n+1)`
-/

namespace A220417.P10745993690388716007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) ^ (SequenceMachineLib.triCol n + 1) - A051129 (n + 1)

end

end A220417.P10745993690388716007

namespace A220417

/-- `(row(n)-col(n)+1)^(col(n)+1)-A051129(n+1)` -/
def P10745993690388716007.Spec : Prop :=
  ∀ n, P10745993690388716007.a n = A220417 (n + 1)

end A220417

/-! ## A220417.P10782522346654111967

`A055651(lt[1, A007318(n)])`
-/

namespace A220417.P10782522346654111967
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055651 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A220417.P10782522346654111967

namespace A220417

/-- `A055651(lt[1, A007318(n)])` -/
def P10782522346654111967.Spec : Prop :=
  ∀ n, P10782522346654111967.a n = A220417 (n + 1)

end A220417

/-! ## A220417.P16048126254074152819

`A051128(1+n)-A051129(n+1)`
-/

namespace A220417.P16048126254074152819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051128 (1 + n) - A051129 (n + 1)

end

end A220417.P16048126254074152819

namespace A220417

/-- `A051128(1+n)-A051129(n+1)` -/
def P16048126254074152819.Spec : Prop :=
  ∀ n, P16048126254074152819.a n = A220417 (n + 1)

end A220417

/-! ## A220417.P17652443768002895125

`2*A051128(n+1)-A156353(n+1)`
-/

namespace A220417.P17652443768002895125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051128 (n + 1) - A156353 (n + 1)

end

end A220417.P17652443768002895125

namespace A220417

/-- `2*A051128(n+1)-A156353(n+1)` -/
def P17652443768002895125.Spec : Prop :=
  ∀ n, P17652443768002895125.a n = A220417 (n + 1)

end A220417

/-! ## A220417.P12936212297045512447

`A156353(n+1)-2*A051129(n+1)`
-/

namespace A220417.P12936212297045512447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156353 (n + 1) - 2 * A051129 (n + 1)

end

end A220417.P12936212297045512447

namespace A220417

/-- `A156353(n+1)-2*A051129(n+1)` -/
def P12936212297045512447.Spec : Prop :=
  ∀ n, P12936212297045512447.a n = A220417 (n + 1)

end A220417

/-! ## A220417.P3383389050692495754

`A051128(n+1)-A009998(A007401(n+1))`
-/

namespace A220417.P3383389050692495754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051128 (n + 1) - A009998 (A007401 (n + 1)).toNat

end

end A220417.P3383389050692495754

namespace A220417

/-- `A051128(n+1)-A009998(A007401(n+1))` -/
def P3383389050692495754.Spec : Prop :=
  ∀ n, P3383389050692495754.a n = A220417 (n + 1)

end A220417

/-! ## A220417.P6146092353563877357

`A009999(A014132(n+1))-A051129(n+1)`
-/

namespace A220417.P6146092353563877357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009999 (A014132 (n + 1)).toNat - A051129 (n + 1)

end

end A220417.P6146092353563877357

namespace A220417

/-- `A009999(A014132(n+1))-A051129(n+1)` -/
def P6146092353563877357.Spec : Prop :=
  ∀ n, P6146092353563877357.a n = A220417 (n + 1)

end A220417

/-! ## A220417.P2922590385222912093

`A051128(n+1)-A051128(A038722(n+1))`
-/

namespace A220417.P2922590385222912093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051128 (n + 1) - A051128 (A038722 (n + 1)).toNat

end

end A220417.P2922590385222912093

namespace A220417

/-- `A051128(n+1)-A051128(A038722(n+1))` -/
def P2922590385222912093.Spec : Prop :=
  ∀ n, P2922590385222912093.a n = A220417 (n + 1)

end A220417

/-! ## A220417.P12052484811978350961

`A051129(A038722(n+1))-A051129(n+1)`
-/

namespace A220417.P12052484811978350961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051129 (A038722 (n + 1)).toNat - A051129 (n + 1)

end

end A220417.P12052484811978350961

namespace A220417

/-- `A051129(A038722(n+1))-A051129(n+1)` -/
def P12052484811978350961.Spec : Prop :=
  ∀ n, P12052484811978350961.a n = A220417 (n + 1)

end A220417

/-! ## A220417.P10864383623106497274

`A051129(A061579(n)+1)-A051129(n+1)`
-/

namespace A220417.P10864383623106497274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051129 (A061579 n + 1).toNat - A051129 (n + 1)

end

end A220417.P10864383623106497274

namespace A220417

/-- `A051129(A061579(n)+1)-A051129(n+1)` -/
def P10864383623106497274.Spec : Prop :=
  ∀ n, P10864383623106497274.a n = A220417 (n + 1)

end A220417

/-! ## A220417.P7132057850380140586

`A051128(n+1)-A002260(n+1)*A009998(n)`
-/

namespace A220417.P7132057850380140586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051128 (n + 1) - A002260 (n + 1) * A009998 n

end

end A220417.P7132057850380140586

namespace A220417

/-- `A051128(n+1)-A002260(n+1)*A009998(n)` -/
def P7132057850380140586.Spec : Prop :=
  ∀ n, P7132057850380140586.a n = A220417 (n + 1)

end A220417

/-! ## A220417.P15857354850687961230

`A051128(n+1)-A002260(n+1)^A004736(n+1)`
-/

namespace A220417.P15857354850687961230
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051128 (n + 1) : ℚ) - (A002260 (n + 1) : ℚ) ^ (A004736 (n + 1) : ℤ)

end

end A220417.P15857354850687961230

namespace A220417

/-- `A051128(n+1)-A002260(n+1)^A004736(n+1)` -/
def P15857354850687961230.Spec : Prop :=
  ∀ n, P15857354850687961230.a n = (A220417 (n + 1) : ℚ)

end A220417

/-! ## A220417.P9365383601698051781

`A004736(n+1)^A002260(n+1)-A051129(n+1)`
-/

namespace A220417.P9365383601698051781
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004736 (n + 1) : ℚ) ^ (A002260 (n + 1) : ℤ) - (A051129 (n + 1) : ℚ)

end

end A220417.P9365383601698051781

namespace A220417

/-- `A004736(n+1)^A002260(n+1)-A051129(n+1)` -/
def P9365383601698051781.Spec : Prop :=
  ∀ n, P9365383601698051781.a n = (A220417 (n + 1) : ℚ)

end A220417

/-!
# A220418: Express 1 - x - x^2 - x^3 - x^4 - ... as product (1 + g(1)*x) * (1 + g(2)*x^2) *(1 + g(3)*x^3) * ... and use a(n) = - g(n).

The programs for A220418, there is no canonical definition to state claims against.
-/

/-! ## A220418.P10472441416091150945

`A356841(A065941(3*n+1)+A000045(n+1))`
-/

namespace A220418.P10472441416091150945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356841 (A065941 (3 * n + 1) + A000045 (n + 1)).toNat

end

end A220418.P10472441416091150945

/-! ## A220418.P8995090419442643736

`A245636(A083423(n))`
-/

namespace A220418.P8995090419442643736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245636 (A083423 n).toNat

end

end A220418.P8995090419442643736

/-! ## A220418.P13413284610127375711

`A052364(A148507(n+1))`
-/

namespace A220418.P13413284610127375711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052364 (A148507 (n + 1)).toNat

end

end A220418.P13413284610127375711

/-! ## A220418.P10361004528346790132

`A123497(A192677(n+1))`
-/

namespace A220418.P10361004528346790132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123497 (A192677 (n + 1)).toNat

end

end A220418.P10361004528346790132

/-! ## A220418.P7559412583344052218

`A098238(n)+ceil(sqrt(A186443(n+1)/3)/3)`
-/

namespace A220418.P7559412583344052218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098238 n + ⌈Real.sqrt ((A186443 (n + 1) : ℚ) / 3 : ℝ) / 3⌉

end

end A220418.P7559412583344052218

/-!
# A220419: Number of ways to write n=x+y (x>0, y>0) with 2x+1, 2y-1 and x^3+2y^3 all prime.

The programs for A220419, there is no canonical definition to state claims against.
-/

/-! ## A220419.P15773268788800554429

`A276469(A222500(n+1)+n)`
-/

namespace A220419.P15773268788800554429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276469 (A222500 (n + 1) + (n : ℤ)).toNat

end

end A220419.P15773268788800554429

/-! ## A220419.P5011346846266243377

`A287698(xor(A106836(n+1), A287698(n)))`
-/

namespace A220419.P5011346846266243377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287698 (Int.xor (A106836 (n + 1)) (A287698 n)).toNat

end

end A220419.P5011346846266243377

/-! ## A220419.P9326091301405631220

`A037820(A239391(n+1)^A302354(n+1))`
-/

namespace A220419.P9326091301405631220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037820 (SequenceMachineLib.roundAway ((A239391 (n + 1) : ℚ) ^ (A302354 (n + 1) : ℤ))).toNat

end

end A220419.P9326091301405631220

/-! ## A220419.P9565044356946795978

`A234575(A361654(3*(n+1)))%A062821(n+1)`
-/

namespace A220419.P9565044356946795978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A234575 (A361654 (3 * (n + 1))).toNat) (A062821 (n + 1))

end

end A220419.P9565044356946795978

/-! ## A220419.P3735672927288334854

`A263834(A315972(n))`
-/

namespace A220419.P3735672927288334854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263834 (A315972 n).toNat

end

end A220419.P3735672927288334854

/-!
# A220421: Number of halving and tripling steps to reach the largest value in the Collatz (3x+1) trajectory of n.

The programs for A220421, there is no canonical definition to state claims against.
-/

/-! ## A220421.P2310970465252315966

`A087225(n+1)-1`
-/

namespace A220421.P2310970465252315966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087225 (n + 1) - 1

end

end A220421.P2310970465252315966

/-! ## A220421.P3325123373983257682

`A023443(A087225(n+1))`
-/

namespace A220421.P3325123373983257682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A087225 (n + 1)).toNat

end

end A220421.P3325123373983257682

/-! ## A220421.P5780038758484452479

`A023444(A087225(1+n)+1)`
-/

namespace A220421.P5780038758484452479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A087225 (1 + n) + 1).toNat

end

end A220421.P5780038758484452479

/-! ## A220421.P18115312545221362359

`A289207(A087225(n+1)+1)`
-/

namespace A220421.P18115312545221362359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (A087225 (n + 1) + 1).toNat

end

end A220421.P18115312545221362359

/-! ## A220421.P11342097042794714301

`A006577(n+1)-A222641(n+1)`
-/

namespace A220421.P11342097042794714301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006577 (n + 1) - A222641 (n + 1)

end

end A220421.P11342097042794714301

/-! ## A220421.P13063302330519254233

`A008908(n+1)-(A222641(n+1)+1)`
-/

namespace A220421.P13063302330519254233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008908 (n + 1) - (A222641 (n + 1) + 1)

end

end A220421.P13063302330519254233

/-! ## A220421.P822695014737597168

`A006666(n+1)+A006667(n+1)-A222641(n+1)`
-/

namespace A220421.P822695014737597168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006666 (n + 1) + (A006667 (n + 1) - A222641 (n + 1))

end

end A220421.P822695014737597168

/-! ## A220421.P3689468562378365013

`A006577(n+1)-A006577(A025586(n+1))`
-/

namespace A220421.P3689468562378365013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006577 (n + 1) - A006577 (A025586 (n + 1)).toNat

end

end A220421.P3689468562378365013

/-! ## A220421.P10337758155284143466

`A008908(n+1)-A008908(A025586(n+1))`
-/

namespace A220421.P10337758155284143466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008908 (n + 1) - A008908 (A025586 (n + 1)).toNat

end

end A220421.P10337758155284143466

/-! ## A220421.P11588666911444763701

`A139399(n+1)-A139399(A056959(n+1))`
-/

namespace A220421.P11588666911444763701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139399 (n + 1) - A139399 (A056959 (n + 1)).toNat

end

end A220421.P11588666911444763701

/-! ## A220421.P11346012847796946555

`A208981(n+1)-A208981(A056959(n+1))`
-/

namespace A220421.P11346012847796946555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208981 (n + 1) - A208981 (A056959 (n + 1)).toNat

end

end A220421.P11346012847796946555

/-!
# A220422: Numerators of coefficients of an expansion of the logarithm of the Catalan numbers.

The programs for A220422, there is no canonical definition to state claims against.
-/

/-! ## A220422.P16255405032722733421

`Δ[A009393(Δ[n²])]`
-/

namespace A220422.P16255405032722733421
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009393 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220422.P16255405032722733421

/-! ## A220422.P3982693544899368134

`4-A028296(1+n)`
-/

namespace A220422.P3982693544899368134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - A028296 (1 + n)

end

end A220422.P3982693544899368134

/-! ## A220422.P12216718834203988286

`A241209(Δ[n²])+4`
-/

namespace A220422.P12216718834203988286
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241209 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 4

end

end A220422.P12216718834203988286

/-! ## A220422.P3263819516678635027

`2+A119880(2*(n+1))`
-/

namespace A220422.P3263819516678635027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + A119880 (2 * (n + 1))

end

end A220422.P3263819516678635027

/-! ## A220422.P9987478127321197576

`A009832(2*(n+1))+3`
-/

namespace A220422.P9987478127321197576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009832 (2 * (n + 1)) + 3

end

end A220422.P9987478127321197576

/-!
# A220423: Cubefree products of primorials (A002110).

The programs for A220423, there is no canonical definition to state claims against.
-/

/-! ## A220423.P6840477153864310650

`A025487(record[(n+1)/A050362(n+1)])`
-/

namespace A220423.P6840477153864310650
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A050362 (n + 1) : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025487 (SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))).toNat

end

end A220423.P6840477153864310650

/-! ## A220423.P2443539491130913043

`record[root(A025487(n+1), A050362(n+1))]`
-/

namespace A220423.P2443539491130913043
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A025487 (n + 1) : ℝ) ^ (1 / (A050362 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220423.P2443539491130913043

/-! ## A220423.P1452209169852012380

`record[gcd(A247451(n+1)², A025487(n+1))]`
-/

namespace A220423.P1452209169852012380
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A247451 (n + 1) ^ 2) (A025487 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220423.P1452209169852012380

/-! ## A220423.P4923370476708533549

`record[A025487(n+1)/∏{e}[A307107(n+1), #]]`
-/

namespace A220423.P4923370476708533549
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307107 (n + 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025487 (n + 1) : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p : ℕ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220423.P4923370476708533549

/-! ## A220423.P14297307831761271629

`∩[A014851(n+1), A025487(n+1)]`
-/

namespace A220423.P14297307831761271629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014851 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025487 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A220423.P14297307831761271629

/-!
# A220424: Triangle read by rows: A007651 expanded into single digits.

The programs for A220424, there is no canonical definition to state claims against.
-/

/-! ## A220424.P12147376161187714631

`gcd(A004525(A048585(n)), A261129(n+2))`
-/

namespace A220424.P12147376161187714631
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A004525 (A048585 n).toNat) (A261129 (n + 2))

end

end A220424.P12147376161187714631

/-! ## A220424.P8042468632295336765

`A228349(A173749(n+4)+A137292(3*(n+1)))`
-/

namespace A220424.P8042468632295336765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228349 (A173749 (n + 4) + A137292 (3 * (n + 1))).toNat

end

end A220424.P8042468632295336765

/-! ## A220424.P6713292017581871972

`gcd(A331245(A334142(2*(n+1))), A331251(n+2))`
-/

namespace A220424.P6713292017581871972
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A331245 (A334142 (2 * (n + 1))).toNat) (A331251 (n + 2))

end

end A220424.P6713292017581871972

/-! ## A220424.P14560064819749818037

`A353786(A353750(2*n+5)*A353758(3*(n+1)))`
-/

namespace A220424.P14560064819749818037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353786 (A353750 (2 * n + 5) * A353758 (3 * (n + 1))).toNat

end

end A220424.P14560064819749818037

/-! ## A220424.P6114852936225260003

`gcd(A048587(n+4), A205711(A161703(n)))`
-/

namespace A220424.P6114852936225260003
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A048587 (n + 4)) (A205711 (A161703 n).toNat)

end

end A220424.P6114852936225260003

/-!
# A220425: a(n) = n^2 + 2*n + 2^n.

The programs for A220425, the canonical program `A220425.P6800770314899877528` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220425 has offset 0).

The definition of A220425 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²+2*n+2^n` (program `A220425.P6800770314899877528`, by `A220425.P6800770314899877528.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A220425.P6800770314899877528

`n²+2*n+2^n`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220425

/-- `n²+2*n+2^n` -/
def P6800770314899877528.Spec : Prop :=
  ∀ n, (P6800770314899877528.a n : ℤ) = A220425 n

theorem P6800770314899877528.correct : P6800770314899877528.Spec := by
  intro n
  simp only [A220425]

end A220425

/-! ## A220425.P14216961273610281366

`ogf((1-4x^2+x^3)/(1-5x+9x^2-7x^3+2x^4))`
-/

namespace A220425.P14216961273610281366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -4, 1] [1, -5, 9, -7, 2] n

end

end A220425.P14216961273610281366

namespace A220425

/-- `ogf((1-4x^2+x^3)/(1-5x+9x^2-7x^3+2x^4))` -/
def P14216961273610281366.Spec : Prop :=
  ∀ n, P14216961273610281366.a n = A220425 n

/-- Found by the tactic `generating_function`. -/
theorem P14216961273610281366.correct : P14216961273610281366.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A220425, Nat.add_sub_cancel, A220425.P14216961273610281366.a, A220425.P6800770314899877528.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A220425

/-! ## A220425.P529432020012976359

`∑{#}[n, (C(#, n)+1)^n+n]`
-/

namespace A220425.P529432020012976359
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((Nat.choose k n + 1) ^ n + n)

end

end A220425.P529432020012976359

namespace A220425

/-- `∑{#}[n, (C(#, n)+1)^n+n]` -/
def P529432020012976359.Spec : Prop :=
  ∀ n, (P529432020012976359.a n : ℤ) = A220425 n

end A220425

/-! ## A220425.P15212836312037297634

`∑[∑[2*(a(n-1)-1)]]` with `a(0)=1, a(1)=3, a(2)=3`
-/

namespace A220425.P15212836312037297634
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 3] fun n f2 =>
  2 * (f2 (n - 1) - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220425.P15212836312037297634

namespace A220425

/-- `∑[∑[2*(a(n-1)-1)]]` -/
def P15212836312037297634.Spec : Prop :=
  ∀ n, P15212836312037297634.a n = A220425 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15212836312037297634.correct : P15212836312037297634.Spec := by
  sequence_tactic Tactics.keepers_merged [A220425] [A220425.P15212836312037297634.f2, A220425.P15212836312037297634.f1, A220425.P15212836312037297634.a, A220425.P6800770314899877528.a] []

end A220425

/-! ## A220425.P5292441317104322975

`∑[a(n-1)+2]+2^n` with `a(0)=0, a(1)=3`
-/

namespace A220425.P5292441317104322975
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 3] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 ^ n

end

end A220425.P5292441317104322975

namespace A220425

/-- `∑[a(n-1)+2]+2^n` -/
def P5292441317104322975.Spec : Prop :=
  ∀ n, (P5292441317104322975.a n : ℤ) = A220425 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5292441317104322975.correct : P5292441317104322975.Spec := by
  sequence_tactic Tactics.keepers_merged [A220425] [A220425.P5292441317104322975.f1, A220425.P5292441317104322975.a, A220425.P6800770314899877528.a] []

end A220425

/-! ## A220425.P6772053120823124670

`2*(a(n-1)+n+1)-n²` with `a(0)=1`
-/

namespace A220425.P6772053120823124670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) + (n + 1 : ℤ)) - (n ^ 2 : ℤ)

end

end A220425.P6772053120823124670

namespace A220425

/-- `2*(a(n-1)+n+1)-n²` -/
def P6772053120823124670.Spec : Prop :=
  ∀ n, P6772053120823124670.a n = A220425 n

/-- Found by the tactic `recursion_induction`. -/
theorem P6772053120823124670.correct : P6772053120823124670.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A220425, Nat.add_sub_cancel, A220425.P6772053120823124670.a, A220425.P6800770314899877528.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A220425, Nat.add_sub_cancel, A220425.P6772053120823124670.a, A220425.P6800770314899877528.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A220425

/-! ## A220425.P9813591433904462830

`n*(2-n)+2*(a(n-1)+1)` with `a(0)=1`
-/

namespace A220425.P9813591433904462830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * (2 - (n : ℤ)) + 2 * (a (n - 1) + 1)

end

end A220425.P9813591433904462830

namespace A220425

/-- `n*(2-n)+2*(a(n-1)+1)` -/
def P9813591433904462830.Spec : Prop :=
  ∀ n, P9813591433904462830.a n = A220425 n

/-- Found by the tactic `recursion_induction`. -/
theorem P9813591433904462830.correct : P9813591433904462830.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A220425, Nat.add_sub_cancel, A220425.P9813591433904462830.a, A220425.P6800770314899877528.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A220425, Nat.add_sub_cancel, A220425.P9813591433904462830.a, A220425.P6800770314899877528.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A220425

/-! ## A220425.P4187588195437166355

`∑[∑[a(n-1)+a(n-1)-2]]` with `a(0)=1, a(1)=3, a(2)=3`
-/

namespace A220425.P4187588195437166355
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 3] fun n f2 =>
  f2 (n - 1) + (f2 (n - 1) - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220425.P4187588195437166355

namespace A220425

/-- `∑[∑[a(n-1)+a(n-1)-2]]` -/
def P4187588195437166355.Spec : Prop :=
  ∀ n, P4187588195437166355.a n = A220425 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4187588195437166355.correct : P4187588195437166355.Spec := by
  sequence_tactic Tactics.keepers_merged [A220425] [A220425.P4187588195437166355.f2, A220425.P4187588195437166355.f1, A220425.P4187588195437166355.a, A220425.P6800770314899877528.a] []

end A220425

/-! ## A220425.P2320109396019555186

`∑[∑[a(n-1)-(2-a(n-1))]]` with `a(0)=1, a(1)=3, a(2)=3`
-/

namespace A220425.P2320109396019555186
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 3] fun n f2 =>
  f2 (n - 1) - (2 - f2 (n - 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220425.P2320109396019555186

namespace A220425

/-- `∑[∑[a(n-1)-(2-a(n-1))]]` -/
def P2320109396019555186.Spec : Prop :=
  ∀ n, P2320109396019555186.a n = A220425 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2320109396019555186.correct : P2320109396019555186.Spec := by
  sequence_tactic Tactics.keepers_merged [A220425] [A220425.P2320109396019555186.f2, A220425.P2320109396019555186.f1, A220425.P2320109396019555186.a, A220425.P6800770314899877528.a] []

end A220425

/-! ## A220425.P7973386005082075300

`floor(2*a(n-1)-(n*(n-2)-2))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A220425.P7973386005082075300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) - ((n : ℤ) * ((n : ℤ) - 2) - 2)

end

end A220425.P7973386005082075300

namespace A220425

/-- `floor(2*a(n-1)-(n*(n-2)-2))` -/
def P7973386005082075300.Spec : Prop :=
  ∀ n, P7973386005082075300.a n = A220425 n

/-- Found by the tactic `recursion_induction`. -/
theorem P7973386005082075300.correct : P7973386005082075300.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A220425, Nat.add_sub_cancel, A220425.P7973386005082075300.a, A220425.P6800770314899877528.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A220425, Nat.add_sub_cancel, A220425.P7973386005082075300.a, A220425.P6800770314899877528.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A220425

/-! ## A220425.P9643413384088487080

`abs(n²-A131949(n))`
-/

namespace A220425.P9643413384088487080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n ^ 2 : ℤ) - A131949 n|

end

end A220425.P9643413384088487080

namespace A220425

/-- `abs(n²-A131949(n))` -/
def P9643413384088487080.Spec : Prop :=
  ∀ n, P9643413384088487080.a n = A220425 n

end A220425

/-! ## A220425.P10400171424725708689

`∑[A094373(n)+2*n]`
-/

namespace A220425.P10400171424725708689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094373 n + (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220425.P10400171424725708689

namespace A220425

/-- `∑[A094373(n)+2*n]` -/
def P10400171424725708689.Spec : Prop :=
  ∀ n, P10400171424725708689.a n = A220425 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10400171424725708689.correct : P10400171424725708689.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220425] [A220425.P10400171424725708689.f1, A220425.P10400171424725708689.a, A220425.P6800770314899877528.a] [A094373, A094373.P16878444854315470639.a]

end A220425

/-! ## A220425.P2053341883825047965

`∑[A131577(n)+Δ[n²]]`
-/

namespace A220425.P2053341883825047965
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n + ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220425.P2053341883825047965

namespace A220425

/-- `∑[A131577(n)+Δ[n²]]` -/
def P2053341883825047965.Spec : Prop :=
  ∀ n, P2053341883825047965.a n = A220425 n

end A220425

/-! ## A220425.P2036192111154281457

`∑[abs(Δ[A011782(n)+n²])]`
-/

namespace A220425.P2036192111154281457
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n + (n ^ 2 : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220425.P2036192111154281457

namespace A220425

/-- `∑[abs(Δ[A011782(n)+n²])]` -/
def P2036192111154281457.Spec : Prop :=
  ∀ n, P2036192111154281457.a n = A220425 n

end A220425

/-! ## A220425.P6762764884311112404

`∑[A056469(n)+2*n-1]`
-/

namespace A220425.P6762764884311112404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056469 n + (2 * n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220425.P6762764884311112404

namespace A220425

/-- `∑[A056469(n)+2*n-1]` -/
def P6762764884311112404.Spec : Prop :=
  ∀ n, P6762764884311112404.a n = A220425 n

end A220425

/-! ## A220425.P16397501857989311994

`∑[A228693(2*n)+2*n]`
-/

namespace A220425.P16397501857989311994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228693 (2 * n) + (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220425.P16397501857989311994

namespace A220425

/-- `∑[A228693(2*n)+2*n]` -/
def P16397501857989311994.Spec : Prop :=
  ∀ n, P16397501857989311994.a n = A220425 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16397501857989311994.correct : P16397501857989311994.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220425] [A220425.P16397501857989311994.f1, A220425.P16397501857989311994.a, A220425.P6800770314899877528.a] [A228693, A228693.P17030381401072709166.a]

end A220425

/-! ## A220425.P15110086125354333494

`abs(1-(A000079(n)+(n+1)²))`
-/

namespace A220425.P15110086125354333494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (A000079 n + ((n + 1) ^ 2 : ℤ))|

end

end A220425.P15110086125354333494

namespace A220425

/-- `abs(1-(A000079(n)+(n+1)²))` -/
def P15110086125354333494.Spec : Prop :=
  ∀ n, P15110086125354333494.a n = A220425 n

end A220425

/-! ## A220425.P17037046101826696

`abs(2-(A000051(n)+(n+1)²))`
-/

namespace A220425.P17037046101826696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - (A000051 n + ((n + 1) ^ 2 : ℤ))|

end

end A220425.P17037046101826696

namespace A220425

/-- `abs(2-(A000051(n)+(n+1)²))` -/
def P17037046101826696.Spec : Prop :=
  ∀ n, P17037046101826696.a n = A220425 n

end A220425

/-! ## A220425.P8604656802310458033

`∑[A034008(n+1)+2*n+1]`
-/

namespace A220425.P8604656802310458033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034008 (n + 1) + (2 * n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220425.P8604656802310458033

namespace A220425

/-- `∑[A034008(n+1)+2*n+1]` -/
def P8604656802310458033.Spec : Prop :=
  ∀ n, P8604656802310458033.a n = A220425 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8604656802310458033.correct : P8604656802310458033.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220425] [A220425.P8604656802310458033.f1, A220425.P8604656802310458033.a, A220425.P6800770314899877528.a] [A034008, A034008.P3865077651518371232.a]

end A220425

/-! ## A220425.P4628032277696495101

`∑[A158780(2*n)+2*n+1]`
-/

namespace A220425.P4628032277696495101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158780 (2 * n) + (2 * n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220425.P4628032277696495101

namespace A220425

/-- `∑[A158780(2*n)+2*n+1]` -/
def P4628032277696495101.Spec : Prop :=
  ∀ n, P4628032277696495101.a n = A220425 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4628032277696495101.correct : P4628032277696495101.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220425] [A220425.P4628032277696495101.f1, A220425.P4628032277696495101.a, A220425.P6800770314899877528.a] [A158780, A158780.P14805444417345533651.a]

end A220425

/-!
# A220428: Equals two maps: number of nX3 binary arrays indicating the locations of corresponding elements equal to exactly two of their horizontal and vertical neighbors in a random 0..3 nX3 array.

The programs for A220428, there is no canonical definition to state claims against.
-/

/-! ## A220428.P15528629075352451720

`A220430(∑[n+2]+4)`
-/

namespace A220428.P15528629075352451720
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220430 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A220428.P15528629075352451720

/-! ## A220428.P5494411855545130462

`record[A220430(n+4)/A219441(n+1)²]`
-/

namespace A220428.P5494411855545130462
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220430 (n + 4) : ℚ) / (A219441 (n + 1) ^ 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220428.P5494411855545130462

/-! ## A220428.P16107529461186598854

`record[A220430(n+4)/A220226(n+1)²]`
-/

namespace A220428.P16107529461186598854
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220430 (n + 4) : ℚ) / (A220226 (n + 1) ^ 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220428.P16107529461186598854

/-!
# A220429: Equals two maps: number of nX4 binary arrays indicating the locations of corresponding elements equal to exactly two of their horizontal and vertical neighbors in a random 0..3 nX4 array.

The programs for A220429, there is no canonical definition to state claims against.
-/

/-! ## A220429.P13524837684548840980

`A220430(C(n+4, 2)+4)`
-/

namespace A220429.P13524837684548840980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220430 (Nat.choose (n + 4) 2 + 4)

end

end A220429.P13524837684548840980

/-!
# A220431: Number of ways to write n=x+y (x>0, y>0) with 3x-1, 3x+1 and xy-1 all prime.

The programs for A220431, there is no canonical definition to state claims against.
-/

/-! ## A220431.P4835758324596276921

`A285726(n+1)+A134451(A094779(n))`
-/

namespace A220431.P4835758324596276921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285726 (n + 1) + A134451 (A094779 n).toNat

end

end A220431.P4835758324596276921

/-! ## A220431.P6917023810558451152

`A134451(A094779(n))+A001222(A083716(n+1))`
-/

namespace A220431.P6917023810558451152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134451 (A094779 n).toNat + A001222 (A083716 (n + 1)).toNat

end

end A220431.P6917023810558451152

/-! ## A220431.P3559127508612190475

`A061336(A227309(n)-A124094(n))`
-/

namespace A220431.P3559127508612190475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061336 (A227309 n - A124094 n).toNat

end

end A220431.P3559127508612190475

/-! ## A220431.P2215636004413502506

`A290736(A056138(n+1))%A146062(n+1)`
-/

namespace A220431.P2215636004413502506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A290736 (A056138 (n + 1)).toNat) (A146062 (n + 1))

end

end A220431.P2215636004413502506

/-! ## A220431.P14756757594373563169

`A230502(lt[A225620(n+1), A173557(3*n+2)])`
-/

namespace A220431.P14756757594373563169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225620 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173557 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230502 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A220431.P14756757594373563169

/-!
# A220432: Numbers not divisible by 2, 3 or any prime of the form 4x^2+2xy+7y^2 (see A219908).

The programs for A220432, there is no canonical definition to state claims against.
-/

/-! ## A220432.P14438321817262851758

`record[A106614(gcd(n, A145227(n+1)))]`
-/

namespace A220432.P14438321817262851758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106614 (Int.gcd (n : ℤ) (A145227 (n + 1)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220432.P14438321817262851758

/-! ## A220432.P11535924870048161792

`record[A065330(A000720(A336803(n+1)))]`
-/

namespace A220432.P11535924870048161792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065330 (A000720 (A336803 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220432.P11535924870048161792

/-! ## A220432.P2671467048817777270

`eq[A070665(n), A289014(A332462(n+1))]`
-/

namespace A220432.P2671467048817777270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070665 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289014 (A332462 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A220432.P2671467048817777270

/-! ## A220432.P17438258498238379338

`∩[A206547(n+1), A346127(n+1)]`
-/

namespace A220432.P17438258498238379338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206547 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346127 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A220432.P17438258498238379338

/-! ## A220432.P9270644427834587058

`lt[A008000(A353851(n)), A166044(n)]`
-/

namespace A220432.P9270644427834587058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008000 (A353851 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166044 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A220432.P9270644427834587058

/-!
# A220433: Expansion of e.g.f. for operads for alia algebras.

The programs for A220433, there is no canonical definition to state claims against.
-/

/-! ## A220433.P744704777105985063

`xor(n, A090618(A360349(n)))`
-/

namespace A220433.P744704777105985063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A090618 (A360349 n).toNat)

end

end A220433.P744704777105985063

/-! ## A220433.P1756512080845241402

`A266201(n)+A028897(A015465(n))`
-/

namespace A220433.P1756512080845241402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266201 n + A028897 (A015465 n).toNat

end

end A220433.P1756512080845241402

/-!
# A220434: Numerators of reduced coefficients in expansion of e.g.f. for operads for alia algebras.

The programs for A220434, there is no canonical definition to state claims against.
-/

/-! ## A220434.P5123408574194649357

`A055625(A270995(n))%A000108(n+1)`
-/

namespace A220434.P5123408574194649357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A055625 (A270995 n).toNat) (A000108 (n + 1))

end

end A220434.P5123408574194649357

/-! ## A220434.P16967869146876339593

`A073750(A148552(n+1))`
-/

namespace A220434.P16967869146876339593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073750 (A148552 (n + 1)).toNat

end

end A220434.P16967869146876339593

/-!
# A220436: a(n) = A127546(n)^2.

The programs for A220436, the canonical program `A220436.P15888042924145104676` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220436 has offset 0).

The definition of A220436 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A127546(n)²` (program `A220436.P15888042924145104676`, by `A220436.P15888042924145104676.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A220436.P15888042924145104676

`A127546(n)²`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A220436

/-- `A127546(n)²` -/
def P15888042924145104676.Spec : Prop :=
  ∀ n, P15888042924145104676.a n = A220436 n

theorem P15888042924145104676.correct : P15888042924145104676.Spec := by
  intro n
  simp only [A220436]

end A220436

/-! ## A220436.P2106013775424974086

`2*(A000045(n)^4+A000045(n+1)^4+A000045(n+2)^4)`
-/

namespace A220436.P2106013775424974086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000045 n ^ 4 + A000045 (n + 1) ^ 4 + A000045 (n + 2) ^ 4)

end

end A220436.P2106013775424974086

namespace A220436

/-- `2*(A000045(n)^4+A000045(n+1)^4+A000045(n+2)^4)` -/
def P2106013775424974086.Spec : Prop :=
  ∀ n, P2106013775424974086.a n = A220436 n

end A220436

/-! ## A220436.P4256940187565385708

`4*(4*((-1)^(n+1)*A000032(2*(n+1))+A000032(4*(n+1)))+9)/25`
-/

namespace A220436.P4256940187565385708
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * (4 * ((-1) ^ (n + 1) * A000032 (2 * (n + 1)) + A000032 (4 * (n + 1))) + 9) : ℚ) / 25

end

end A220436.P4256940187565385708

namespace A220436

/-- `4*(4*((-1)^(n+1)*A000032(2*(n+1))+A000032(4*(n+1)))+9)/25` -/
def P4256940187565385708.Spec : Prop :=
  ∀ n, P4256940187565385708.a n = (A220436 n : ℚ)

end A220436

/-! ## A220436.P6160954427871141894

`ogf((4+16x-44x^2-16x^3+4x^4)/(1-5x-15x^2+15x^3+5x^4-x^5))`
-/

namespace A220436.P6160954427871141894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 16, -44, -16, 4] [1, -5, -15, 15, 5, -1] n

end

end A220436.P6160954427871141894

namespace A220436

/-- `ogf((4+16x-44x^2-16x^3+4x^4)/(1-5x-15x^2+15x^3+5x^4-x^5))` -/
def P6160954427871141894.Spec : Prop :=
  ∀ n, P6160954427871141894.a n = A220436 n

end A220436

/-! ## A220436.P11457498610438831344

`Δ[Δ[A038990(n)]]²`
-/

namespace A220436.P11457498610438831344
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038990 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A220436.P11457498610438831344

namespace A220436

/-- `Δ[Δ[A038990(n)]]²` -/
def P11457498610438831344.Spec : Prop :=
  ∀ n, P11457498610438831344.a n = A220436 n

end A220436

/-! ## A220436.P10674165240226248423

`Δ[A061647(n+1)]²`
-/

namespace A220436.P10674165240226248423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061647 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A220436.P10674165240226248423

namespace A220436

/-- `Δ[A061647(n+1)]²` -/
def P10674165240226248423.Spec : Prop :=
  ∀ n, P10674165240226248423.a n = A220436 n

end A220436

/-! ## A220436.P5538416578159877991

`Δ[2*A110035(n)]²`
-/

namespace A220436.P5538416578159877991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A110035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A220436.P5538416578159877991

namespace A220436

/-- `Δ[2*A110035(n)]²` -/
def P5538416578159877991.Spec : Prop :=
  ∀ n, P5538416578159877991.a n = A220436 n

end A220436

/-! ## A220436.P2037181875177780453

`record[lcm(2, A293411(n))²]`
-/

namespace A220436.P2037181875177780453
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A293411 n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220436.P2037181875177780453

namespace A220436

/-- `record[lcm(2, A293411(n))²]` -/
def P2037181875177780453.Spec : Prop :=
  ∀ n, (P2037181875177780453.a n : ℤ) = A220436 n

end A220436

/-! ## A220436.P3709269789732397576

`(2*A293411(2*n))²`
-/

namespace A220436.P3709269789732397576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * A293411 (2 * n)) ^ 2

end

end A220436.P3709269789732397576

namespace A220436

/-- `(2*A293411(2*n))²` -/
def P3709269789732397576.Spec : Prop :=
  ∀ n, P3709269789732397576.a n = A220436 n

end A220436

/-! ## A220436.P12771264317606611702

`Δ[2*A110034(n+1)]²`
-/

namespace A220436.P12771264317606611702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A110034 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A220436.P12771264317606611702

namespace A220436

/-- `Δ[2*A110034(n+1)]²` -/
def P12771264317606611702.Spec : Prop :=
  ∀ n, P12771264317606611702.a n = A220436 n

end A220436

/-! ## A220436.P17493104975982874000

`(∑[∑[(2*A000045(n))²]]+2)²`
-/

namespace A220436.P17493104975982874000
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * A000045 n) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + 2) ^ 2

end

end A220436.P17493104975982874000

namespace A220436

/-- `(∑[∑[(2*A000045(n))²]]+2)²` -/
def P17493104975982874000.Spec : Prop :=
  ∀ n, P17493104975982874000.a n = A220436 n

end A220436

/-! ## A220436.P1402012606437327393

`round((2/ϕ*A000045(n+2))²)²`
-/

namespace A220436.P1402012606437327393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 / Real.goldenRatio * (A000045 (n + 2) : ℝ)) ^ 2) ^ 2

end

end A220436.P1402012606437327393

namespace A220436

/-- `round((2/ϕ*A000045(n+2))²)²` -/
def P1402012606437327393.Spec : Prop :=
  ∀ n, P1402012606437327393.a n = A220436 n

end A220436

/-! ## A220436.P2814892922428075225

`(A048575(n)+A007598(n))²`
-/

namespace A220436.P2814892922428075225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A048575 n + A007598 n) ^ 2

end

end A220436.P2814892922428075225

namespace A220436

/-- `(A048575(n)+A007598(n))²` -/
def P2814892922428075225.Spec : Prop :=
  ∀ n, P2814892922428075225.a n = A220436 n

end A220436

/-! ## A220436.P131934625100091683

`(A246640(n)+A080097(n))²`
-/

namespace A220436.P131934625100091683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A246640 n + A080097 n) ^ 2

end

end A220436.P131934625100091683

namespace A220436

/-- `(A246640(n)+A080097(n))²` -/
def P131934625100091683.Spec : Prop :=
  ∀ n, P131934625100091683.a n = A220436 n

end A220436

/-! ## A220436.P10816246065954007327

`(A048575(n)+A000045(n)²)²`
-/

namespace A220436.P10816246065954007327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A048575 n + A000045 n ^ 2) ^ 2

end

end A220436.P10816246065954007327

namespace A220436

/-- `(A048575(n)+A000045(n)²)²` -/
def P10816246065954007327.Spec : Prop :=
  ∀ n, P10816246065954007327.a n = A220436 n

end A220436

/-! ## A220436.P7644447441130111928

`(A007598(n)+A001519(n+2))²`
-/

namespace A220436.P7644447441130111928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A007598 n + A001519 (n + 2)) ^ 2

end

end A220436.P7644447441130111928

namespace A220436

/-- `(A007598(n)+A001519(n+2))²` -/
def P7644447441130111928.Spec : Prop :=
  ∀ n, P7644447441130111928.a n = A220436 n

end A220436

/-! ## A220436.P16986162251182210094

`(A005248(n+1)-A007598(n+1))²`
-/

namespace A220436.P16986162251182210094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A005248 (n + 1) - A007598 (n + 1)) ^ 2

end

end A220436.P16986162251182210094

namespace A220436

/-- `(A005248(n+1)-A007598(n+1))²` -/
def P16986162251182210094.Spec : Prop :=
  ∀ n, P16986162251182210094.a n = A220436 n

end A220436

/-! ## A220436.P8031514493710177502

`(A061647(n+1)-A061647(n+2))²`
-/

namespace A220436.P8031514493710177502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A061647 (n + 1) - A061647 (n + 2)) ^ 2

end

end A220436.P8031514493710177502

namespace A220436

/-- `(A061647(n+1)-A061647(n+2))²` -/
def P8031514493710177502.Spec : Prop :=
  ∀ n, P8031514493710177502.a n = A220436 n

end A220436

/-!
# A220437: Number of domino tilings of a cross whose center is a 4 X 4 square and in which each of the four arms has length n.

The programs for A220437, the canonical program `A220437.P7867160662818118200` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220437 has offset 0).

The definition of A220437 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A220437.P7867160662818118200

`ogf((6-2x-10x^2+26x^3-22x^4-4x^5+4x^6)/(1-5x-35x^2+67x^3+145x^4-145x^5-67x^6+35x^7+5x^8-x^9))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220437

/-- `ogf((6-2x-10x^2+26x^3-22x^4-4x^5+4x^6)/(1-5x-35x^2+67x^3+145x^4-145x^5-67x^6+35x^7+5x^8-x^9))` -/
def P7867160662818118200.Spec : Prop :=
  ∀ n, P7867160662818118200.a n = A220437 n

theorem P7867160662818118200.correct : P7867160662818118200.Spec := by
  intro n
  simp only [A220437]

end A220437

/-! ## A220437.P4014791815293042988

`2*A220438(n)`
-/

namespace A220437.P4014791815293042988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A220438 n

end

end A220437.P4014791815293042988

namespace A220437

/-- `2*A220438(n)` -/
def P4014791815293042988.Spec : Prop :=
  ∀ n, P4014791815293042988.a n = A220437 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4014791815293042988.correct : P4014791815293042988.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A220437, Nat.add_sub_cancel, A220437.P4014791815293042988.a, A220437.P7867160662818118200.a, A220438, A220438.P14158967839258941875.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [6, -2, -10, 26, -22, -4, 4] [1, -5, -35, 67, 145, -145, -67, 35, 5, -1] [1] [1, -5, -35, 67, 145, -145, -67, 35, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [3, -1, -5, 13, -11, -2, 2] [1, -5, -35, 67, 145, -145, -67, 35, 5, -1] [1] [1, -5, -35, 67, 145, -145, -67, 35, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A220437

/-! ## A220437.P2707469608510674350

`A220438(n)+record[A220438(A002262(n))]`
-/

namespace A220437.P2707469608510674350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220438 (A002262 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220438 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220437.P2707469608510674350

namespace A220437

/-- `A220438(n)+record[A220438(A002262(n))]` -/
def P2707469608510674350.Spec : Prop :=
  ∀ n, P2707469608510674350.a n = A220437 n

end A220437

/-! ## A220437.P11445901996275105584

`A220438(n)+A220438(n)%A220442(n)`
-/

namespace A220437.P11445901996275105584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220438 n + Int.tmod (A220438 n) (A220442 n)

end

end A220437.P11445901996275105584

namespace A220437

/-- `A220438(n)+A220438(n)%A220442(n)` -/
def P11445901996275105584.Spec : Prop :=
  ∀ n, P11445901996275105584.a n = A220437 n

end A220437

/-!
# A220438: a(n) = A220437(n)/2.

The programs for A220438, the canonical program `A220438.P14158967839258941875` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220438 has offset 0).

The definition of A220438 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A220438.P14158967839258941875

`ogf((3-x-5x^2+13x^3-11x^4-2x^5+2x^6)/(1-5x-35x^2+67x^3+145x^4-145x^5-67x^6+35x^7+5x^8-x^9))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220438

/-- `ogf((3-x-5x^2+13x^3-11x^4-2x^5+2x^6)/(1-5x-35x^2+67x^3+145x^4-145x^5-67x^6+35x^7+5x^8-x^9))` -/
def P14158967839258941875.Spec : Prop :=
  ∀ n, P14158967839258941875.a n = A220438 n

theorem P14158967839258941875.correct : P14158967839258941875.Spec := by
  intro n
  simp only [A220438]

end A220438

/-! ## A220438.P6360179959433173805

`A220437(n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A220438.P6360179959433173805
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220437 n : ℚ) / 2

end

end A220438.P6360179959433173805

namespace A220438

/-- `A220437(n)/2` -/
def P6360179959433173805.Spec : Prop :=
  ∀ n, P6360179959433173805.a n = (A220438 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P6360179959433173805.correct : P6360179959433173805.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A220438, Nat.add_sub_cancel, A220438.P6360179959433173805.a, A220438.P14158967839258941875.a, A220437, A220437.P7867160662818118200.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [3, -1, -5, 13, -11, -2, 2] [1, -5, -35, 67, 145, -145, -67, 35, 5, -1] [1] [1, -5, -35, 67, 145, -145, -67, 35, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [6, -2, -10, 26, -22, -4, 4] [1, -5, -35, 67, 145, -145, -67, 35, 5, -1] [1] [1, -5, -35, 67, 145, -145, -67, 35, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A220438

/-!
# A220440: The Deléglise-Nicolas function h_3(n).

The programs for A220440, there is no canonical definition to state claims against.
-/

/-! ## A220440.P1647485109410032691

`A159685(n+1)%A097723(A335514(n))`
-/

namespace A220440.P1647485109410032691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A159685 (n + 1)) (A097723 (A335514 n).toNat)

end

end A220440.P1647485109410032691

/-! ## A220440.P9029064611352034089

`A173068(A056630(n+1))`
-/

namespace A220440.P9029064611352034089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173068 (A056630 (n + 1)).toNat

end

end A220440.P9029064611352034089

/-! ## A220440.P3490498757637974919

`A112435(A146367(n+2))`
-/

namespace A220440.P3490498757637974919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112435 (A146367 (n + 2)).toNat

end

end A220440.P3490498757637974919

/-! ## A220440.P6935601854353290777

`A173068(A067957(n))`
-/

namespace A220440.P6935601854353290777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173068 (A067957 n).toNat

end

end A220440.P6935601854353290777

/-! ## A220440.P16077765460131261708

`A259225(A048012(n+1))`
-/

namespace A220440.P16077765460131261708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259225 (A048012 (n + 1)).toNat

end

end A220440.P16077765460131261708

/-!
# A220442: a(n) = 3^n + 6^n + 9^n + 12^n.

The programs for A220442, the canonical program `A220442.P9979062060286451147` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220442 has offset 0).

The definition of A220442 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3^n+6^n+9^n+12^n` (program `A220442.P9979062060286451147`, by `A220442.P9979062060286451147.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A220442.P9979062060286451147

`3^n+6^n+9^n+12^n`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220442

/-- `3^n+6^n+9^n+12^n` -/
def P9979062060286451147.Spec : Prop :=
  ∀ n, (P9979062060286451147.a n : ℤ) = A220442 n

theorem P9979062060286451147.correct : P9979062060286451147.Spec := by
  intro n
  simp only [A220442]

end A220442

/-! ## A220442.P18215636479166679490

`3^n*A001551(n)`
-/

namespace A220442.P18215636479166679490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A001551 n

end

end A220442.P18215636479166679490

namespace A220442

/-- `3^n*A001551(n)` -/
def P18215636479166679490.Spec : Prop :=
  ∀ n, P18215636479166679490.a n = A220442 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18215636479166679490.correct : P18215636479166679490.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220442] [A220442.P18215636479166679490.a, A220442.P9979062060286451147.a] [A001551, A001551.P8158220615333084517.a]

end A220442

/-! ## A220442.P9498611598719111828

`2*A196836(n)*3^n`
-/

namespace A220442.P9498611598719111828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A196836 n * (3 ^ n : ℤ)

end

end A220442.P9498611598719111828

namespace A220442

/-- `2*A196836(n)*3^n` -/
def P9498611598719111828.Spec : Prop :=
  ∀ n, P9498611598719111828.a n = A220442 n

end A220442

/-! ## A220442.P1725869996922385491

`(A001550(n)+4^n)*3^n`
-/

namespace A220442.P1725869996922385491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001550 n + (4 ^ n : ℤ)) * (3 ^ n : ℤ)

end

end A220442.P1725869996922385491

namespace A220442

/-- `(A001550(n)+4^n)*3^n` -/
def P1725869996922385491.Spec : Prop :=
  ∀ n, P1725869996922385491.a n = A220442 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1725869996922385491.correct : P1725869996922385491.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220442] [A220442.P1725869996922385491.a, A220442.P9979062060286451147.a] [A001550, A001550.P5500954164040164324.a]

end A220442

/-! ## A220442.P5505561327020922039

`A008776(n)*A196836(n)`
-/

namespace A220442.P5505561327020922039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008776 n * A196836 n

end

end A220442.P5505561327020922039

namespace A220442

/-- `A008776(n)*A196836(n)` -/
def P5505561327020922039.Spec : Prop :=
  ∀ n, P5505561327020922039.a n = A220442 n

end A220442

/-! ## A220442.P13913839469372285244

`(A001576(n)+A000244(n))*A000244(n)`
-/

namespace A220442.P13913839469372285244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001576 n + A000244 n) * A000244 n

end

end A220442.P13913839469372285244

namespace A220442

/-- `(A001576(n)+A000244(n))*A000244(n)` -/
def P13913839469372285244.Spec : Prop :=
  ∀ n, P13913839469372285244.a n = A220442 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13913839469372285244.correct : P13913839469372285244.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220442] [A220442.P13913839469372285244.a, A220442.P9979062060286451147.a] [A000244, A000244.P17162167222172810417.a, A001576, A001576.P9239399266946801083.a]

end A220442

/-! ## A220442.P7495636880304248537

`(A001047(n)+A000051(n)²)*A000244(n)`
-/

namespace A220442.P7495636880304248537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001047 n + A000051 n ^ 2) * A000244 n

end

end A220442.P7495636880304248537

namespace A220442

/-- `(A001047(n)+A000051(n)²)*A000244(n)` -/
def P7495636880304248537.Spec : Prop :=
  ∀ n, P7495636880304248537.a n = A220442 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7495636880304248537.correct : P7495636880304248537.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220442] [A220442.P7495636880304248537.a, A220442.P9979062060286451147.a] [A000051, A000051.P14067217022188782580.a, A000244, A000244.P17162167222172810417.a, A001047, A001047.P13659031121335709313.a]

end A220442

/-!
# A220443: a(n) = Sum_{i=1..n} (3*i)^2.

The programs for A220443, the canonical program `A220443.P13166015038943470805` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220443 has offset 0).

The definition of A220443 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A220443.P1576668893862703135

`ogf((9x+9x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A220443.P1576668893862703135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 9, 9] [1, -4, 6, -4, 1] n

end

end A220443.P1576668893862703135

namespace A220443

/-- `ogf((9x+9x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P1576668893862703135.Spec : Prop :=
  ∀ n, P1576668893862703135.a n = A220443 n

/-- Found by the tactic `generating_function`. -/
theorem P1576668893862703135.correct : P1576668893862703135.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A220443, Nat.add_sub_cancel, A220443.P1576668893862703135.a, A220443.P13166015038943470805.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A220443

/-! ## A220443.P1397619777607158048

`3*n*(1+3*n+2*n²)/2`
-/

namespace A220443.P1397619777607158048
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * n * (1 + 3 * n + 2 * n ^ 2) : ℚ) / 2

end

end A220443.P1397619777607158048

namespace A220443

/-- `3*n*(1+3*n+2*n²)/2` -/
def P1397619777607158048.Spec : Prop :=
  ∀ n, P1397619777607158048.a n = (A220443 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P1397619777607158048.correct : P1397619777607158048.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A220443, Nat.add_sub_cancel, A220443.P1397619777607158048.a, A220443.P13166015038943470805.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A220443, Nat.add_sub_cancel, A220443.P1397619777607158048.a, A220443.P13166015038943470805.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A220443

/-! ## A220443.P13166015038943470805

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=9, a(2)=45, a(3)=126`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220443

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P13166015038943470805.Spec : Prop :=
  ∀ n, P13166015038943470805.a n = A220443 n

theorem P13166015038943470805.correct : P13166015038943470805.Spec := by
  intro n
  simp only [A220443]

end A220443

/-! ## A220443.P3525510880121883523

`3*A059270(n)`
-/

namespace A220443.P3525510880121883523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A059270 n

end

end A220443.P3525510880121883523

namespace A220443

/-- `3*A059270(n)` -/
def P3525510880121883523.Spec : Prop :=
  ∀ n, P3525510880121883523.a n = A220443 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3525510880121883523.correct : P3525510880121883523.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220443] [A220443.P3525510880121883523.a, A220443.P13166015038943470805.a] [A059270, A059270.P10030755250085824300.a]

end A220443

/-! ## A220443.P16156098016577746094

`A045943(n)*A005408(n)`
-/

namespace A220443.P16156098016577746094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045943 n * A005408 n

end

end A220443.P16156098016577746094

namespace A220443

/-- `A045943(n)*A005408(n)` -/
def P16156098016577746094.Spec : Prop :=
  ∀ n, P16156098016577746094.a n = A220443 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16156098016577746094.correct : P16156098016577746094.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220443] [A220443.P16156098016577746094.a, A220443.P13166015038943470805.a] [A005408, A005408.P17437947328870227736.a, A045943, A045943.P17051650107671239344.a]

end A220443

/-! ## A220443.P15337062526337072576

`lcm(3, ∑[(3*n)²])`
-/

namespace A220443.P15337062526337072576
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (3 * n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 3 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A220443.P15337062526337072576

namespace A220443

/-- `lcm(3, ∑[(3*n)²])` -/
def P15337062526337072576.Spec : Prop :=
  ∀ n, (P15337062526337072576.a n : ℤ) = A220443 n

end A220443

/-! ## A220443.P3631956478256799622

`Δ[C(n, 2)*3*∑[n]]`
-/

namespace A220443.P3631956478256799622
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 * (3 * (∑ j ∈ Finset.range (n + 1), f2 j))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A220443.P3631956478256799622

namespace A220443

/-- `Δ[C(n, 2)*3*∑[n]]` -/
def P3631956478256799622.Spec : Prop :=
  ∀ n, P3631956478256799622.a n = A220443 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P3631956478256799622.correct : P3631956478256799622.Spec := by
  sequence_tactic Tactics.offset_window_closers [A220443] [A220443.P3631956478256799622.f2, A220443.P3631956478256799622.f1, A220443.P3631956478256799622.a, A220443.P13166015038943470805.a] []

end A220443

/-! ## A220443.P8370561334102400083

`∑[∑[a(n-1)+18]]` with `a(0)=0, a(1)=9`
-/

namespace A220443.P8370561334102400083
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 9] fun n f2 =>
  f2 (n - 1) + 18

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220443.P8370561334102400083

namespace A220443

/-- `∑[∑[a(n-1)+18]]` -/
def P8370561334102400083.Spec : Prop :=
  ∀ n, (P8370561334102400083.a n : ℤ) = A220443 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8370561334102400083.correct : P8370561334102400083.Spec := by
  sequence_tactic Tactics.keepers_merged [A220443] [A220443.P8370561334102400083.f2, A220443.P8370561334102400083.f1, A220443.P8370561334102400083.a, A220443.P13166015038943470805.a] []

end A220443

/-! ## A220443.P8440757976085915317

`a(n-1)+(3*n)²` with `a(0)=0`
-/

namespace A220443.P8440757976085915317
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (3 * n) ^ 2

end

end A220443.P8440757976085915317

namespace A220443

/-- `a(n-1)+(3*n)²` -/
def P8440757976085915317.Spec : Prop :=
  ∀ n, (P8440757976085915317.a n : ℤ) = A220443 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8440757976085915317.correct : P8440757976085915317.Spec := by
  sequence_tactic Tactics.keepers_merged [A220443] [A220443.P8440757976085915317.a, A220443.P13166015038943470805.a] []

end A220443

/-! ## A220443.P18313022730614556684

`3*lcm(2*n+1, ∑[n])`
-/

namespace A220443.P18313022730614556684
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * Nat.lcm (2 * n + 1) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A220443.P18313022730614556684

namespace A220443

/-- `3*lcm(2*n+1, ∑[n])` -/
def P18313022730614556684.Spec : Prop :=
  ∀ n, (P18313022730614556684.a n : ℤ) = A220443 n

end A220443

/-! ## A220443.P6552515697314580774

`or(1, 2*n)*∑[3*n]`
-/

namespace A220443.P6552515697314580774
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 * n) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A220443.P6552515697314580774

namespace A220443

/-- `or(1, 2*n)*∑[3*n]` -/
def P6552515697314580774.Spec : Prop :=
  ∀ n, (P6552515697314580774.a n : ℤ) = A220443 n

end A220443

/-! ## A220443.P6745933885638482496

`xor(1, 2*n)*∑[3*n]`
-/

namespace A220443.P6745933885638482496
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 * n) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A220443.P6745933885638482496

namespace A220443

/-- `xor(1, 2*n)*∑[3*n]` -/
def P6745933885638482496.Spec : Prop :=
  ∀ n, (P6745933885638482496.a n : ℤ) = A220443 n

end A220443

/-! ## A220443.P14367858432687612848

`(2*n+1)*3*C(n+1, 2)`
-/

namespace A220443.P14367858432687612848
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * (3 * Nat.choose (n + 1) 2)

end

end A220443.P14367858432687612848

namespace A220443

/-- `(2*n+1)*3*C(n+1, 2)` -/
def P14367858432687612848.Spec : Prop :=
  ∀ n, (P14367858432687612848.a n : ℤ) = A220443 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14367858432687612848.correct : P14367858432687612848.Spec := by
  sequence_tactic Tactics.keepers_merged [A220443] [A220443.P14367858432687612848.a, A220443.P13166015038943470805.a] []

end A220443

/-! ## A220443.P11782957680092150180

`floor(a(n-1)+(3/n^(-1))²)` with `a(0)=0`
-/

namespace A220443.P11782957680092150180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(a (n - 1) : ℚ) + (3 / (n : ℚ) ^ (-1 : ℤ)) ^ 2⌋

end

end A220443.P11782957680092150180

namespace A220443

/-- `floor(a(n-1)+(3/n^(-1))²)` -/
def P11782957680092150180.Spec : Prop :=
  ∀ n, P11782957680092150180.a n = A220443 n

end A220443

/-! ## A220443.P5631635482482220270

`(2*n+1)*∑[3*n%(n+1)]`
-/

namespace A220443.P5631635482482220270
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (n % (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A220443.P5631635482482220270

namespace A220443

/-- `(2*n+1)*∑[3*n%(n+1)]` -/
def P5631635482482220270.Spec : Prop :=
  ∀ n, (P5631635482482220270.a n : ℤ) = A220443 n

end A220443

/-! ## A220443.P15624437634837307237

`(2*n+1)*∑[3*gcd(n, 2*n)]`
-/

namespace A220443.P15624437634837307237
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * Nat.gcd n (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A220443.P15624437634837307237

namespace A220443

/-- `(2*n+1)*∑[3*gcd(n, 2*n)]` -/
def P15624437634837307237.Spec : Prop :=
  ∀ n, (P15624437634837307237.a n : ℤ) = A220443 n

end A220443

/-! ## A220443.P12701141387786995535

`(2*n+1)*∑[and(2*n+1, 2*n)+n]`
-/

namespace A220443.P12701141387786995535
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land (2 * n + 1) (2 * n) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A220443.P12701141387786995535

namespace A220443

/-- `(2*n+1)*∑[and(2*n+1, 2*n)+n]` -/
def P12701141387786995535.Spec : Prop :=
  ∀ n, (P12701141387786995535.a n : ℤ) = A220443 n

end A220443

/-! ## A220443.P15046713845849278795

`∑[A016766(n)]`
-/

namespace A220443.P15046713845849278795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016766 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220443.P15046713845849278795

namespace A220443

/-- `∑[A016766(n)]` -/
def P15046713845849278795.Spec : Prop :=
  ∀ n, P15046713845849278795.a n = A220443 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15046713845849278795.correct : P15046713845849278795.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220443] [A220443.P15046713845849278795.f1, A220443.P15046713845849278795.a, A220443.P13166015038943470805.a] [A016766, A016766.P3834823630241441293.a]

end A220443

/-! ## A220443.P10622761922945416629

`9*A000330(n)`
-/

namespace A220443.P10622761922945416629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A000330 n

end

end A220443.P10622761922945416629

namespace A220443

/-- `9*A000330(n)` -/
def P10622761922945416629.Spec : Prop :=
  ∀ n, P10622761922945416629.a n = A220443 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10622761922945416629.correct : P10622761922945416629.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220443] [A220443.P10622761922945416629.a, A220443.P13166015038943470805.a] [A000330, A000330.P6574240937923917945.a]

end A220443

/-! ## A220443.P12078791564348732918

`∑[A008585(n)²]`
-/

namespace A220443.P12078791564348732918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008585 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220443.P12078791564348732918

namespace A220443

/-- `∑[A008585(n)²]` -/
def P12078791564348732918.Spec : Prop :=
  ∀ n, P12078791564348732918.a n = A220443 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12078791564348732918.correct : P12078791564348732918.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220443] [A220443.P12078791564348732918.f1, A220443.P12078791564348732918.a, A220443.P13166015038943470805.a] [A008585, A008585.P13732812384316341435.a]

end A220443

/-!
# A220445: Total number of cells in the stacky fan A_n^tr.

The programs for A220445, there is no canonical definition to state claims against.
-/

/-! ## A220445.P9726304563937009571

`∑[A240578(n)+A071882(n+1)]`
-/

namespace A220445.P9726304563937009571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240578 n + A071882 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220445.P9726304563937009571

/-!
# A220447: Define sequence x(n) by x(1)=1, thereafter x(n) = (x(n-1)+n)/(1-n*x(n-1)); sequence gives denominator(x(n)).

The programs for A220447, there is no canonical definition to state claims against.
-/

/-! ## A220447.P1383526366913078254

`A215803(A000288(n))`
-/

namespace A220447.P1383526366913078254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215803 (A000288 n).toNat

end

end A220447.P1383526366913078254

/-! ## A220447.P916079771924962037

`A319627(∑[A294469(n)])`
-/

namespace A220447.P916079771924962037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294469 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319627 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A220447.P916079771924962037

/-! ## A220447.P5986320501240859559

`A106621(abs(A105750(n+1)))`
-/

namespace A220447.P5986320501240859559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106621 |A105750 (n + 1)|.toNat

end

end A220447.P5986320501240859559

/-!
# A220449: Define u(n) as in A220448; then a(1)=1, thereafter a(n) = u(n)*a(n-1).

The programs for A220449, there is no canonical definition to state claims against.
-/

/-! ## A220449.P3921492417920079836

`(-1)^n*A105750(n+1)`
-/

namespace A220449.P3921492417920079836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A105750 (n + 1)

end

end A220449.P3921492417920079836

/-! ## A220449.P6785041149908192862

`A105750(1+n)/A033999(n)`
-/

namespace A220449.P6785041149908192862
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A105750 (1 + n) : ℚ) / (A033999 n : ℚ)

end

end A220449.P6785041149908192862

/-! ## A220449.P13269844336574027024

`A105750(n+1)/A008836(A318431(n))`
-/

namespace A220449.P13269844336574027024
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A105750 (n + 1) : ℚ) / (A008836 (A318431 n).toNat : ℚ)

end

end A220449.P13269844336574027024

/-!
# A220452: Number of unordered full binary trees with labels from a set of n labels.

The programs for A220452, there is no canonical definition to state claims against.
-/

/-! ## A220452.P8068507912214566431

`2*n*(a(n-1)-a(n-2))+1` with `a(0)=1, a(1)=3`
-/

namespace A220452.P8068507912214566431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * ((n : ℤ) * (a (n - 1) - a (n - 2))) + 1

end

end A220452.P8068507912214566431

/-! ## A220452.P2358575461156993437

`1-2*n*(a(n-2)-a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A220452.P2358575461156993437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  1 - 2 * ((n : ℤ) * (a (n - 2) - a (n - 1)))

end

end A220452.P2358575461156993437

/-! ## A220452.P948234710334745365

`∑[A084262(n)]`
-/

namespace A220452.P948234710334745365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220452.P948234710334745365

/-! ## A220452.P10073558514701549315

`∑[abs(Δ[A055142(n)])]`
-/

namespace A220452.P10073558514701549315
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055142 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220452.P10073558514701549315

/-! ## A220452.P7525438759057227571

`record[abs(Δ[A055141(n)])]`
-/

namespace A220452.P7525438759057227571
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055141 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220452.P7525438759057227571

/-! ## A220452.P371580555973202827

`1-A055142(n+1)`
-/

namespace A220452.P371580555973202827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A055142 (n + 1)

end

end A220452.P371580555973202827

/-! ## A220452.P8539395095744704466

`1-A055141(∑[n+1])`
-/

namespace A220452.P8539395095744704466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A055141 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A220452.P8539395095744704466

/-! ## A220452.P18372086385295595720

`record[1-A055141(n+1)]`
-/

namespace A220452.P18372086385295595720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A055141 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220452.P18372086385295595720

/-! ## A220452.P9194032269576297542

`lcm(A033999(n+1), A055142(n+1))+1`
-/

namespace A220452.P9194032269576297542
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A033999 (n + 1)) (A055142 (n + 1)) + 1

end

end A220452.P9194032269576297542

/-!
# A220455: Number of ways to write n=x+y (x>0, y>0) with 3x-2, 3x+2 and 2xy+1 all prime.

The programs for A220455, there is no canonical definition to state claims against.
-/

/-! ## A220455.P11185432548280169299

`A324904(A325008(n+1)*A325107(n))`
-/

namespace A220455.P11185432548280169299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324904 (A325008 (n + 1) * A325107 n).toNat

end

end A220455.P11185432548280169299

/-! ## A220455.P1129987813672941552

`A319995(A136396(n)+A033484(n))`
-/

namespace A220455.P1129987813672941552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319995 (A136396 n + A033484 n).toNat

end

end A220455.P1129987813672941552

/-! ## A220455.P6184758366613256306

`A083894(A332844(Δ[A192707(n+1)]))`
-/

namespace A220455.P6184758366613256306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192707 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083894 (A332844 (f1 (n + 1) - f1 n).toNat).toNat

end

end A220455.P6184758366613256306

/-! ## A220455.P15972608063712662357

`A194591(A247661(n)+A247633(n+1))`
-/

namespace A220455.P15972608063712662357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194591 (A247661 n + A247633 (n + 1)).toNat

end

end A220455.P15972608063712662357

/-! ## A220455.P4051596348000605053

`A003373(A333647(n))%A003990(n+1)`
-/

namespace A220455.P4051596348000605053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003373 (A333647 n).toNat) (A003990 (n + 1))

end

end A220455.P4051596348000605053

/-!
# A220456: Equals one maps: number of nX2 binary arrays indicating the locations of corresponding elements equal to exactly one of their horizontal, vertical and antidiagonal neighbors in a random 0..1 nX2 array.

The programs for A220456, there is no canonical definition to state claims against.
-/

/-! ## A220456.P9912626668173096273

`A220461(∑[1+n]+2)`
-/

namespace A220456.P9912626668173096273
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220461 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A220456.P9912626668173096273

/-! ## A220456.P4300860859221836061

`record[A010054(n)*A220461(n+2)]`
-/

namespace A220456.P4300860859221836061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A220461 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220456.P4300860859221836061

/-! ## A220456.P9880230029648634400

`record[A220461(Δ[A003453(n+5)])]`
-/

namespace A220456.P9880230029648634400
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220461 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220456.P9880230029648634400

/-! ## A220456.P9974196469923518555

`record[A220461(record[A338434(3*n+5)])]`
-/

namespace A220456.P9974196469923518555
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338434 (3 * n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220461 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220456.P9974196469923518555

/-!
# A220457: Equals one maps: number of n X 3 binary arrays indicating the locations of corresponding elements equal to exactly one of their horizontal, vertical and antidiagonal neighbors in a random 0..1 n X 3 array.

The programs for A220457, there is no canonical definition to state claims against.
-/

/-! ## A220457.P10808503811458058114

`A220461(∑[n+2]+4)`
-/

namespace A220457.P10808503811458058114
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220461 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A220457.P10808503811458058114

/-!
# A220458: Equals one maps: number of n X 4 binary arrays indicating the locations of corresponding elements equal to exactly one of their horizontal, vertical and antidiagonal neighbors in a random 0..1 n X 4 array.

The programs for A220458, there is no canonical definition to state claims against.
-/

/-! ## A220458.P3970946024146139312

`A220461(C(n+4, 2)+4)`
-/

namespace A220458.P3970946024146139312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220461 (Nat.choose (n + 4) 2 + 4)

end

end A220458.P3970946024146139312

/-!
# A220459: Equals one maps: number of nX5 binary arrays indicating the locations of corresponding elements equal to exactly one of their horizontal, vertical and antidiagonal neighbors in a random 0..1 nX5 array.

The programs for A220459, there is no canonical definition to state claims against.
-/

/-! ## A220459.P17683124747310512050

`A220461(∑[n+4]+11)`
-/

namespace A220459.P17683124747310512050
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220461 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A220459.P17683124747310512050

/-!
# A220460: Equals one maps: number of nX6 binary arrays indicating the locations of corresponding elements equal to exactly one of their horizontal, vertical and antidiagonal neighbors in a random 0..1 nX6 array.

The programs for A220460, there is no canonical definition to state claims against.
-/

/-! ## A220460.P15884349608269990845

`A220461(A374007(n+1))`
-/

namespace A220460.P15884349608269990845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220461 (A374007 (n + 1)).toNat

end

end A220460.P15884349608269990845

/-!
# A220462: Chebyshev numbers C_v(n) for v=3/2: a(n) is the smallest number such that if x>=a(n), then theta(x)-theta(2*x/3)>=n*log(x), where theta(x) = sum_{prime p<=x} log p.

The programs for A220462, there is no canonical definition to state claims against.
-/

/-! ## A220462.P12065099195343291646

`A106951(n+3)-A035215(A254030(n))`
-/

namespace A220462.P12065099195343291646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106951 (n + 3) - A035215 (A254030 n).toNat

end

end A220462.P12065099195343291646

/-!
# A220464: Reverse reluctant sequence of reluctant sequence A002260.

The programs for A220464, the canonical program `A220464.P617436510485413338` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220464 has offset 1).

The definition of A220464 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A220464.P18362063035472385937

`A002260(row(n)+1-col(n))`
-/

namespace A220464.P18362063035472385937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (SequenceMachineLib.triRow n + 1 - SequenceMachineLib.triCol n)

end

end A220464.P18362063035472385937

namespace A220464

/-- `A002260(row(n)+1-col(n))` -/
def P18362063035472385937.Spec : Prop :=
  ∀ n, P18362063035472385937.a n = A220464 (n + 1)

end A220464

/-! ## A220464.P617436510485413338

`A002260(A004736(n+1))`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A220464

/-- `A002260(A004736(n+1))` -/
def P617436510485413338.Spec : Prop :=
  ∀ n, P617436510485413338.a n = A220464 (n + 1)

theorem P617436510485413338.correct : P617436510485413338.Spec := by
  intro n
  simp only [A220464, Nat.add_sub_cancel]

end A220464

/-! ## A220464.P11786970183417444712

`1+col(row(n)-col(n))`
-/

namespace A220464.P11786970183417444712
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.triCol ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat

end

end A220464.P11786970183417444712

namespace A220464

/-- `1+col(row(n)-col(n))` -/
def P11786970183417444712.Spec : Prop :=
  ∀ n, (P11786970183417444712.a n : ℤ) = A220464 (n + 1)

end A220464

/-! ## A220464.P6723984362035831279

`val(2*2^col(row(n)-col(n)), 2)`
-/

namespace A220464.P6723984362035831279
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (2 * 2 ^ SequenceMachineLib.triCol ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat) 2

end

end A220464.P6723984362035831279

namespace A220464

/-- `val(2*2^col(row(n)-col(n)), 2)` -/
def P6723984362035831279.Spec : Prop :=
  ∀ n, (P6723984362035831279.a n : ℤ) = A220464 (n + 1)

end A220464

/-! ## A220464.P7001320982425242309

`col(C(comp[∑[n]]-n, 2)-1-n)+1`
-/

namespace A220464.P7001320982425242309
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - 1 - (n : ℤ)).toNat + 1

end

end A220464.P7001320982425242309

namespace A220464

/-- `col(C(comp[∑[n]]-n, 2)-1-n)+1` -/
def P7001320982425242309.Spec : Prop :=
  ∀ n, (P7001320982425242309.a n : ℤ) = A220464 (n + 1)

end A220464

/-! ## A220464.P15173439941567181745

`col(C(floor(3/2+sqrt(2*(n+1))), 2)-(n+1))+1`
-/

namespace A220464.P15173439941567181745
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol ((Nat.choose ⌊((3 : ℚ) / 2 : ℝ) + Real.sqrt (2 * (n + 1) : ℝ)⌋.toNat 2 : ℤ) - (n + 1 : ℤ)).toNat + 1

end

end A220464.P15173439941567181745

namespace A220464

/-- `col(C(floor(3/2+sqrt(2*(n+1))), 2)-(n+1))+1` -/
def P15173439941567181745.Spec : Prop :=
  ∀ n, (P15173439941567181745.a n : ℤ) = A220464 (n + 1)

end A220464

/-! ## A220464.P13013764180956127715

`col(A025581(n))+1`
-/

namespace A220464.P13013764180956127715
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (A025581 n).toNat + 1

end

end A220464.P13013764180956127715

namespace A220464

/-- `col(A025581(n))+1` -/
def P13013764180956127715.Spec : Prop :=
  ∀ n, (P13013764180956127715.a n : ℤ) = A220464 (n + 1)

end A220464

/-! ## A220464.P5545502023262724489

`col(log2(A130321(n)))+1`
-/

namespace A220464.P5545502023262724489
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.roundAway (Real.logb 2 (A130321 n : ℝ))).toNat + 1

end

end A220464.P5545502023262724489

namespace A220464

/-- `col(log2(A130321(n)))+1` -/
def P5545502023262724489.Spec : Prop :=
  ∀ n, (P5545502023262724489.a n : ℤ) = A220464 (n + 1)

end A220464

/-! ## A220464.P5721995100985388946

`A002262(C(comp[∑[n]]-n, 2)-(n+1))+1`
-/

namespace A220464.P5721995100985388946
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - (n + 1)) + 1

end

end A220464.P5721995100985388946

namespace A220464

/-- `A002262(C(comp[∑[n]]-n, 2)-(n+1))+1` -/
def P5721995100985388946.Spec : Prop :=
  ∀ n, P5721995100985388946.a n = A220464 (n + 1)

end A220464

/-! ## A220464.P10847432535760796563

`A057555(A099375(n))`
-/

namespace A220464.P10847432535760796563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057555 (A099375 n).toNat

end

end A220464.P10847432535760796563

namespace A220464

/-- `A057555(A099375(n))` -/
def P10847432535760796563.Spec : Prop :=
  ∀ n, P10847432535760796563.a n = A220464 (n + 1)

end A220464

/-! ## A220464.P7784191635362118970

`A002262(log2(A130321(n)))+1`
-/

namespace A220464.P7784191635362118970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (SequenceMachineLib.roundAway (Real.logb 2 (A130321 n : ℝ))).toNat + 1

end

end A220464.P7784191635362118970

namespace A220464

/-- `A002262(log2(A130321(n)))+1` -/
def P7784191635362118970.Spec : Prop :=
  ∀ n, P7784191635362118970.a n = A220464 (n + 1)

end A220464

/-! ## A220464.P12956482282488553471

`A057058(A064578(A057059(A064578(n+1))))`
-/

namespace A220464.P12956482282488553471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057058 (A064578 (A057059 (A064578 (n + 1)).toNat).toNat).toNat

end

end A220464.P12956482282488553471

namespace A220464

/-- `A057058(A064578(A057059(A064578(n+1))))` -/
def P12956482282488553471.Spec : Prop :=
  ∀ n, P12956482282488553471.a n = A220464 (n + 1)

end A220464

/-! ## A220464.P10206116352276196335

`A220280(A278818(n))`
-/

namespace A220464.P10206116352276196335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220280 (A278818 n).toNat

end

end A220464.P10206116352276196335

namespace A220464

/-- `A220280(A278818(n))` -/
def P10206116352276196335.Spec : Prop :=
  ∀ n, P10206116352276196335.a n = A220464 (n + 1)

end A220464

/-! ## A220464.P9891765291366349406

`A087467(A087465(A087466(A087468(n))))`
-/

namespace A220464.P9891765291366349406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087467 (A087465 (A087466 (A087468 n).toNat).toNat).toNat

end

end A220464.P9891765291366349406

namespace A220464

/-- `A087467(A087465(A087466(A087468(n))))` -/
def P9891765291366349406.Spec : Prop :=
  ∀ n, P9891765291366349406.a n = A220464 (n + 1)

end A220464

/-! ## A220464.P15784693317504820539

`A074294(A253515(2*n+1))/2`
-/

namespace A220464.P15784693317504820539
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074294 (A253515 (2 * n + 1)).toNat : ℚ) / 2

end

end A220464.P15784693317504820539

namespace A220464

/-- `A074294(A253515(2*n+1))/2` -/
def P15784693317504820539.Spec : Prop :=
  ∀ n, P15784693317504820539.a n = (A220464 (n + 1) : ℚ)

end A220464

/-! ## A220464.P2605828056204681713

`A263275(A263255(A263254(A263256(n))))`
-/

namespace A220464.P2605828056204681713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263275 (A263255 (A263254 (A263256 n).toNat).toNat).toNat

end

end A220464.P2605828056204681713

namespace A220464

/-- `A263275(A263255(A263254(A263256(n))))` -/
def P2605828056204681713.Spec : Prop :=
  ∀ n, P2605828056204681713.a n = A220464 (n + 1)

end A220464

/-! ## A220464.P555669694773100953

`A181118(A212012(n+1))`
-/

namespace A220464.P555669694773100953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181118 (A212012 (n + 1)).toNat

end

end A220464.P555669694773100953

namespace A220464

/-- `A181118(A212012(n+1))` -/
def P555669694773100953.Spec : Prop :=
  ∀ n, P555669694773100953.a n = A220464 (n + 1)

end A220464

/-! ## A220464.P12505806019385710446

`A003603(A035513(A003603(A083412(n))))`
-/

namespace A220464.P12505806019385710446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003603 (A035513 (A003603 (A083412 n).toNat).toNat).toNat

end

end A220464.P12505806019385710446

namespace A220464

/-- `A003603(A035513(A003603(A083412(n))))` -/
def P12505806019385710446.Spec : Prop :=
  ∀ n, P12505806019385710446.a n = A220464 (n + 1)

end A220464

/-!
# A220465: Reverse reluctant sequence of reverse reluctant sequence A004736.

The programs for A220465, the canonical program `A220465.P11455344750540427665` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220465 has offset 1).

The definition of A220465 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A220465.P229781275255933759

`A004736(row(n)+1-col(n))`
-/

namespace A220465.P229781275255933759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (SequenceMachineLib.triRow n + 1 - SequenceMachineLib.triCol n)

end

end A220465.P229781275255933759

namespace A220465

/-- `A004736(row(n)+1-col(n))` -/
def P229781275255933759.Spec : Prop :=
  ∀ n, P229781275255933759.a n = A220465 (n + 1)

end A220465

/-! ## A220465.P11455344750540427665

`A004736(A004736(n+1))`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A220465

/-- `A004736(A004736(n+1))` -/
def P11455344750540427665.Spec : Prop :=
  ∀ n, P11455344750540427665.a n = A220465 (n + 1)

theorem P11455344750540427665.correct : P11455344750540427665.Spec := by
  intro n
  simp only [A220465, Nat.add_sub_cancel]

end A220465

/-! ## A220465.P2855482973361468477

`A004736(1-col(n)+row(n))`
-/

namespace A220465.P2855482973361468477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (1 - (SequenceMachineLib.triCol n : ℤ) + (SequenceMachineLib.triRow n : ℤ)).toNat

end

end A220465.P2855482973361468477

namespace A220465

/-- `A004736(1-col(n)+row(n))` -/
def P2855482973361468477.Spec : Prop :=
  ∀ n, P2855482973361468477.a n = A220465 (n + 1)

end A220465

/-! ## A220465.P4682624703021085255

`1+A025581(row(n)-col(n))`
-/

namespace A220465.P4682624703021085255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A025581 (SequenceMachineLib.triRow n - SequenceMachineLib.triCol n)

end

end A220465.P4682624703021085255

namespace A220465

/-- `1+A025581(row(n)-col(n))` -/
def P4682624703021085255.Spec : Prop :=
  ∀ n, P4682624703021085255.a n = A220465 (n + 1)

end A220465

/-! ## A220465.P1864024312895395314

`log2(A130321(row(n)-col(n)))+1`
-/

namespace A220465.P1864024312895395314
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A130321 (SequenceMachineLib.triRow n - SequenceMachineLib.triCol n) : ℝ) + 1

end

end A220465.P1864024312895395314

namespace A220465

/-- `log2(A130321(row(n)-col(n)))+1` -/
def P1864024312895395314.Spec : Prop :=
  ∀ n, P1864024312895395314.a n = (A220465 (n + 1) : ℝ)

end A220465

/-! ## A220465.P14294227128205295070

`A025683(C(comp[∑[n]]-n, 2)-n)+1`
-/

namespace A220465.P14294227128205295070
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025683 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - n) + 1

end

end A220465.P14294227128205295070

namespace A220465

/-- `A025683(C(comp[∑[n]]-n, 2)-n)+1` -/
def P14294227128205295070.Spec : Prop :=
  ∀ n, P14294227128205295070.a n = A220465 (n + 1)

end A220465

/-! ## A220465.P3778130358457628389

`A025581(C(comp[∑[n]]-n, 2)-(n+1))+1`
-/

namespace A220465.P3778130358457628389
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - (n + 1)) + 1

end

end A220465.P3778130358457628389

namespace A220465

/-- `A025581(C(comp[∑[n]]-n, 2)-(n+1))+1` -/
def P3778130358457628389.Spec : Prop :=
  ∀ n, P3778130358457628389.a n = A220465 (n + 1)

end A220465

/-! ## A220465.P11998602409014141067

`A025581(A025581(n))+1`
-/

namespace A220465.P11998602409014141067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (A025581 n).toNat + 1

end

end A220465.P11998602409014141067

namespace A220465

/-- `A025581(A025581(n))+1` -/
def P11998602409014141067.Spec : Prop :=
  ∀ n, P11998602409014141067.a n = A220465 (n + 1)

end A220465

/-! ## A220465.P9910508639524904259

`A057555(A099375(n)+1)`
-/

namespace A220465.P9910508639524904259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057555 (A099375 n + 1).toNat

end

end A220465.P9910508639524904259

namespace A220465

/-- `A057555(A099375(n)+1)` -/
def P9910508639524904259.Spec : Prop :=
  ∀ n, P9910508639524904259.a n = A220465 (n + 1)

end A220465

/-! ## A220465.P17359584499096136834

`sqrt(A055461(sqrt(A055461(n+1))))`
-/

namespace A220465.P17359584499096136834
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A055461 (SequenceMachineLib.roundAway (Real.sqrt (A055461 (n + 1) : ℝ))).toNat : ℝ)

end

end A220465.P17359584499096136834

namespace A220465

/-- `sqrt(A055461(sqrt(A055461(n+1))))` -/
def P17359584499096136834.Spec : Prop :=
  ∀ n, P17359584499096136834.a n = (A220465 (n + 1) : ℝ)

end A220465

/-! ## A220465.P2268598955256450952

`log2(A090988(log2(A090988(n+1))))`
-/

namespace A220465.P2268598955256450952
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A090988 (SequenceMachineLib.roundAway (Real.logb 2 (A090988 (n + 1) : ℝ))).toNat : ℝ)

end

end A220465.P2268598955256450952

namespace A220465

/-- `log2(A090988(log2(A090988(n+1))))` -/
def P2268598955256450952.Spec : Prop :=
  ∀ n, P2268598955256450952.a n = (A220465 (n + 1) : ℝ)

end A220465

/-! ## A220465.P465896903404231936

`log2(A130321(log2(A130321(n))))+1`
-/

namespace A220465.P465896903404231936
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A130321 (SequenceMachineLib.roundAway (Real.logb 2 (A130321 n : ℝ))).toNat : ℝ) + 1

end

end A220465.P465896903404231936

namespace A220465

/-- `log2(A130321(log2(A130321(n))))+1` -/
def P465896903404231936.Spec : Prop :=
  ∀ n, P465896903404231936.a n = (A220465 (n + 1) : ℝ)

end A220465

/-! ## A220465.P9224501978125344330

`val(A043569(val(A043569(n+1), 2)), 2)`
-/

namespace A220465.P9224501978125344330
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A043569 (SequenceMachineLib.valuation (A043569 (n + 1)).toNat 2)).toNat 2

end

end A220465.P9224501978125344330

namespace A220465

/-- `val(A043569(val(A043569(n+1), 2)), 2)` -/
def P9224501978125344330.Spec : Prop :=
  ∀ n, (P9224501978125344330.a n : ℤ) = A220465 (n + 1)

end A220465

/-! ## A220465.P10264154862853599774

`val(A118586(val(A118586(n+1), 2)), 2)`
-/

namespace A220465.P10264154862853599774
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A118586 (SequenceMachineLib.valuation (A118586 (n + 1)).toNat 2)).toNat 2

end

end A220465.P10264154862853599774

namespace A220465

/-- `val(A118586(val(A118586(n+1), 2)), 2)` -/
def P10264154862853599774.Spec : Prop :=
  ∀ n, (P10264154862853599774.a n : ℤ) = A220465 (n + 1)

end A220465

/-! ## A220465.P370912435878664337

`A000005(A130321(A025581(n)))`
-/

namespace A220465.P370912435878664337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A130321 (A025581 n).toNat).toNat

end

end A220465.P370912435878664337

namespace A220465

/-- `A000005(A130321(A025581(n)))` -/
def P370912435878664337.Spec : Prop :=
  ∀ n, P370912435878664337.a n = A220465 (n + 1)

end A220465

/-! ## A220465.P17388923792908585258

`A002260(A038722(A002260(A038722(n+1))))`
-/

namespace A220465.P17388923792908585258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A038722 (A002260 (A038722 (n + 1)).toNat).toNat).toNat

end

end A220465.P17388923792908585258

namespace A220465

/-- `A002260(A038722(A002260(A038722(n+1))))` -/
def P17388923792908585258.Spec : Prop :=
  ∀ n, P17388923792908585258.a n = A220465 (n + 1)

end A220465

/-! ## A220465.P3688936879339264180

`A218828(A278818(n))`
-/

namespace A220465.P3688936879339264180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218828 (A278818 n).toNat

end

end A220465.P3688936879339264180

namespace A220465

/-- `A218828(A278818(n))` -/
def P3688936879339264180.Spec : Prop :=
  ∀ n, P3688936879339264180.a n = A220465 (n + 1)

end A220465

/-! ## A220465.P3330938193178443094

`A087467(A087468(A087466(A087468(n))))`
-/

namespace A220465.P3330938193178443094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087467 (A087468 (A087466 (A087468 n).toNat).toNat).toNat

end

end A220465.P3330938193178443094

namespace A220465

/-- `A087467(A087468(A087466(A087468(n))))` -/
def P3330938193178443094.Spec : Prop :=
  ∀ n, P3330938193178443094.a n = A220465 (n + 1)

end A220465

/-! ## A220465.P13133760981861091946

`A263274(A263255(A263254(A263256(n))))`
-/

namespace A220465.P13133760981861091946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263274 (A263255 (A263254 (A263256 n).toNat).toNat).toNat

end

end A220465.P13133760981861091946

namespace A220465

/-- `A263274(A263255(A263254(A263256(n))))` -/
def P13133760981861091946.Spec : Prop :=
  ∀ n, P13133760981861091946.a n = A220465 (n + 1)

end A220465

/-! ## A220465.P343904965263762173

`A035612(A035513(A003603(A083412(n))))`
-/

namespace A220465.P343904965263762173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035612 (A035513 (A003603 (A083412 n).toNat).toNat).toNat

end

end A220465.P343904965263762173

namespace A220465

/-- `A035612(A035513(A003603(A083412(n))))` -/
def P343904965263762173.Spec : Prop :=
  ∀ n, P343904965263762173.a n = A220465 (n + 1)

end A220465

/-!
# A220466: a((2*n-1)*2^p) = 4^p*(n-1) + 2^(p-1)*(1+2^p), p >= 0 and n >= 1.

The programs for A220466, the canonical program `A220466.P5608170771874935148` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220466 has offset 1).

The definition of A220466 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A220466.P5608170771874935148

`(n+2)/2*A060818(n+1)/A060818(n)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A220466

/-- `(n+2)/2*A060818(n+1)/A060818(n)` -/
def P5608170771874935148.Spec : Prop :=
  ∀ n, P5608170771874935148.a n = (A220466 (n + 1) : ℚ)

end A220466

/-! ## A220466.P13988587726908077074

`Δ[∑[(n+1)*and(n, -n)]/2]`
-/

namespace A220466.P13988587726908077074
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * Int.land (n : ℤ) (-(n : ℤ))

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220466.P13988587726908077074

namespace A220466

/-- `Δ[∑[(n+1)*and(n, -n)]/2]` -/
def P13988587726908077074.Spec : Prop :=
  ∀ n, P13988587726908077074.a n = (A220466 (n + 1) : ℚ)

end A220466

/-! ## A220466.P7146372967386163771

`2^(val(n+1, 2)-1)*(n+2)`
-/

namespace A220466.P7146372967386163771
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((SequenceMachineLib.valuation (n + 1) 2 : ℤ) - 1 : ℤ) * (n + 2 : ℚ)

end

end A220466.P7146372967386163771

namespace A220466

/-- `2^(val(n+1, 2)-1)*(n+2)` -/
def P7146372967386163771.Spec : Prop :=
  ∀ n, P7146372967386163771.a n = (A220466 (n + 1) : ℚ)

end A220466

/-! ## A220466.P4825886763156038123

`(n/2+1)*2^val(n+1, 2)`
-/

namespace A220466.P4825886763156038123
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℚ) / 2 + 1) * (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)

end

end A220466.P4825886763156038123

namespace A220466

/-- `(n/2+1)*2^val(n+1, 2)` -/
def P4825886763156038123.Spec : Prop :=
  ∀ n, P4825886763156038123.a n = (A220466 (n + 1) : ℚ)

end A220466

/-! ## A220466.P3845283844388551241

`lcm(n+2, 2^val(n+1, 2))/2`
-/

namespace A220466.P3845283844388551241
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (n + 2) (2 ^ SequenceMachineLib.valuation (n + 1) 2) : ℚ) / 2

end

end A220466.P3845283844388551241

namespace A220466

/-- `lcm(n+2, 2^val(n+1, 2))/2` -/
def P3845283844388551241.Spec : Prop :=
  ∀ n, P3845283844388551241.a n = (A220466 (n + 1) : ℚ)

end A220466

/-! ## A220466.P18322120631068949357

`(n+2)*(xor(n+1, n)+1)/4`
-/

namespace A220466.P18322120631068949357
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) * ((Nat.xor (n + 1) n + 1 : ℚ) / 4)

end

end A220466.P18322120631068949357

namespace A220466

/-- `(n+2)*(xor(n+1, n)+1)/4` -/
def P18322120631068949357.Spec : Prop :=
  ∀ n, P18322120631068949357.a n = (A220466 (n + 1) : ℚ)

end A220466

/-! ## A220466.P15797090062816337134

`and(1+n, -(1+n))/2*(n+2)`
-/

namespace A220466.P15797090062816337134
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (1 + n : ℤ) (-(1 + n : ℤ)) : ℚ) / 2 * (n + 2 : ℚ)

end

end A220466.P15797090062816337134

namespace A220466

/-- `and(1+n, -(1+n))/2*(n+2)` -/
def P15797090062816337134.Spec : Prop :=
  ∀ n, P15797090062816337134.a n = (A220466 (n + 1) : ℚ)

end A220466

/-! ## A220466.P7712696749602287850

`(n+1-and(n, n+1))*(n+2)/2`
-/

namespace A220466.P7712696749602287850
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) - (Nat.land n (n + 1) : ℤ) : ℚ) * ((n + 2 : ℚ) / 2)

end

end A220466.P7712696749602287850

namespace A220466

/-- `(n+1-and(n, n+1))*(n+2)/2` -/
def P7712696749602287850.Spec : Prop :=
  ∀ n, P7712696749602287850.a n = (A220466 (n + 1) : ℚ)

end A220466

/-! ## A220466.P14465798027670280990

`(n+2)/2*gcd(n+1, and(n, n+1))`
-/

namespace A220466.P14465798027670280990
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / 2 * (Nat.gcd (n + 1) (Nat.land n (n + 1)) : ℚ)

end

end A220466.P14465798027670280990

namespace A220466

/-- `(n+2)/2*gcd(n+1, and(n, n+1))` -/
def P14465798027670280990.Spec : Prop :=
  ∀ n, P14465798027670280990.a n = (A220466 (n + 1) : ℚ)

end A220466

/-! ## A220466.P3225743005429663959

`gcd(((n+2)*(3-n)²²)², ∑[n+1])`
-/

namespace A220466.P3225743005429663959
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (((n + 2 : ℤ) * ((3 - (n : ℤ)) ^ 2) ^ 2) ^ 2) ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A220466.P3225743005429663959

namespace A220466

/-- `gcd(((n+2)*(3-n)²²)², ∑[n+1])` -/
def P3225743005429663959.Spec : Prop :=
  ∀ n, (P3225743005429663959.a n : ℤ) = A220466 (n + 1)

end A220466

/-! ## A220466.P12831576173375446202

`(n+2)/ratio[A001316(n)]`
-/

namespace A220466.P12831576173375446202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / ((f1 (n + 1) : ℚ) / (f1 n : ℚ))

end

end A220466.P12831576173375446202

namespace A220466

/-- `(n+2)/ratio[A001316(n)]` -/
def P12831576173375446202.Spec : Prop :=
  ∀ n, P12831576173375446202.a n = (A220466 (n + 1) : ℚ)

end A220466

/-! ## A220466.P10068345920709316118

`∑[n+1]/A000265(n+1)`
-/

namespace A220466.P10068345920709316118
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (A000265 (n + 1) : ℚ)

end

end A220466.P10068345920709316118

namespace A220466

/-- `∑[n+1]/A000265(n+1)` -/
def P10068345920709316118.Spec : Prop :=
  ∀ n, P10068345920709316118.a n = (A220466 (n + 1) : ℚ)

end A220466

/-! ## A220466.P12093723254055890269

`∑[n+1]/(A153733(n)+1)`
-/

namespace A220466.P12093723254055890269
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (A153733 n + 1 : ℚ)

end

end A220466.P12093723254055890269

namespace A220466

/-- `∑[n+1]/(A153733(n)+1)` -/
def P12093723254055890269.Spec : Prop :=
  ∀ n, P12093723254055890269.a n = (A220466 (n + 1) : ℚ)

end A220466

/-! ## A220466.P1541772918897738974

`(n+2)/2*A006519(n+1)`
-/

namespace A220466.P1541772918897738974
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / 2 * (A006519 (n + 1) : ℚ)

end

end A220466.P1541772918897738974

namespace A220466

/-- `(n+2)/2*A006519(n+1)` -/
def P1541772918897738974.Spec : Prop :=
  ∀ n, P1541772918897738974.a n = (A220466 (n + 1) : ℚ)

end A220466

/-! ## A220466.P15596950178116361687

`(n+2)/2^A088705(n+1)`
-/

namespace A220466.P15596950178116361687
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (2 : ℚ) ^ (A088705 (n + 1) : ℤ)

end

end A220466.P15596950178116361687

namespace A220466

/-- `(n+2)/2^A088705(n+1)` -/
def P15596950178116361687.Spec : Prop :=
  ∀ n, P15596950178116361687.a n = (A220466 (n + 1) : ℚ)

end A220466

/-! ## A220466.P11682162070836750969

`A045896(n)/A259445(n+1)`
-/

namespace A220466.P11682162070836750969
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A045896 n : ℚ) / (A259445 (n + 1) : ℚ)

end

end A220466.P11682162070836750969

namespace A220466

/-- `A045896(n)/A259445(n+1)` -/
def P11682162070836750969.Spec : Prop :=
  ∀ n, P11682162070836750969.a n = (A220466 (n + 1) : ℚ)

end A220466

/-! ## A220466.P2547808089189996725

`lcm(A160467(n+1), A176743(n))`
-/

namespace A220466.P2547808089189996725
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A160467 (n + 1)) (A176743 n)

end

end A220466.P2547808089189996725

namespace A220466

/-- `lcm(A160467(n+1), A176743(n))` -/
def P2547808089189996725.Spec : Prop :=
  ∀ n, (P2547808089189996725.a n : ℤ) = A220466 (n + 1)

end A220466

/-! ## A220466.P9571335383631871031

`A145051(n+1)*A160467(n+1)`
-/

namespace A220466.P9571335383631871031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145051 (n + 1) * A160467 (n + 1)

end

end A220466.P9571335383631871031

namespace A220466

/-- `A145051(n+1)*A160467(n+1)` -/
def P9571335383631871031.Spec : Prop :=
  ∀ n, P9571335383631871031.a n = A220466 (n + 1)

end A220466

/-! ## A220466.P3695067146479744772

`A000217(n+1)/A171435(2*(n+1))`
-/

namespace A220466.P3695067146479744772
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000217 (n + 1) : ℚ) / (A171435 (2 * (n + 1)) : ℚ)

end

end A220466.P3695067146479744772

namespace A220466

/-- `A000217(n+1)/A171435(2*(n+1))` -/
def P3695067146479744772.Spec : Prop :=
  ∀ n, P3695067146479744772.a n = (A220466 (n + 1) : ℚ)

end A220466

/-! ## A220466.P6630639953605552839

`(A335063(n)+A001316(n))/A048896(n)`
-/

namespace A220466.P6630639953605552839
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A335063 n + A001316 n : ℚ) / (A048896 n : ℚ)

end

end A220466.P6630639953605552839

namespace A220466

/-- `(A335063(n)+A001316(n))/A048896(n)` -/
def P6630639953605552839.Spec : Prop :=
  ∀ n, P6630639953605552839.a n = (A220466 (n + 1) : ℚ)

end A220466

/-!
# A220468: Number of cyclotomic cosets of n mod 10.

The programs for A220468, the canonical program `A220468.P14074221413218189756` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220468 has offset 0).

The definition of A220468 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A220468.P14074221413218189756

`ogf((1+10x+2x^2+4x^3+3x^4+2x^5+5x^6+4x^7+2x^8+6x^9)/(1-x^10))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220468

/-- `ogf((1+10x+2x^2+4x^3+3x^4+2x^5+5x^6+4x^7+2x^8+6x^9)/(1-x^10))` -/
def P14074221413218189756.Spec : Prop :=
  ∀ n, P14074221413218189756.a n = A220468 n

theorem P14074221413218189756.correct : P14074221413218189756.Spec := by
  intro n
  simp only [A220468]

end A220468

/-!
# A220469: Fibonacci 14-step numbers, a(n) = a(n-1) + a(n-2) + ... + a(n-14).

The programs for A220469, the canonical program `A220469.P1230775658751959256` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220469 has offset 0).

The definition of A220469 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A220469.P1230775658751959256

`ogf((x-x^2)/(1-2x+x^15))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A220469

/-- `ogf((x-x^2)/(1-2x+x^15))` -/
def P1230775658751959256.Spec : Prop :=
  ∀ n, P1230775658751959256.a n = A220469 n

theorem P1230775658751959256.correct : P1230775658751959256.Spec := by
  intro n
  simp only [A220469]

end A220469

/-! ## A220469.P15226825598457390213

`A166444(n)+A030217(A121039(n+1))`
-/

namespace A220469.P15226825598457390213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166444 n + A030217 (A121039 (n + 1)).toNat

end

end A220469.P15226825598457390213

namespace A220469

/-- `A166444(n)+A030217(A121039(n+1))` -/
def P15226825598457390213.Spec : Prop :=
  ∀ n, P15226825598457390213.a n = A220469 n

end A220469

/-! ## A220469.P17533867583267284183

`A103517(a(n-1))-A004218(A322611(n+1))` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A220469.P17533867583267284183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  A103517 (a (n - 1)).toNat - A004218 (A322611 (n + 1)).toNat

end

end A220469.P17533867583267284183

namespace A220469

/-- `A103517(a(n-1))-A004218(A322611(n+1))` -/
def P17533867583267284183.Spec : Prop :=
  ∀ n, P17533867583267284183.a n = A220469 n

end A220469

/-! ## A220469.P4625854907704267500

`A166444(n)+A015815(A258602(3*n+5))*A033999(n)`
-/

namespace A220469.P4625854907704267500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166444 n + A015815 (A258602 (3 * n + 5)).toNat * A033999 n

end

end A220469.P4625854907704267500

namespace A220469

/-- `A166444(n)+A015815(A258602(3*n+5))*A033999(n)` -/
def P4625854907704267500.Spec : Prop :=
  ∀ n, P4625854907704267500.a n = A220469 n

end A220469

/-!
# A220470: Smallest order of a group with an irreducible complex representation of dimension n.

The programs for A220470, there is no canonical definition to state claims against.
-/

/-! ## A220470.P8450232218724201568

`(n+1)*A329524(n+1)`
-/

namespace A220470.P8450232218724201568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A329524 (n + 1)

end

end A220470.P8450232218724201568

/-! ## A220470.P7833599265387403389

`A329524(n+1)*A387051(n)`
-/

namespace A220470.P7833599265387403389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329524 (n + 1) * A387051 n

end

end A220470.P7833599265387403389

/-! ## A220470.P18336922534766335401

`fo[A060938(n+1)-1]+1`
-/

namespace A220470.P18336922534766335401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060938 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A220470.P18336922534766335401

/-! ## A220470.P16138360493228566522

`lcm(A029837(A171231(n)), A329524(n+1))`
-/

namespace A220470.P16138360493228566522
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A029837 (A171231 n).toNat) (A329524 (n + 1))

end

end A220470.P16138360493228566522

/-! ## A220470.P17205291702632554354

`(n+1)*(A319067(n+1)-A094518(A319079(n)))`
-/

namespace A220470.P17205291702632554354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A319067 (n + 1) - A094518 (A319079 n).toNat)

end

end A220470.P17205291702632554354

/-!
# A220471: Number of closed simply typable lambda-terms of size n with size 0 for the variables.

The programs for A220471, there is no canonical definition to state claims against.
-/

/-! ## A220471.P17410261901146816538

`A340698(∑[A327014(n)²])`
-/

namespace A220471.P17410261901146816538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327014 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340698 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A220471.P17410261901146816538

/-!
# A220473: T(n,k)=Number of idempotent n X n -k..k matrices of rank n-2.

The programs for A220473, there is no canonical definition to state claims against.
-/

/-! ## A220473.P11009999678100234499

`or(A101031(n), A335794(A101031(n)))`
-/

namespace A220473.P11009999678100234499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A101031 n) (A335794 (A101031 n).toNat)

end

end A220473.P11009999678100234499

/-!
# A220477: Total number of parts in all partitions of n with at least one distinct part.

The programs for A220477, the canonical program `A220477.P12886516549978802589` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A220477 has offset 1).

The definition of A220477 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A220477.P12886516549978802589

`A006128(n+1)-A000203(n+1)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A220477

/-- `A006128(n+1)-A000203(n+1)` -/
def P12886516549978802589.Spec : Prop :=
  ∀ n, P12886516549978802589.a n = A220477 (n + 1)

theorem P12886516549978802589.correct : P12886516549978802589.Spec := by
  intro n
  simp only [A220477, Nat.add_sub_cancel]

end A220477

/-! ## A220477.P15714658753536704872

`A006128(n+1)-∑{d}[n+1, #]`
-/

namespace A220477.P15714658753536704872
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006128 (n + 1) - ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ)

end

end A220477.P15714658753536704872

namespace A220477

/-- `A006128(n+1)-∑{d}[n+1, #]` -/
def P15714658753536704872.Spec : Prop :=
  ∀ n, P15714658753536704872.a n = A220477 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15714658753536704872.correct : P15714658753536704872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A220477] [A220477.P15714658753536704872.f1, A220477.P15714658753536704872.a, A220477.P12886516549978802589.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A006128, A006128.P752518303130217585.f1, A006128.P752518303130217585.a, A008284, A008284.P13080708486953753476.a]

end A220477

/-! ## A220477.P8020678412231991656

`∑[A138137(n+1)]-∑{d}[n+1, #]`
-/

namespace A220477.P8020678412231991656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138137 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((∑ d ∈ Nat.divisors (f2 n), d : ℕ) : ℤ)

end

end A220477.P8020678412231991656

namespace A220477

/-- `∑[A138137(n+1)]-∑{d}[n+1, #]` -/
def P8020678412231991656.Spec : Prop :=
  ∀ n, P8020678412231991656.a n = A220477 (n + 1)

end A220477

/-! ## A220477.P16857048402526639044

`A225596(n+1)-(∑{d}[n+1, #]+1+n)`
-/

namespace A220477.P16857048402526639044
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225596 (n + 1) - ((∑ d ∈ Nat.divisors (f1 n), d + 1 + n : ℕ) : ℤ)

end

end A220477.P16857048402526639044

namespace A220477

/-- `A225596(n+1)-(∑{d}[n+1, #]+1+n)` -/
def P16857048402526639044.Spec : Prop :=
  ∀ n, P16857048402526639044.a n = A220477 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16857048402526639044.correct : P16857048402526639044.Spec := by
  intro n
  simp only [A220477, Nat.add_sub_cancel, A220477.P16857048402526639044.f1, A220477.P16857048402526639044.a, A220477.P12886516549978802589.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A006128, A006128.P752518303130217585.f1, A006128.P752518303130217585.a, A225596, A225596.P6388650695697552304.a, A008284, A008284.P13080708486953753476.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A220477

/-! ## A220477.P2489013126057335416

`A006128(n+1)-Δ[A160664(n)]`
-/

namespace A220477.P2489013126057335416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006128 (n + 1) - (f1 (n + 1) - f1 n)

end

end A220477.P2489013126057335416

namespace A220477

/-- `A006128(n+1)-Δ[A160664(n)]` -/
def P2489013126057335416.Spec : Prop :=
  ∀ n, P2489013126057335416.a n = A220477 (n + 1)

end A220477

/-! ## A220477.P13904488563412274629

`A006128(n+1)-A245092(2*n+1)`
-/

namespace A220477.P13904488563412274629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006128 (n + 1) - A245092 (2 * n + 1)

end

end A220477.P13904488563412274629

namespace A220477

/-- `A006128(n+1)-A245092(2*n+1)` -/
def P13904488563412274629.Spec : Prop :=
  ∀ n, P13904488563412274629.a n = A220477 (n + 1)

end A220477

/-! ## A220477.P13470381969186282095

`A066897(n+1)+A066898(n+1)-A000203(n+1)`
-/

namespace A220477.P13470381969186282095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066897 (n + 1) + (A066898 (n + 1) - A000203 (n + 1))

end

end A220477.P13470381969186282095

namespace A220477

/-- `A066897(n+1)+A066898(n+1)-A000203(n+1)` -/
def P13470381969186282095.Spec : Prop :=
  ∀ n, P13470381969186282095.a n = A220477 (n + 1)

end A220477

/-! ## A220477.P9177938618820451721

`A006128(n+1)-(A146076(n+1)+A000593(n+1))`
-/

namespace A220477.P9177938618820451721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006128 (n + 1) - (A146076 (n + 1) + A000593 (n + 1))

end

end A220477.P9177938618820451721

namespace A220477

/-- `A006128(n+1)-(A146076(n+1)+A000593(n+1))` -/
def P9177938618820451721.Spec : Prop :=
  ∀ n, P9177938618820451721.a n = A220477 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9177938618820451721.correct : P9177938618820451721.Spec := by
  intro n
  simp only [A220477, Nat.add_sub_cancel, A220477.P9177938618820451721.a, A220477.P12886516549978802589.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000593, A000593.P10331878810394225172.f1, A000593.P10331878810394225172.a, A006128, A006128.P752518303130217585.f1, A006128.P752518303130217585.a, A146076, A146076.P5513778411624192836.a, A008284, A008284.P13080708486953753476.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A220477

/-! ## A220477.P5308294028019777861

`A006128(n+1)-A000593(n+1)*A038712(n+1)`
-/

namespace A220477.P5308294028019777861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006128 (n + 1) - A000593 (n + 1) * A038712 (n + 1)

end

end A220477.P5308294028019777861

namespace A220477

/-- `A006128(n+1)-A000593(n+1)*A038712(n+1)` -/
def P5308294028019777861.Spec : Prop :=
  ∀ n, P5308294028019777861.a n = A220477 (n + 1)

end A220477

/-! ## A220477.P3604776957803919448

`A162329(n+1)-A196087(n+1)`
-/

namespace A220477.P3604776957803919448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162329 (n + 1) - A196087 (n + 1)

end

end A220477.P3604776957803919448

namespace A220477

/-- `A162329(n+1)-A196087(n+1)` -/
def P3604776957803919448.Spec : Prop :=
  ∀ n, P3604776957803919448.a n = A220477 (n + 1)

end A220477

/-! ## A220477.P15160099493708982042

`A182629(n+1)+A116686(n+1)`
-/

namespace A220477.P15160099493708982042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182629 (n + 1) + A116686 (n + 1)

end

end A220477.P15160099493708982042

namespace A220477

/-- `A182629(n+1)+A116686(n+1)` -/
def P15160099493708982042.Spec : Prop :=
  ∀ n, P15160099493708982042.a n = A220477 (n + 1)

end A220477

/-! ## A220477.P16360662935168595112

`A006128(n+1)+A182629(n+1)-A046746(n+1)`
-/

namespace A220477.P16360662935168595112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006128 (n + 1) + (A182629 (n + 1) - A046746 (n + 1))

end

end A220477.P16360662935168595112

namespace A220477

/-- `A006128(n+1)+A182629(n+1)-A046746(n+1)` -/
def P16360662935168595112.Spec : Prop :=
  ∀ n, P16360662935168595112.a n = A220477 (n + 1)

end A220477

/-! ## A220477.P16301188482740668858

`A006128(n+1)-A146076(2*(n+1))/2`
-/

namespace A220477.P16301188482740668858
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006128 (n + 1) : ℚ) - (A146076 (2 * (n + 1)) : ℚ) / 2

end

end A220477.P16301188482740668858

namespace A220477

/-- `A006128(n+1)-A146076(2*(n+1))/2` -/
def P16301188482740668858.Spec : Prop :=
  ∀ n, P16301188482740668858.a n = (A220477 (n + 1) : ℚ)

end A220477

/-! ## A220477.P8395769512279685099

`A089251(n+1)+A209313(n+1)-A000203(n+1)`
-/

namespace A220477.P8395769512279685099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089251 (n + 1) + (A209313 (n + 1) - A000203 (n + 1))

end

end A220477.P8395769512279685099

namespace A220477

/-- `A089251(n+1)+A209313(n+1)-A000203(n+1)` -/
def P8395769512279685099.Spec : Prop :=
  ∀ n, P8395769512279685099.a n = A220477 (n + 1)

end A220477

/-! ## A220477.P15968708080379480483

`A182977(n+1)+A182978(n+1)-A000203(n+1)`
-/

namespace A220477.P15968708080379480483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182977 (n + 1) + (A182978 (n + 1) - A000203 (n + 1))

end

end A220477.P15968708080379480483

namespace A220477

/-- `A182977(n+1)+A182978(n+1)-A000203(n+1)` -/
def P15968708080379480483.Spec : Prop :=
  ∀ n, P15968708080379480483.a n = A220477 (n + 1)

end A220477

/-! ## A220477.P7745299237823533121

`A116686(n+1)+A182978(n+1)-A092269(n+1)`
-/

namespace A220477.P7745299237823533121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116686 (n + 1) + (A182978 (n + 1) - A092269 (n + 1))

end

end A220477.P7745299237823533121

namespace A220477

/-- `A116686(n+1)+A182978(n+1)-A092269(n+1)` -/
def P7745299237823533121.Spec : Prop :=
  ∀ n, P7745299237823533121.a n = A220477 (n + 1)

end A220477

/-! ## A220477.P14594277614914465048

`A182978(n+1)+A182984(n+1)-A046746(n+1)`
-/

namespace A220477.P14594277614914465048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182978 (n + 1) + (A182984 (n + 1) - A046746 (n + 1))

end

end A220477.P14594277614914465048

namespace A220477

/-- `A182978(n+1)+A182984(n+1)-A046746(n+1)` -/
def P14594277614914465048.Spec : Prop :=
  ∀ n, P14594277614914465048.a n = A220477 (n + 1)

end A220477

/-! ## A220477.P3333433568093986958

`A116686(n+1)+A182984(n+1)-A182977(n+1)`
-/

namespace A220477.P3333433568093986958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116686 (n + 1) + (A182984 (n + 1) - A182977 (n + 1))

end

end A220477.P3333433568093986958

namespace A220477

/-- `A116686(n+1)+A182984(n+1)-A182977(n+1)` -/
def P3333433568093986958.Spec : Prop :=
  ∀ n, P3333433568093986958.a n = A220477 (n + 1)

end A220477

/-! ## A220477.P16914675182017188457

`A236292(n+1)-A000005(n+1)`
-/

namespace A220477.P16914675182017188457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236292 (n + 1) - A000005 (n + 1)

end

end A220477.P16914675182017188457

namespace A220477

/-- `A236292(n+1)-A000005(n+1)` -/
def P16914675182017188457.Spec : Prop :=
  ∀ n, P16914675182017188457.a n = A220477 (n + 1)

end A220477

/-! ## A220477.P17058876791753724736

`A236292(n+1)-A179942(n+1)`
-/

namespace A220477.P17058876791753724736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236292 (n + 1) - A179942 (n + 1)

end

end A220477.P17058876791753724736

namespace A220477

/-- `A236292(n+1)-A179942(n+1)` -/
def P17058876791753724736.Spec : Prop :=
  ∀ n, P17058876791753724736.a n = A220477 (n + 1)

end A220477

/-!
# A220478: Equilateral triangle from the snowflake (or E-toothpick) structure of A161330 (see Comments lines for definition).

The programs for A220478, there is no canonical definition to state claims against.
-/

/-! ## A220478.P2628163751495343712

`2*A211964(n)`
-/

namespace A220478.P2628163751495343712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A211964 n

end

end A220478.P2628163751495343712

/-! ## A220478.P2502875425864089173

`n+A161336(n)`
-/

namespace A220478.P2502875425864089173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + A161336 n

end

end A220478.P2502875425864089173

/-! ## A220478.P5437666247710563861

`∑[A220498(n)]`
-/

namespace A220478.P5437666247710563861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220498 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220478.P5437666247710563861

/-! ## A220478.P16274477274447214707

`∑[A211974(n)]+n`
-/

namespace A220478.P16274477274447214707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211974 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A220478.P16274477274447214707

/-! ## A220478.P7857311617135753913

`A213360(n)/6+n`
-/

namespace A220478.P7857311617135753913
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213360 n : ℚ) / 6 + (n : ℚ)

end

end A220478.P7857311617135753913

/-! ## A220478.P18194442131712013231

`floor(A161330(n+1)/6+n)`
-/

namespace A220478.P18194442131712013231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A161330 (n + 1) : ℚ) / 6 + (n : ℚ)⌋

end

end A220478.P18194442131712013231

/-! ## A220478.P16987314927120515347

`floor(∑[A161332(n+1)]/3+n)`
-/

namespace A220478.P16987314927120515347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161332 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 3 + (n : ℚ)⌋

end

end A220478.P16987314927120515347

/-! ## A220478.P3582247552043782852

`∑[floor(A161331(n+1)/6)]+n`
-/

namespace A220478.P3582247552043782852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A161331 (n + 1) : ℚ) / 6⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A220478.P3582247552043782852

/-! ## A220478.P180003461602836430

`A005843(A211964(n))`
-/

namespace A220478.P180003461602836430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A211964 n).toNat

end

end A220478.P180003461602836430

/-! ## A220478.P16515665430594500176

`A008615(A213360(n))+n`
-/

namespace A220478.P16515665430594500176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (A213360 n).toNat + (n : ℤ)

end

end A220478.P16515665430594500176

/-!
# A220479: Total number of smallest parts that are also emergent parts in all partitions of n.

The programs for A220479, there is no canonical definition to state claims against.
-/

/-! ## A220479.P8668643852010457817

`A195820(n+1)-A002865(n+1)`
-/

namespace A220479.P8668643852010457817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195820 (n + 1) - A002865 (n + 1)

end

end A220479.P8668643852010457817

/-! ## A220479.P9993059807933206488

`A092269(n+1)-A120452(n+2)`
-/

namespace A220479.P9993059807933206488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092269 (n + 1) - A120452 (n + 2)

end

end A220479.P9993059807933206488

/-! ## A220479.P2053058563378922951

`A092269(n+1)-A000070(n)-A002865(n+1)`
-/

namespace A220479.P2053058563378922951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092269 (n + 1) - A000070 n - A002865 (n + 1)

end

end A220479.P2053058563378922951

/-! ## A220479.P16482558530817545147

`A195820(n+1)-Δ[A000041(n)]`
-/

namespace A220479.P16482558530817545147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195820 (n + 1) - (f1 (n + 1) - f1 n)

end

end A220479.P16482558530817545147

/-! ## A220479.P1967536418407001098

`A220483(n+1)+A152770(n+1)`
-/

namespace A220479.P1967536418407001098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220483 (n + 1) + A152770 (n + 1)

end

end A220479.P1967536418407001098

/-! ## A220479.P2048719590238730853

`A182699(n+1)-A195821(n+1)`
-/

namespace A220479.P2048719590238730853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182699 (n + 1) - A195821 (n + 1)

end

end A220479.P2048719590238730853

/-! ## A220479.P8793364814903172088

`A195820(n+1)-Δ[A035363(2*n)]`
-/

namespace A220479.P8793364814903172088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195820 (n + 1) - (f1 (n + 1) - f1 n)

end

end A220479.P8793364814903172088

/-! ## A220479.P17724170169539523121

`A215513(n+1)+A000041(n)-A000070(n)`
-/

namespace A220479.P17724170169539523121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215513 (n + 1) + (A000041 n - A000070 n)

end

end A220479.P17724170169539523121

/-! ## A220479.P7091728297710444646

`A195820(n+1)-Δ[A047967(n)+A000009(n)]`
-/

namespace A220479.P7091728297710444646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047967 n + A000009 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195820 (n + 1) - (f1 (n + 1) - f1 n)

end

end A220479.P7091728297710444646

/-! ## A220479.P1617589460873344537

`A195820(n+1)-Δ[A295341(n)+A000726(n)]`
-/

namespace A220479.P1617589460873344537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295341 n + A000726 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195820 (n + 1) - (f1 (n + 1) - f1 n)

end

end A220479.P1617589460873344537

/-! ## A220479.P738217482837245451

`A195820(n+1)-Δ[A239263(n)+A239259(n)]`
-/

namespace A220479.P738217482837245451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239263 n + A239259 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195820 (n + 1) - (f1 (n + 1) - f1 n)

end

end A220479.P738217482837245451

/-! ## A220479.P12676338175315072462

`A195820(n+1)-Δ[A332281(n)+A332280(n)]`
-/

namespace A220479.P12676338175315072462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332281 n + A332280 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195820 (n + 1) - (f1 (n + 1) - f1 n)

end

end A220479.P12676338175315072462

/-! ## A220479.P7988833793145629583

`A195820(n+1)-Δ[A143229(n)/A000070(n)]`
-/

namespace A220479.P7988833793145629583
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A143229 n : ℚ) / (A000070 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A195820 (n + 1) : ℚ) - (f1 (n + 1) - f1 n)

end

end A220479.P7988833793145629583

/-! ## A220479.P141343669029032058

`A092269(n+1)+A000041(n)-A000070(n+1)`
-/

namespace A220479.P141343669029032058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092269 (n + 1) + (A000041 n - A000070 (n + 1))

end

end A220479.P141343669029032058

/-! ## A220479.P18188117774950435480

`A092269(n+1)-(A002865(n+1)+A000070(n))`
-/

namespace A220479.P18188117774950435480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092269 (n + 1) - (A002865 (n + 1) + A000070 n)

end

end A220479.P18188117774950435480

/-! ## A220479.P12401122865199170661

`A195820(n+1)+A000041(n)-A000041(n+1)`
-/

namespace A220479.P12401122865199170661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195820 (n + 1) + (A000041 n - A000041 (n + 1))

end

end A220479.P12401122865199170661

/-! ## A220479.P5258962834505809858

`A215513(n+1)+A002865(n)-A120452(n+1)`
-/

namespace A220479.P5258962834505809858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215513 (n + 1) + (A002865 n - A120452 (n + 1))

end

end A220479.P5258962834505809858

/-! ## A220479.P5709332660438885752

`A195820(n+1)+A000070(n)-A120452(n+2)`
-/

namespace A220479.P5709332660438885752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195820 (n + 1) + (A000070 n - A120452 (n + 2))

end

end A220479.P5709332660438885752

/-! ## A220479.P17865793277532633411

`A138137(n+1)-(A195821(n+1)+A000041(n+1))`
-/

namespace A220479.P17865793277532633411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138137 (n + 1) - (A195821 (n + 1) + A000041 (n + 1))

end

end A220479.P17865793277532633411

/-! ## A220479.P1955720711618836469

`A138135(n+1)-(A195821(n+1)+A002865(n+1))`
-/

namespace A220479.P1955720711618836469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138135 (n + 1) - (A195821 (n + 1) + A002865 (n + 1))

end

end A220479.P1955720711618836469

/-!
# A220481: a(n) = 12spt(n) + (24n - 1)p(n), with a(0) = -1.

The programs for A220481, there is no canonical definition to state claims against.
-/

/-! ## A220481.P4542711447552918486

`A211609(n)+A183011(n)`
-/

namespace A220481.P4542711447552918486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211609 n + A183011 n

end

end A220481.P4542711447552918486

/-! ## A220481.P2184788269854004724

`A211609(n)+(24*n-1)*A000041(n)`
-/

namespace A220481.P2184788269854004724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211609 n + ((24 * n : ℤ) - 1) * A000041 n

end

end A220481.P2184788269854004724

/-! ## A220481.P4516996756925888881

`A211609(n)+A000041(n)*A183010(n)`
-/

namespace A220481.P4516996756925888881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211609 n + A000041 n * A183010 n

end

end A220481.P4516996756925888881

/-! ## A220481.P1898131020461225203

`A211609(n)+∑[A002865(n)]*A183010(n)`
-/

namespace A220481.P1898131020461225203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211609 n + (∑ j ∈ Finset.range (n + 1), f1 j) * A183010 n

end

end A220481.P1898131020461225203

/-! ## A220481.P3131171758481379177

`A211609(n)+A035363(2*n)*A183010(n)`
-/

namespace A220481.P3131171758481379177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211609 n + A035363 (2 * n) * A183010 n

end

end A220481.P3131171758481379177

/-!
# A220482: Triangle read by rows: T(j,k) in which row j lists the parts in nondecreasing order of the j-th region of the set of partitions of n, with 1<=j<=A000041(n).

The programs for A220482, there is no canonical definition to state claims against.
-/

/-! ## A220482.P10907577403367919257

`filter[A186114(n+1), A057427(#)]`
-/

namespace A220482.P10907577403367919257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186114 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A057427 (f1 j).toNat = 1) n)

end

end A220482.P10907577403367919257

/-! ## A220482.P1771164130804589298

`filter[A186114(1+n), A145568(#)]`
-/

namespace A220482.P1771164130804589298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186114 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A145568 (f1 j).toNat = 1) n)

end

end A220482.P1771164130804589298

/-! ## A220482.P12257574322617006351

`filter[A186114(n+1), A168046(#)]`
-/

namespace A220482.P12257574322617006351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186114 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168046 (f1 j).toNat = 1) n)

end

end A220482.P12257574322617006351

/-! ## A220482.P9033931367258727169

`filter[A186114(n+1), A168182(#)]`
-/

namespace A220482.P9033931367258727169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186114 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168182 (f1 j).toNat = 1) n)

end

end A220482.P9033931367258727169

/-! ## A220482.P6601528986346667823

`filter[A186114(n+1), A168184(#)]`
-/

namespace A220482.P6601528986346667823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186114 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168184 (f1 j).toNat = 1) n)

end

end A220482.P6601528986346667823

/-! ## A220482.P106289154914011823

`filter[A186114(n+1), A168185(#)]`
-/

namespace A220482.P106289154914011823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186114 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168185 (f1 j).toNat = 1) n)

end

end A220482.P106289154914011823

/-! ## A220482.P12085998007277274314

`filter[A186114(n+1), A188642(#)]`
-/

namespace A220482.P12085998007277274314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186114 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A188642 (f1 j).toNat = 1) n)

end

end A220482.P12085998007277274314

/-! ## A220482.P8305600398195163290

`filter[A186114(n+1), A368905(#)]`
-/

namespace A220482.P8305600398195163290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186114 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368905 (f1 j).toNat = 1) n)

end

end A220482.P8305600398195163290

/-! ## A220482.P10095522327090203886

`A186114(record[n%(A186114(n+1)+n)]+1)`
-/

namespace A220482.P10095522327090203886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A186114 (n + 1) + (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186114 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1).toNat

end

end A220482.P10095522327090203886

/-!
# A220483: Total number of smallest parts that are also emergent parts in all partitions of n with at least one distinct part: a(n) = n + d(n) + p(n-1) + spt(n) - A000070(n) - sigma(n) - 1.

The programs for A220483, there is no canonical definition to state claims against.
-/

/-! ## A220483.P12355010306451486308

`n+1+A000005(n+1)+A000041(n)+A092269(n+1)-A000070(n+1)-A000203(n+1)-1`
-/

namespace A220483.P12355010306451486308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + A000005 (n + 1) + A000041 n + A092269 (n + 1) - A000070 (n + 1) - A000203 (n + 1) - 1

end

end A220483.P12355010306451486308

/-! ## A220483.P9974156927229667184

`A092269(n+1)-A220489(n+1)`
-/

namespace A220483.P9974156927229667184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092269 (n + 1) - A220489 (n + 1)

end

end A220483.P9974156927229667184

/-! ## A220483.P12709766424363977367

`A066186(n+1)-A220907(n+1)-(A152770(n+1)+A120452(n+2))`
-/

namespace A220483.P12709766424363977367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066186 (n + 1) - A220907 (n + 1) - (A152770 (n + 1) + A120452 (n + 2))

end

end A220483.P12709766424363977367

/-! ## A220483.P15887668518139960268

`A211982(n+1)/2-A220489(n+1)`
-/

namespace A220483.P15887668518139960268
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211982 (n + 1) : ℚ) / 2 - (A220489 (n + 1) : ℚ)

end

end A220483.P15887668518139960268

/-! ## A220483.P15104676102154540428

`A268191(n+1)+A000203(n+1)-(A152770(n+1)+A120452(n+2))`
-/

namespace A220483.P15104676102154540428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268191 (n + 1) + A000203 (n + 1) - (A152770 (n + 1) + A120452 (n + 2))

end

end A220483.P15104676102154540428

/-! ## A220483.P7068386014274526652

`A220479(n+1)-A152770(n+1)`
-/

namespace A220483.P7068386014274526652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220479 (n + 1) - A152770 (n + 1)

end

end A220483.P7068386014274526652

/-! ## A220483.P17116298040300661608

`A195820(n+1)+A000070(n)-A220489(n+1)`
-/

namespace A220483.P17116298040300661608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195820 (n + 1) + A000070 n - A220489 (n + 1)

end

end A220483.P17116298040300661608

/-! ## A220483.P17064116477749197742

`(A220479(n+1)+A120452(n+2))%(A152770(n+1)+A120452(n+2))`
-/

namespace A220483.P17064116477749197742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A220479 (n + 1) + A120452 (n + 2)) (A152770 (n + 1) + A120452 (n + 2))

end

end A220483.P17064116477749197742

/-!
# A220484: Triangle read by rows: T(j,k) is the total number of appearances of the smallest parts in the j-th partition of n, with partitions as nonincreasing lists of parts in lexicographic order.

The programs for A220484, there is no canonical definition to state claims against.
-/

/-! ## A220484.P13870213467630538229

`A067029(A334437(n+1))`
-/

namespace A220484.P13870213467630538229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (A334437 (n + 1)).toNat

end

end A220484.P13870213467630538229

/-! ## A220484.P7862302339763193546

`A138121(A194970(n+1)%A006203(n+1))`
-/

namespace A220484.P7862302339763193546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138121 (Int.tmod (A194970 (n + 1)) (A006203 (n + 1))).toNat

end

end A220484.P7862302339763193546

/-! ## A220484.P8345025683167202045

`A334441(A055647(n)%(A008302(3*n+1)+1)+1)`
-/

namespace A220484.P8345025683167202045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334441 (Int.tmod (A055647 n) (A008302 (3 * n + 1) + 1) + 1).toNat

end

end A220484.P8345025683167202045

/-!
# A220485: spt(5n+4) where spt(n) = A092269(n).

The programs for A220485, there is no canonical definition to state claims against.
-/

/-! ## A220485.P8779159206802425761

`A092269(A016897(n))`
-/

namespace A220485.P8779159206802425761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092269 (A016897 n).toNat

end

end A220485.P8779159206802425761

/-! ## A220485.P1266402893505619404

`5*A220505(n)`
-/

namespace A220485.P1266402893505619404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A220505 n

end

end A220485.P1266402893505619404

/-! ## A220485.P2169510452650178769

`A092269(5*n+4)`
-/

namespace A220485.P2169510452650178769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092269 (5 * n + 4)

end

end A220485.P2169510452650178769

/-! ## A220485.P3149877519567772402

`A211982(5*n+4)/2`
-/

namespace A220485.P3149877519567772402
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211982 (5 * n + 4) : ℚ) / 2

end

end A220485.P3149877519567772402

/-! ## A220485.P15910328459923053619

`record[A092269(Δ[A110349(n+1)])]`
-/

namespace A220485.P15910328459923053619
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110349 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092269 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220485.P15910328459923053619

/-!
# A220486: a(n) = n(p(n)-d(n)): sum of all of parts of all partitions of n with at least one distinct part.

The programs for A220486, there is no canonical definition to state claims against.
-/

/-! ## A220486.P7203565012457427992

`(n+1)*A144300(n+1)`
-/

namespace A220486.P7203565012457427992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A144300 (n + 1)

end

end A220486.P7203565012457427992

/-! ## A220486.P9565015026413925033

`A066186(n+1)-A038040(n+1)`
-/

namespace A220486.P9565015026413925033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066186 (n + 1) - A038040 (n + 1)

end

end A220486.P9565015026413925033

/-! ## A220486.P16975227769869377099

`(n+1)*(A000041(n+1)-A000005(n+1))`
-/

namespace A220486.P16975227769869377099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A000041 (n + 1) - A000005 (n + 1))

end

end A220486.P16975227769869377099

/-! ## A220486.P13647288410186935687

`(n+1)*∑[abs(Δ[A167934(n)])]`
-/

namespace A220486.P13647288410186935687
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167934 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A220486.P13647288410186935687

/-! ## A220486.P18350438764492074186

`(n+1)*(A167934(n+1)-1)`
-/

namespace A220486.P18350438764492074186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A167934 (n + 1) - 1)

end

end A220486.P18350438764492074186

/-! ## A220486.P13692405920519858778

`A066186(n+1)-∑{d}[n+1, lcm(#, n+1)]`
-/

namespace A220486.P13692405920519858778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066186 (n + 1) - ((∑ d ∈ Nat.divisors (f1 n), Nat.lcm d (n + 1) : ℕ) : ℤ)

end

end A220486.P13692405920519858778

/-! ## A220486.P5217908136021471367

`A162329(n+1)-A094471(n+1)`
-/

namespace A220486.P5217908136021471367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162329 (n + 1) - A094471 (n + 1)

end

end A220486.P5217908136021471367

/-! ## A220486.P10289793110998825418

`(n+1)*(Δ[A000070(n)]-A000005(n+1))`
-/

namespace A220486.P10289793110998825418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000070 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f1 (n + 1) - f1 n - A000005 (n + 1))

end

end A220486.P10289793110998825418

/-! ## A220486.P7057972319937456112

`(n+1)*(record[A035363(n)]-A000005(n+1))`
-/

namespace A220486.P7057972319937456112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A000005 (n + 1))

end

end A220486.P7057972319937456112

/-! ## A220486.P17244715407816410377

`(A053529(n+1)-A323295(n+1))/A000142(n)`
-/

namespace A220486.P17244715407816410377
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053529 (n + 1) - A323295 (n + 1) : ℚ) / (A000142 n : ℚ)

end

end A220486.P17244715407816410377

/-!
# A220487: Partial sums of triangle A206437.

The programs for A220487, there is no canonical definition to state claims against.
-/

/-! ## A220487.P6733584504560162564

`∑[A206437(1+n)]`
-/

namespace A220487.P6733584504560162564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206437 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220487.P6733584504560162564

/-! ## A220487.P8801733338532349002

`A206437(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A220487.P8801733338532349002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A206437 (n + 1) + a (n - 1)

end

end A220487.P8801733338532349002

/-! ## A220487.P15834605647045236871

`∑[dr(A206437(A008619(2*n)))]`
-/

namespace A220487.P15834605647045236871
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A206437 (A008619 (2 * n)).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220487.P15834605647045236871

/-! ## A220487.P12850570085014308556

`∑[filter[A193870(1+n), A168185(#)]]`
-/

namespace A220487.P12850570085014308556
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193870 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => A168185 (f2 j).toNat = 1) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220487.P12850570085014308556

/-! ## A220487.P13245006825364234713

`∑[A007953(A206437(Δ[n²]-n))]`
-/

namespace A220487.P13245006825364234713
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (A206437 ((f2 (n + 1) : ℤ) - (f2 n : ℤ) - (n : ℤ)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220487.P13245006825364234713

/-! ## A220487.P2458166413017900231

`∑[A193870(lt[0, A193870(n+1)]+1)]`
-/

namespace A220487.P2458166413017900231
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193870 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193870 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220487.P2458166413017900231

/-!
# A220488: Primes that have both prime digits (2,3,5,7) and nonprime digits (1,4,6,8,9), without digits "0".

The programs for A220488, there is no canonical definition to state claims against.
-/

/-! ## A220488.P16766119899820382969

`filter[A152426(1+n), A209929(#)]`
-/

namespace A220488.P16766119899820382969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152426 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A209929 (f1 j).toNat = 1) n)

end

end A220488.P16766119899820382969

/-! ## A220488.P7069042890859077410

`filter[A152427(n+1), A209929(#)]`
-/

namespace A220488.P7069042890859077410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152427 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A209929 (f1 j).toNat = 1) n)

end

end A220488.P7069042890859077410

/-! ## A220488.P11012396542068020469

`∩[A038618(n+1), A152426(n+1)]`
-/

namespace A220488.P11012396542068020469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038618 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152426 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A220488.P11012396542068020469

/-! ## A220488.P4769175456118759181

`∩[A038618(n+1), A152427(n+1)]`
-/

namespace A220488.P4769175456118759181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038618 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152427 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A220488.P4769175456118759181

/-! ## A220488.P2946885076936126685

`∩[A052382(n+1), A152426(n+1)]`
-/

namespace A220488.P2946885076936126685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152426 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A220488.P2946885076936126685

/-! ## A220488.P14694289352171330264

`∩[A052382(n+1), A152427(n+1)]`
-/

namespace A220488.P14694289352171330264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152427 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A220488.P14694289352171330264

/-! ## A220488.P9006001022225492426

`∩[A061116(n+1), A152426(n+1)]`
-/

namespace A220488.P9006001022225492426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061116 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152426 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A220488.P9006001022225492426

/-! ## A220488.P12778130176742263741

`∩[A061116(n+1), A152427(n+1)]`
-/

namespace A220488.P12778130176742263741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061116 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152427 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A220488.P12778130176742263741

/-! ## A220488.P5475904280335981866

`∩[A125290(n+1), A152426(n+1)]`
-/

namespace A220488.P5475904280335981866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125290 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152426 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A220488.P5475904280335981866

/-! ## A220488.P6665966742772076499

`∩[A125290(n+1), A152427(n+1)]`
-/

namespace A220488.P6665966742772076499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125290 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152427 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A220488.P6665966742772076499

/-! ## A220488.P4630774653369192619

`∩[A152426(n+1), A195943(n+1)]`
-/

namespace A220488.P4630774653369192619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152426 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195943 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A220488.P4630774653369192619

/-! ## A220488.P9701264331422542463

`∩[A152427(n+1), A195943(n+1)]`
-/

namespace A220488.P9701264331422542463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152427 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195943 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A220488.P9701264331422542463

/-! ## A220488.P13145344893237863471

`∩[A152426(n+1), A209931(n+1)]`
-/

namespace A220488.P13145344893237863471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152426 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209931 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A220488.P13145344893237863471

/-! ## A220488.P5329312525299875230

`∩[A152427(n+1), A209931(n+1)]`
-/

namespace A220488.P5329312525299875230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152427 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209931 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A220488.P5329312525299875230

/-! ## A220488.P4607694174825022831

`∩[A152426(n+1), A392375(n+1)]`
-/

namespace A220488.P4607694174825022831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152426 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392375 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A220488.P4607694174825022831

/-! ## A220488.P18192554777559437367

`∩[A152427(n+1), A392375(n+1)]`
-/

namespace A220488.P18192554777559437367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152427 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392375 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A220488.P18192554777559437367

/-! ## A220488.P12061014182197505704

`record[A004719(A152426(n+1))]`
-/

namespace A220488.P12061014182197505704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004719 (A152426 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220488.P12061014182197505704

/-! ## A220488.P14190943194244635031

`record[A004719(A152427(n+1))]`
-/

namespace A220488.P14190943194244635031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004719 (A152427 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A220488.P14190943194244635031

/-! ## A220488.P6355952790114152139

`filter[A152426(n+1), A168046(#)]`
-/

namespace A220488.P6355952790114152139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152426 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168046 (f1 j).toNat = 1) n)

end

end A220488.P6355952790114152139

/-! ## A220488.P15270033511748833555

`filter[A152427(n+1), A168046(#)]`
-/

namespace A220488.P15270033511748833555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152427 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168046 (f1 j).toNat = 1) n)

end

end A220488.P15270033511748833555

/-!
# A220489: Total number of smallest parts in all partitions of n minus the total number of smallest parts that are also emergent parts in all partitions of n with at least one distinct part.

The programs for A220489, there is no canonical definition to state claims against.
-/

/-! ## A220489.P6485952400598512006

`1+A000203(n+1)+A000070(n+1)-A000041(n)-A000005(n+1)-(n+1)`
-/

namespace A220489.P6485952400598512006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A000203 (n + 1) + A000070 (n + 1) - A000041 n - A000005 (n + 1) - (n + 1 : ℤ)

end

end A220489.P6485952400598512006

/-! ## A220489.P16516340398759037691

`A092269(n+1)-A220483(n+1)`
-/

namespace A220489.P16516340398759037691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092269 (n + 1) - A220483 (n + 1)

end

end A220489.P16516340398759037691

/-! ## A220489.P11991124428747462745

`A152770(1+n)+A120452(n+2)`
-/

namespace A220489.P11991124428747462745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152770 (1 + n) + A120452 (n + 2)

end

end A220489.P11991124428747462745

/-! ## A220489.P14614116099586703201

`A000041(n+1)+A215513(n+1)-A220483(n+1)`
-/

namespace A220489.P14614116099586703201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) + (A215513 (n + 1) - A220483 (n + 1))

end

end A220489.P14614116099586703201

/-! ## A220489.P18114823301177096024

`A211982(n+1)/2-A220483(n+1)`
-/

namespace A220489.P18114823301177096024
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211982 (n + 1) : ℚ) / 2 - (A220483 (n + 1) : ℚ)

end

end A220489.P18114823301177096024

/-! ## A220489.P5407194661786309643

`A000203(n+1)+A268191(n+1)-A220483(n+1)`
-/

namespace A220489.P5407194661786309643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + (A268191 (n + 1) - A220483 (n + 1))

end

end A220489.P5407194661786309643

/-! ## A220489.P4476006019726066487

`A195820(n+1)+A000070(n)-A220483(n+1)`
-/

namespace A220489.P4476006019726066487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195820 (n + 1) + (A000070 n - A220483 (n + 1))

end

end A220489.P4476006019726066487

/-! ## A220489.P10802761375048371996

`A195820(n+1)+∑[A000041(n)]-A220483(n+1)`
-/

namespace A220489.P10802761375048371996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195820 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j - A220483 (n + 1)

end

end A220489.P10802761375048371996

/-! ## A220489.P4902046187032399773

`A220479(n+1)+A120452(n+2)-A220483(n+1)`
-/

namespace A220489.P4902046187032399773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220479 (n + 1) + (A120452 (n + 2) - A220483 (n + 1))

end

end A220489.P4902046187032399773

/-!
# A220490: The largest n-digit number whose last k digits are divisible by k for k = 1..n.

The programs for A220490, there is no canonical definition to state claims against.
-/

/-! ## A220490.P13873758588565792195

`A070843(n+1)-A238618(A002878(n))`
-/

namespace A220490.P13873758588565792195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070843 (n + 1) - A238618 (A002878 n).toNat

end

end A220490.P13873758588565792195

/-!
# A220491: The smallest n-digit number whose last k digits are divisible by k for k = 1..n.

The programs for A220491, there is no canonical definition to state claims against.
-/

/-! ## A220491.P3843374679939538490

`A031324(floor(10^n/9))+10^n-1`
-/

namespace A220491.P3843374679939538490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 ⌊(10 ^ n : ℚ) / 9⌋.toNat + ((10 ^ n : ℤ) - 1)

end

end A220491.P3843374679939538490

/-!
# A220492: Number of primes p between quarter-squares, Q(n) < p <= Q(n+1), where Q(n) = A002620(n).

The programs for A220492, there is no canonical definition to state claims against.
-/

/-! ## A220492.P13031115419449885374

`Δ[A220506(A028310(n))]`
-/

namespace A220492.P13031115419449885374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220506 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220492.P13031115419449885374

/-! ## A220492.P2717226531986541668

`Δ[A220506(A000038(n)+n)]`
-/

namespace A220492.P2717226531986541668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220506 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220492.P2717226531986541668

/-! ## A220492.P12357327212234890911

`A220506(1+n)-A220506(A028310(n))`
-/

namespace A220492.P12357327212234890911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220506 (1 + n) - A220506 (A028310 n).toNat

end

end A220492.P12357327212234890911

/-! ## A220492.P18234366098002516099

`Δ[A220506(sqrt(A253909(n)))]`
-/

namespace A220492.P18234366098002516099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220506 (SequenceMachineLib.roundAway (Real.sqrt (A253909 n : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220492.P18234366098002516099

/-! ## A220492.P16655871004627223230

`Δ[fp[A247485(n+1)]]`
-/

namespace A220492.P16655871004627223230
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247485 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A220492.P16655871004627223230

/-! ## A220492.P5489971460130290008

`Δ[A000720(A151800(floor((n/2)²)))]`
-/

namespace A220492.P5489971460130290008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A151800 ⌊((n : ℚ) / 2) ^ 2⌋.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220492.P5489971460130290008

/-! ## A220492.P1222820936229402059

`A189024(A076921(n+1))`
-/

namespace A220492.P1222820936229402059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189024 (A076921 (n + 1)).toNat

end

end A220492.P1222820936229402059

/-! ## A220492.P3429260327371897334

`Δ[A230980(floor((n/2)²))]`
-/

namespace A220492.P3429260327371897334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 ⌊((n : ℚ) / 2) ^ 2⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220492.P3429260327371897334

/-! ## A220492.P17414457249414035305

`A391280(fp[sqrt(2*n)])`
-/

namespace A220492.P17414457249414035305
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (2 * n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391280 (SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0)

end

end A220492.P17414457249414035305

/-! ## A220492.P16803845174994437054

`Δ[A242096(floor((n²-tan(2))/2))]`
-/

namespace A220492.P16803845174994437054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242096 ⌊((n ^ 2 : ℝ) - Real.tan (2 : ℝ)) / 2⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220492.P16803845174994437054

/-! ## A220492.P8431881847758872300

`Δ[A242096(ceil(sqrt(n^4/4+1)))]`
-/

namespace A220492.P8431881847758872300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242096 ⌈Real.sqrt ((n ^ 4 : ℚ) / 4 + 1 : ℝ)⌉.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220492.P8431881847758872300

/-! ## A220492.P7793231865031808287

`Δ[A056172(A008619(n²))]`
-/

namespace A220492.P7793231865031808287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056172 (A008619 (n ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220492.P7793231865031808287

/-!
# A220493: Fibonacci 15-step numbers, a(n) = a(n-1) + a(n-2) + ... + a(n-15).

The programs for A220493, there is no canonical definition to state claims against.
-/

/-! ## A220493.P5833188307500056433

`A048887(A056115(n+9)+1)`
-/

namespace A220493.P5833188307500056433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048887 (A056115 (n + 9) + 1).toNat

end

end A220493.P5833188307500056433

/-! ## A220493.P531135586499365255

`A092921(A000096(n+14)+15)`
-/

namespace A220493.P531135586499365255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092921 (A000096 (n + 14) + 15).toNat

end

end A220493.P531135586499365255

/-! ## A220493.P1207321419464562411

`2*a(n-1)-A057427(A179961(n))` with `a(0)=1`
-/

namespace A220493.P1207321419464562411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) - A057427 (A179961 n).toNat

end

end A220493.P1207321419464562411

/-! ## A220493.P4536907953753718748

`A000010(2^n)-floor(n/16)`
-/

namespace A220493.P4536907953753718748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (2 ^ n) - ⌊(n : ℚ) / 16⌋

end

end A220493.P4536907953753718748

/-!
# A220494: Number of toothpicks and D-toothpicks after n-th stage in the structure of the D-toothpick "wide" triangle of the first kind.

The programs for A220494, there is no canonical definition to state claims against.
-/

/-! ## A220494.P18050633563789141888

`∑[A220495(n)]`
-/

namespace A220494.P18050633563789141888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220495 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220494.P18050633563789141888

/-! ## A220494.P7520859712603814701

`row(C(A160742(n), 2))`
-/

namespace A220494.P7520859712603814701
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose (A160742 n).toNat 2)

end

end A220494.P7520859712603814701

/-! ## A220494.P9127575889945187679

`floor(abs(1-A160746(n))/2)`
-/

namespace A220494.P9127575889945187679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(|1 - A160746 n| : ℚ) / 2⌋

end

end A220494.P9127575889945187679

/-! ## A220494.P158821144527225541

`∑[A220497(val(n+1, 8)+n)]`
-/

namespace A220494.P158821144527225541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220497 (SequenceMachineLib.valuation (n + 1) 8 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220494.P158821144527225541

/-! ## A220494.P1472169007794725397

`floor(2/(exp(acot(A151566(n)))-1))`
-/

namespace A220494.P1472169007794725397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 / (Real.exp (SequenceMachineLib.acot (A151566 n : ℝ)) - 1)⌋

end

end A220494.P1472169007794725397

/-! ## A220494.P4450160168107924808

`∑[2*a(A060632(n-1))]` with `a(0)=0, a(1)=1`
-/

namespace A220494.P4450160168107924808
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  2 * f1 (A060632 (n - 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220494.P4450160168107924808

/-! ## A220494.P7506976541006255371

`∑[A220497(char[2*n+3]+n)]`
-/

namespace A220494.P7506976541006255371
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 3

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220497 ((if ∃ j, f2 j = n then 1 else 0) + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220494.P7506976541006255371

/-! ## A220494.P16702101957055505534

`∑[A220497(and(1, n)+n)-char[1]]`
-/

namespace A220494.P16702101957055505534
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220497 (Nat.land 1 n + n) - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220494.P16702101957055505534

/-! ## A220494.P17932643114314007032

`∑[A220497(∑[2*and(1, n)])-char[1]]`
-/

namespace A220494.P17932643114314007032
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.land 1 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220497 (∑ j ∈ Finset.range (n + 1), f2 j) - ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220494.P17932643114314007032

/-! ## A220494.P6036149877723443572

`A004273(A151566(n))`
-/

namespace A220494.P6036149877723443572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A151566 n).toNat

end

end A220494.P6036149877723443572

/-!
# A220495: Number of toothpicks or D-toothpicks added at n-th stage to the structure of A220494.

The programs for A220495, there is no canonical definition to state claims against.
-/

/-! ## A220495.P4333851487659169089

`2*a(A060632(n-1))` with `a(0)=0, a(1)=1`
-/

namespace A220495.P4333851487659169089
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  2 * a (A060632 (n - 1)).toNat

end

end A220495.P4333851487659169089

/-! ## A220495.P17127695181258757569

`A220497(a(and(1, n))+n)` with `a(0)=0, a(1)=1`
-/

namespace A220495.P17127695181258757569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A220497 (a (Nat.land 1 n) + (n : ℤ)).toNat

end

end A220495.P17127695181258757569

/-! ## A220495.P422719334944194338

`A220497(n%2+n)-char[1]`
-/

namespace A220495.P422719334944194338
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220497 (n % 2 + n) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A220495.P422719334944194338

/-! ## A220495.P10833207116233463715

`A220497(and(1, n)+n)-char[1]`
-/

namespace A220495.P10833207116233463715
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220497 (Nat.land 1 n + n) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A220495.P10833207116233463715

/-! ## A220495.P3948304347214662337

`ceil(atan(n))*A060632(abs(1-n))`
-/

namespace A220495.P3948304347214662337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arctan (n : ℝ)⌉ * A060632 |1 - (n : ℤ)|.toNat

end

end A220495.P3948304347214662337

/-! ## A220495.P7322301095277863378

`A220497(∑[2*and(1, n)])-char[1]`
-/

namespace A220495.P7322301095277863378
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.land 1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220497 (∑ j ∈ Finset.range (n + 1), f1 j) - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A220495.P7322301095277863378

/-! ## A220495.P10903640643584906306

`A060632(abs(or(1, -n))+n)-C(n, n²)`
-/

namespace A220495.P10903640643584906306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060632 (|Int.lor 1 (-(n : ℤ))| + (n : ℤ)).toNat - (Nat.choose n (n ^ 2) : ℤ)

end

end A220495.P10903640643584906306

/-! ## A220495.P17518494241184604983

`A309255(2*n-A249304(n))`
-/

namespace A220495.P17518494241184604983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309255 ((2 * n : ℤ) - A249304 n).toNat

end

end A220495.P17518494241184604983

/-! ## A220495.P11495576529103737471

`A220497(and(1, n)+n)/A000041(C(2, n))`
-/

namespace A220495.P11495576529103737471
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220497 (Nat.land 1 n + n) : ℚ) / (A000041 (Nat.choose 2 n) : ℚ)

end

end A220495.P11495576529103737471

/-!
# A220496: Number of toothpicks and D-toothpicks after n-th stage in the structure of the D-toothpick "narrow" triangle of the first kind.

The programs for A220496, there is no canonical definition to state claims against.
-/

/-! ## A220496.P14161126338352197849

`∑[A220497(n)]`
-/

namespace A220496.P14161126338352197849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220497 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A220496.P14161126338352197849

/-! ## A220496.P7408362743351917033

`A220497(abs(1-n)+1)+a(n-1)` with `a(0)=0`
-/

namespace A220496.P7408362743351917033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A220497 (|1 - (n : ℤ)| + 1).toNat + a (n - 1)

end

end A220496.P7408362743351917033

/-! ## A220496.P10252707565373350603

`a(n-1)+A220497(A000007(n)+n)` with `a(0)=0`
-/

namespace A220496.P10252707565373350603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + A220497 (A000007 n + (n : ℤ)).toNat

end

end A220496.P10252707565373350603

/-! ## A220496.P1893887793422884637

`∑{d}[A000079(n), A220497(log2(#))]`
-/

namespace A220496.P1893887793422884637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A220497 (SequenceMachineLib.roundAway (Real.logb 2 (d : ℝ))).toNat

end

end A220496.P1893887793422884637

/-!
# A220497: Number of toothpicks or D-toothpicks added at n-th stage to the structure of A220496.

The programs for A220497, there is no canonical definition to state claims against.
-/

/-! ## A220497.P15484293397133824702

`Δ[A220496(A259361(n²))]`
-/

namespace A220497.P15484293397133824702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220496 (A259361 (n ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220497.P15484293397133824702

/-! ## A220497.P628138093367839108

`Δ[A220496(log2(A011782(n)))]`
-/

namespace A220497.P628138093367839108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220496 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220497.P628138093367839108

/-! ## A220497.P930241945855874700

`Δ[A220496(A289207(1+n))]`
-/

namespace A220497.P930241945855874700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220496 (A289207 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220497.P930241945855874700

/-! ## A220497.P2936480502578165330

`Δ[A220496(A004273(n)-n)]`
-/

namespace A220497.P2936480502578165330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220496 (A004273 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220497.P2936480502578165330

/-! ## A220497.P13168358195952419405

`Δ[A220496(n-A057427(n))]`
-/

namespace A220497.P13168358195952419405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220496 ((n : ℤ) - A057427 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220497.P13168358195952419405

/-! ## A220497.P6838585600985919874

`Δ[A220496(n-A178334(n))]`
-/

namespace A220497.P6838585600985919874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220496 ((n : ℤ) - A178334 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220497.P6838585600985919874

/-! ## A220497.P7086152378995984073

`Δ[A220496(A000196(n²-n))]`
-/

namespace A220497.P7086152378995984073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220496 (A000196 (n ^ 2 - n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220497.P7086152378995984073

/-! ## A220497.P12624624241046748617

`Δ[A220496(n-A139250(n)%2)]`
-/

namespace A220497.P12624624241046748617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220496 ((n : ℤ) - Int.tmod (A139250 n) 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220497.P12624624241046748617

/-! ## A220497.P8391584461724713905

`Δ[A220496(A004526(A004273(n)))]`
-/

namespace A220497.P8391584461724713905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220496 (A004526 (A004273 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220497.P8391584461724713905

/-! ## A220497.P13429046571059259796

`Δ[A220496(A003056(A007590(n)))]`
-/

namespace A220497.P13429046571059259796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220496 (A003056 (A007590 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A220497.P13429046571059259796

/-!
# A220498: Number of E-toothpicks (or tridents) added at n-th stage to the structure of the equilateral triangle of A220478.

The programs for A220498, there is no canonical definition to state claims against.
-/

/-! ## A220498.P12279176909803886369

`and(Δ[round(A161330(n)/6)]+1, -2)`
-/

namespace A220498.P12279176909803886369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A161330 n : ℚ) / 6)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (f1 (n + 1) - f1 n + 1) (-2)

end

end A220498.P12279176909803886369

/-! ## A220498.P7155164303106833546

`floor(ceil(sin(n)²)+A161331(n+1)/6)`
-/

namespace A220498.P7155164303106833546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(⌈Real.sin (n : ℝ) ^ 2⌉ : ℚ) + (A161331 (n + 1) : ℚ) / 6⌋

end

end A220498.P7155164303106833546

/-! ## A220498.P11381941201835010912

`Δ[round(A161330(abs(1-n)+1)/6)]+1`
-/

namespace A220498.P11381941201835010912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A161330 (|1 - (n : ℤ)| + 1).toNat : ℚ) / 6)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A220498.P11381941201835010912

/-! ## A220498.P9029637009755017052

`A008612(Δ[A161330(n)])`
-/

namespace A220498.P9029637009755017052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161330 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008612 (f1 (n + 1) - f1 n).toNat

end

end A220498.P9029637009755017052

/-! ## A220498.P6744810331133330790

`A008611(A161331(n+1)/2)`
-/

namespace A220498.P6744810331133330790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (SequenceMachineLib.roundAway ((A161331 (n + 1) : ℚ) / 2)).toNat

end

end A220498.P6744810331133330790

/-! ## A220498.P13905302311736236544

`round(A161331(n+1)/6)+and(1, A000040(n+1))`
-/

namespace A220498.P13905302311736236544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A161331 (n + 1) : ℚ) / 6) + Int.land 1 (A000040 (n + 1))

end

end A220498.P13905302311736236544

/-! ## A220498.P10724309570290311161

`A008683(2*A000040(n+1))+round(A161331(n+1)/6)`
-/

namespace A220498.P10724309570290311161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (2 * A000040 (n + 1)).toNat + SequenceMachineLib.roundAway ((A161331 (n + 1) : ℚ) / 6)

end

end A220498.P10724309570290311161

/-! ## A220498.P1477778646536244432

`A008611(A161332(n+1))`
-/

namespace A220498.P1477778646536244432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (A161332 (n + 1)).toNat

end

end A220498.P1477778646536244432

/-! ## A220498.P2276788304632688801

`A014681(A211974(n))`
-/

namespace A220498.P2276788304632688801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (A211974 n).toNat

end

end A220498.P2276788304632688801

/-! ## A220498.P8888100098934277318

`A211974(n)+A057427(n)`
-/

namespace A220498.P8888100098934277318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211974 n + A057427 n

end

end A220498.P8888100098934277318

/-!
# A220499: Number of line segments in an H tree with n levels that have no correspondence with the toothpicks of the toothpick structure of A139250 after n-th stage.

The programs for A220499, there is no canonical definition to state claims against.
-/

/-! ## A220499.P6736920524439789940

`A000225(n)-A139250(n)`
-/

namespace A220499.P6736920524439789940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n - A139250 n

end

end A220499.P6736920524439789940

/-! ## A220499.P17315062559717155359

`2^n-(∑[A139251(n)]+1)`
-/

namespace A220499.P17315062559717155359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139251 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A220499.P17315062559717155359

/-! ## A220499.P16503898879399498479

`2^n-(A160164(n)/2+1)`
-/

namespace A220499.P16503898879399498479
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℚ) - ((A160164 n : ℚ) / 2 + 1)

end

end A220499.P16503898879399498479

/-! ## A220499.P5204691450212949637

`2^n-(A266530(Δ[n²])+1)`
-/

namespace A220499.P5204691450212949637
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - (A266530 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1)

end

end A220499.P5204691450212949637

/-! ## A220499.P1770059312635525850

`∑[floor(2^(n-1))]-A139250(n)`
-/

namespace A220499.P1770059312635525850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A139250 n

end

end A220499.P1770059312635525850

/-! ## A220499.P3564749985333946843

`2^n-ceil(A187220(n+1)/2)`
-/

namespace A220499.P3564749985333946843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - ⌈(A187220 (n + 1) : ℚ) / 2⌉

end

end A220499.P3564749985333946843

/-! ## A220499.P10751519203997598327

`A002662(n)-A159790(n)`
-/

namespace A220499.P10751519203997598327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002662 n - A159790 n

end

end A220499.P10751519203997598327

