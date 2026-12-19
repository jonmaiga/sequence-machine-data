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
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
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
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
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
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B006.C000
import Seq.B006.C002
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
import Seq.Opaque.C011
import Seq.Opaque.C012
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A077203: a(1) = 2. Then the smallest n-digit prime starting with the last digit of the previous term.

The programs for A077203, there is no canonical definition to state claims against.
-/

/-! ## A077203.P11059703223386305928

`A151800(lcm(∑{digits}[n, 10^#], A326892(n+1)))`
-/

namespace A077203.P11059703223386305928
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (Int.lcm ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => 10 ^ x).sum : ℕ) : ℤ) (A326892 (n + 1)))

end

end A077203.P11059703223386305928

/-!
# A077204: a(1) = 1 . Then smallest n-digit square (MSD) starting with the LSD of the previous term and not a multiple of 100.

The programs for A077204, there is no canonical definition to state claims against.
-/

/-! ## A077204.P15035852613558829460

`A077205(1+n)²`
-/

namespace A077204.P15035852613558829460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077205 (1 + n) ^ 2

end

end A077204.P15035852613558829460

/-! ## A077204.P17734614711125766843

`A077205(n+1)^2`
-/

namespace A077204.P17734614711125766843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077205 (n + 1) ^ 2

end

end A077204.P17734614711125766843

/-! ## A077204.P1059229355643714003

`A000290(A077205(n+1))`
-/

namespace A077204.P1059229355643714003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A077205 (n + 1)).toNat

end

end A077204.P1059229355643714003

/-!
# A077205: a(n) = sqrt(A077204(n)).

The programs for A077205, there is no canonical definition to state claims against.
-/

/-! ## A077205.P14159223384456975353

`sqrt(A077204(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A077205.P14159223384456975353
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A077204 (n + 1) : ℝ)

end

end A077205.P14159223384456975353

/-! ## A077205.P10300523264588847571

`root(A077204(n+1), A000038(n)+2)`
-/

namespace A077205.P10300523264588847571
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A077204 (n + 1) : ℝ) ^ (1 / (A000038 n + 2 : ℝ))

end

end A077205.P10300523264588847571

/-!
# A077206: a(1) = 1 and then smallest n-digit triangular number starting with the least significant digit of the previous term and not a multiple of 10.

The programs for A077206, there is no canonical definition to state claims against.
-/

/-! ## A077206.P14843111020078684510

`C(A077207(n+1)+1, 2)`
-/

namespace A077206.P14843111020078684510
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A077207 (n + 1) + 1).toNat 2

end

end A077206.P14843111020078684510

/-! ## A077206.P9101946939902342321

`A000217(A077207(n+1))`
-/

namespace A077206.P9101946939902342321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A077207 (n + 1)).toNat

end

end A077206.P9101946939902342321

/-! ## A077206.P18314880332267297202

`A161680(A077207(n+1)+1)`
-/

namespace A077206.P18314880332267297202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 (A077207 (n + 1) + 1).toNat

end

end A077206.P18314880332267297202

/-! ## A077206.P2188802376967828552

`A286388(2*A077207(n+1))`
-/

namespace A077206.P2188802376967828552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286388 (2 * A077207 (n + 1)).toNat

end

end A077206.P2188802376967828552

/-!
# A077207: Triangular number index of A077206(n).

The programs for A077207, there is no canonical definition to state claims against.
-/

/-! ## A077207.P14544878528871299639

`floor(sqrt(2*A077206(n+1)))`
-/

namespace A077207.P14544878528871299639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (2 * A077206 (n + 1))

end

end A077207.P14544878528871299639

/-! ## A077207.P4984104076939806261

`round(sqrt((2*A077206(n+1))%A192801(3*(n+1))))`
-/

namespace A077207.P4984104076939806261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (Int.tmod (2 * A077206 (n + 1)) (A192801 (3 * (n + 1))) : ℝ))

end

end A077207.P4984104076939806261

/-!
# A077209: a(1) = 2, then the smallest squarefree number greater than the previous term that begins with the end of the previous term.

The programs for A077209, there is no canonical definition to state claims against.
-/

/-! ## A077209.P2143810392394525347

`A098752(n+3)-A098750(A098786(n))`
-/

namespace A077209.P2143810392394525347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098752 (n + 3) - A098750 (A098786 n).toNat

end

end A077209.P2143810392394525347

/-!
# A077210: a(1) = 2, a(n+1) is the smallest squarefree number greater than n*a(n).

The programs for A077210, there is no canonical definition to state claims against.
-/

/-! ## A077210.P11707443831720105360

`n*a(n-1)+A044941(A020100(n))+1` with `a(0)=2`
-/

namespace A077210.P11707443831720105360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  (n : ℤ) * a (n - 1) + (A044941 (A020100 n).toNat + 1)

end

end A077210.P11707443831720105360

/-! ## A077210.P14519111464218898596

`A384222(A369419(n+1)+1)+n*a(n-1)` with `a(0)=2`
-/

namespace A077210.P14519111464218898596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A384222 (A369419 (n + 1) + 1).toNat + (n : ℤ) * a (n - 1)

end

end A077210.P14519111464218898596

/-! ## A077210.P2198942718835818137

`A245509(A179145(n+1)+2)+n*a(n-1)` with `a(0)=2`
-/

namespace A077210.P2198942718835818137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A245509 (A179145 (n + 1) + 2).toNat + (n : ℤ) * a (n - 1)

end

end A077210.P2198942718835818137

/-! ## A077210.P8678531922128841445

`A002865(A309861(n))+n!+n!*∑[1/n!]`
-/

namespace A077210.P8678531922128841445
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (Nat.factorial n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002865 (A309861 n).toNat : ℚ) + ((Nat.factorial n : ℚ) + (Nat.factorial n : ℚ) * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A077210.P8678531922128841445

/-! ## A077210.P316496424242364861

`val(A001935(n), A046097(n+1))+n*a(n-1)+1` with `a(0)=2`
-/

namespace A077210.P316496424242364861
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.valuation (A001935 n).toNat (A046097 (n + 1)).toNat + (n * a (n - 1) + 1)

end

end A077210.P316496424242364861

/-!
# A077211: a(1) = 1; a(n+1) is the smallest square greater than n*a(n).

The programs for A077211, there is no canonical definition to state claims against.
-/

/-! ## A077211.P14487960509506340174

`(1+floor(sqrt(a(n-1)*n)))²` with `a(0)=1`
-/

namespace A077211.P14487960509506340174
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (1 + Nat.sqrt (a (n - 1) * n)) ^ 2

end

end A077211.P14487960509506340174

/-! ## A077211.P6549960811275776278

`ceil(sqrt(1+a(n-1)*n))²` with `a(0)=1`
-/

namespace A077211.P6549960811275776278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈Real.sqrt (1 + a (n - 1) * (n : ℤ) : ℝ)⌉ ^ 2

end

end A077211.P6549960811275776278

/-! ## A077211.P6929046183028948866

`ceil(sqrt(n*a(n-1)+1))^2` with `a(0)=1`
-/

namespace A077211.P6929046183028948866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈Real.sqrt ((n : ℤ) * a (n - 1) + 1 : ℝ)⌉ ^ 2

end

end A077211.P6929046183028948866

/-! ## A077211.P9096049948848797962

`A077212(1+n)²`
-/

namespace A077211.P9096049948848797962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077212 (1 + n) ^ 2

end

end A077211.P9096049948848797962

/-! ## A077211.P2208378817034750154

`A077212(n+1)^2`
-/

namespace A077211.P2208378817034750154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077212 (n + 1) ^ 2

end

end A077211.P2208378817034750154

/-! ## A077211.P6397750553514269400

`record[A077212(A152271(n))²]`
-/

namespace A077211.P6397750553514269400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077212 (A152271 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077211.P6397750553514269400

/-!
# A077212: a(n) = A077211(n)^(1/2).

The programs for A077212, the canonical program `A077212.P16698404188077678563` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077212 has offset 1).

The definition of A077212 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 121 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A077212.P434330636642289018

`A077211(n+1)^(1/2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A077212.P434330636642289018
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A077211 (n + 1) : ℝ) ^ ((1 : ℚ) / 2 : ℝ)

end

end A077212.P434330636642289018

namespace A077212

/-- `A077211(n+1)^(1/2)` -/
def P434330636642289018.Spec : Prop :=
  ∀ n, P434330636642289018.a n = (A077212 (n + 1) : ℝ)

end A077212

/-! ## A077212.P16698404188077678563

`floor(sqrt(n)*a(n-1))+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077212

/-- `floor(sqrt(n)*a(n-1))+1` -/
def P16698404188077678563.Spec : Prop :=
  ∀ n, P16698404188077678563.a n = A077212 (n + 1)

theorem P16698404188077678563.correct : P16698404188077678563.Spec := by
  intro n
  simp only [A077212, Nat.add_sub_cancel]

end A077212

/-! ## A077212.P2251833989514203378

`1-ceil(-(sqrt(n)*a(n-1)))` with `a(0)=1`
-/

namespace A077212.P2251833989514203378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - ⌈-(Real.sqrt (n : ℝ) * (a (n - 1) : ℝ))⌉

end

end A077212.P2251833989514203378

namespace A077212

/-- `1-ceil(-(sqrt(n)*a(n-1)))` -/
def P2251833989514203378.Spec : Prop :=
  ∀ n, P2251833989514203378.a n = A077212 (n + 1)

end A077212

/-! ## A077212.P17422016254299260856

`floor(a(n-1)/sqrt(1/n))+1` with `a(0)=1`
-/

namespace A077212.P17422016254299260856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(a (n - 1) : ℝ) / Real.sqrt (1 / (n : ℚ) : ℝ)⌋ + 1

end

end A077212.P17422016254299260856

namespace A077212

/-- `floor(a(n-1)/sqrt(1/n))+1` -/
def P17422016254299260856.Spec : Prop :=
  ∀ n, P17422016254299260856.a n = A077212 (n + 1)

end A077212

/-! ## A077212.P14950482560072125007

`ϕ²-(ϕ-floor(sqrt(n)*a(n-1)))` with `a(0)=1`
-/

namespace A077212.P14950482560072125007
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  Real.goldenRatio ^ 2 - (Real.goldenRatio - (⌊Real.sqrt (n : ℝ) * a (n - 1)⌋ : ℝ))

end

end A077212.P14950482560072125007

namespace A077212

/-- `ϕ²-(ϕ-floor(sqrt(n)*a(n-1)))` -/
def P14950482560072125007.Spec : Prop :=
  ∀ n, P14950482560072125007.a n = (A077212 (n + 1) : ℝ)

end A077212

/-! ## A077212.P15535123099867893723

`ceil(sqrt(n*a(n-1)²+1))` with `a(0)=1`
-/

namespace A077212.P15535123099867893723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈Real.sqrt ((n : ℤ) * a (n - 1) ^ 2 + 1 : ℝ)⌉

end

end A077212.P15535123099867893723

namespace A077212

/-- `ceil(sqrt(n*a(n-1)²+1))` -/
def P15535123099867893723.Spec : Prop :=
  ∀ n, P15535123099867893723.a n = A077212 (n + 1)

end A077212

/-! ## A077212.P8445697662422703106

`sqrt(A077211(n+1))`
-/

namespace A077212.P8445697662422703106
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A077211 (n + 1) : ℝ)

end

end A077212.P8445697662422703106

namespace A077212

/-- `sqrt(A077211(n+1))` -/
def P8445697662422703106.Spec : Prop :=
  ∀ n, P8445697662422703106.a n = (A077212 (n + 1) : ℝ)

end A077212

/-!
# A077213: a(1) = 2, a(n+1) is the smallest prime greater than n*a(n).

The programs for A077213, there is no canonical definition to state claims against.
-/

/-! ## A077213.P10417283997396919317

`A151800(a(n-1)*n)` with `a(0)=2`
-/

namespace A077213.P10417283997396919317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A151800 (a (n - 1) * (n : ℤ)).toNat

end

end A077213.P10417283997396919317

/-! ## A077213.P1180519543235361885

`A066169(n*a(n-1))` with `a(0)=2`
-/

namespace A077213.P1180519543235361885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A066169 ((n : ℤ) * a (n - 1)).toNat

end

end A077213.P1180519543235361885

/-! ## A077213.P17374423695832954539

`A266620(n*a(n-1))` with `a(0)=2`
-/

namespace A077213.P17374423695832954539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A266620 ((n : ℤ) * a (n - 1)).toNat

end

end A077213.P17374423695832954539

/-!
# A077214: a(1) = 1. a(n+1) is the smallest number which is greater than a(n), coprime to it and has a different prime signature.

The programs for A077214, there is no canonical definition to state claims against.
-/

/-! ## A077214.P16237510150087806917

`lt[A000040(n+1), A076446(A010785(n+3))]`
-/

namespace A077214.P16237510150087806917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076446 (A010785 (n + 3)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A077214.P16237510150087806917

/-! ## A077214.P8404589020243359874

`lt[A004614(n+1), A076446(A010785(n+3))]`
-/

namespace A077214.P8404589020243359874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004614 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076446 (A010785 (n + 3)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A077214.P8404589020243359874

/-! ## A077214.P15810591610128826501

`lt[A081339(n+1), A076446(A010785(n+3))]`
-/

namespace A077214.P15810591610128826501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081339 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076446 (A010785 (n + 3)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A077214.P15810591610128826501

/-!
# A077217: Prime(k) such that the prime power with largest exponent that divides the product P(k) of composite numbers between prime(k) and prime(k+1) is an odd number, i.e., if p^r and 2^s divide P(k) then r >= s, p is an odd prime.

The programs for A077217, there is no canonical definition to state claims against.
-/

/-! ## A077217.P4420361041466454188

`record[p?[A344005(A353762(n+1))]]`
-/

namespace A077217.P4420361041466454188
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344005 (A353762 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077217.P4420361041466454188

/-! ## A077217.P2772354331701277878

`p?[A030173(A343122(n+2)+n)]`
-/

namespace A077217.P2772354331701277878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030173 (A343122 (n + 2) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A077217.P2772354331701277878

/-! ## A077217.P3973785477194349125

`p?[A087572(n+2)-A034693(n+1)]`
-/

namespace A077217.P3973785477194349125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087572 (n + 2) - A034693 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A077217.P3973785477194349125

/-!
# A077218: Sum of numbers of prime factors (counted with multiplicities) of numbers between n-th and (n+1)-st prime.

The programs for A077218, the canonical program `A077218.P785408297749336745` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077218 has offset 1).

The definition of A077218 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9591 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A077218.P11000758748007679189

`Δ[A080084(1+n)]-1`
-/

namespace A077218.P11000758748007679189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080084 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A077218.P11000758748007679189

namespace A077218

/-- `Δ[A080084(1+n)]-1` -/
def P11000758748007679189.Spec : Prop :=
  ∀ n, P11000758748007679189.a n = A077218 (n + 1)

end A077218

/-! ## A077218.P6261857077085132868

`floor(A004273(Δ[A080084(n+1)])/2)`
-/

namespace A077218.P6261857077085132868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080084 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A004273 (f1 (n + 1) - f1 n).toNat : ℚ) / 2⌋

end

end A077218.P6261857077085132868

namespace A077218

/-- `floor(A004273(Δ[A080084(n+1)])/2)` -/
def P6261857077085132868.Spec : Prop :=
  ∀ n, P6261857077085132868.a n = A077218 (n + 1)

end A077218

/-! ## A077218.P536175828272294699

`A080084(n+2)-(A080084(n+1)+1)`
-/

namespace A077218.P536175828272294699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080084 (n + 2) - (A080084 (n + 1) + 1)

end

end A077218.P536175828272294699

namespace A077218

/-- `A080084(n+2)-(A080084(n+1)+1)` -/
def P536175828272294699.Spec : Prop :=
  ∀ n, P536175828272294699.a n = A077218 (n + 1)

end A077218

/-! ## A077218.P14305537452823580172

`A004524(A004273(Δ[A080084(n+1)]))`
-/

namespace A077218.P14305537452823580172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080084 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A004273 (f1 (n + 1) - f1 n).toNat).toNat

end

end A077218.P14305537452823580172

namespace A077218

/-- `A004524(A004273(Δ[A080084(n+1)]))` -/
def P14305537452823580172.Spec : Prop :=
  ∀ n, P14305537452823580172.a n = A077218 (n + 1)

end A077218

/-! ## A077218.P10419011037662653938

`A318995(A001749(Δ[A080084(n+1)]))`
-/

namespace A077218.P10419011037662653938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080084 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318995 (A001749 (f1 (n + 1) - f1 n).toNat).toNat

end

end A077218.P10419011037662653938

namespace A077218

/-- `A318995(A001749(Δ[A080084(n+1)]))` -/
def P10419011037662653938.Spec : Prop :=
  ∀ n, P10419011037662653938.a n = A077218 (n + 1)

end A077218

/-! ## A077218.P785408297749336745

`Δ[A022559(A000040(n+1))]-1`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A077218

/-- `Δ[A022559(A000040(n+1))]-1` -/
def P785408297749336745.Spec : Prop :=
  ∀ n, P785408297749336745.a n = A077218 (n + 1)

theorem P785408297749336745.correct : P785408297749336745.Spec := by
  intro n
  simp only [A077218, Nat.add_sub_cancel]

end A077218

/-! ## A077218.P838333650342362588

`Δ[A022559(A006093(n+1))]-1`
-/

namespace A077218.P838333650342362588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (A006093 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A077218.P838333650342362588

namespace A077218

/-- `Δ[A022559(A006093(n+1))]-1` -/
def P838333650342362588.Spec : Prop :=
  ∀ n, P838333650342362588.a n = A077218 (n + 1)

end A077218

/-! ## A077218.P7553807504216082478

`Δ[A022559(∑[A054541(n+1)])]-1`
-/

namespace A077218.P7553807504216082478
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A077218.P7553807504216082478

namespace A077218

/-- `Δ[A022559(∑[A054541(n+1)])]-1` -/
def P7553807504216082478.Spec : Prop :=
  ∀ n, P7553807504216082478.a n = A077218 (n + 1)

end A077218

/-! ## A077218.P9245674159122623163

`Δ[A022559(record[A000010(n+1)])]-1`
-/

namespace A077218.P9245674159122623163
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A077218.P9245674159122623163

namespace A077218

/-- `Δ[A022559(record[A000010(n+1)])]-1` -/
def P9245674159122623163.Spec : Prop :=
  ∀ n, P9245674159122623163.a n = A077218 (n + 1)

end A077218

/-! ## A077218.P15604626682771490671

`Δ[A022559(A040976(n+1)+1)]-1`
-/

namespace A077218.P15604626682771490671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (A040976 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A077218.P15604626682771490671

namespace A077218

/-- `Δ[A022559(A040976(n+1)+1)]-1` -/
def P15604626682771490671.Spec : Prop :=
  ∀ n, P15604626682771490671.a n = A077218 (n + 1)

end A077218

/-! ## A077218.P13912953602502067469

`Δ[A022559(eq[n, A000010(n+1)])]-1`
-/

namespace A077218.P13912953602502067469
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A077218.P13912953602502067469

namespace A077218

/-- `Δ[A022559(eq[n, A000010(n+1)])]-1` -/
def P13912953602502067469.Spec : Prop :=
  ∀ n, P13912953602502067469.a n = A077218 (n + 1)

end A077218

/-! ## A077218.P11316456779383079079

`Δ[A022559(record[A051698(n)])]-1`
-/

namespace A077218.P11316456779383079079
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051698 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A077218.P11316456779383079079

namespace A077218

/-- `Δ[A022559(record[A051698(n)])]-1` -/
def P11316456779383079079.Spec : Prop :=
  ∀ n, P11316456779383079079.a n = A077218 (n + 1)

end A077218

/-! ## A077218.P11306723309068739638

`Δ[A055636(A000040(1+n))]`
-/

namespace A077218.P11306723309068739638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055636 (A000040 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A077218.P11306723309068739638

namespace A077218

/-- `Δ[A055636(A000040(1+n))]` -/
def P11306723309068739638.Spec : Prop :=
  ∀ n, P11306723309068739638.a n = A077218 (n + 1)

end A077218

/-!
# A077219: Floor(geometric mean of the reduced residue system modulo n).

The programs for A077219, there is no canonical definition to state claims against.
-/

/-! ## A077219.P15699298339910079753

`A261585(A336358(3*n+2)-A175462(n))`
-/

namespace A077219.P15699298339910079753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261585 (A336358 (3 * n + 2) - A175462 n).toNat

end

end A077219.P15699298339910079753

/-! ## A077219.P10992317859452610609

`A329978(A103517(n))%A329842(n+1)`
-/

namespace A077219.P10992317859452610609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A329978 (A103517 n).toNat) (A329842 (n + 1))

end

end A077219.P10992317859452610609

/-!
# A077220: a(1) = 1; thereafter a(n) is smallest number not occurring earlier such that a(n-1)+a(n) is a triangular number.

The programs for A077220, there is no canonical definition to state claims against.
-/

/-! ## A077220.P11309207051261425924

`fo[A099130(n+1)-1]+1`
-/

namespace A077220.P11309207051261425924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099130 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A077220.P11309207051261425924

/-!
# A077221: a(0) = 0 and then alternately even and odd numbers in increasing order such that the sum of any two successive terms is a square.

The programs for A077221, the canonical program `A077221.P774876381081526617` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077221 has offset 0).

The definition of A077221 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077221.P17796535510647507730

`2*n²-n%2`
-/

namespace A077221.P17796535510647507730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n ^ 2 : ℤ) - ((n % 2 : ℕ) : ℤ)

end

end A077221.P17796535510647507730

namespace A077221

/-- `2*n²-n%2` -/
def P17796535510647507730.Spec : Prop :=
  ∀ n, P17796535510647507730.a n = A077221 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P17796535510647507730.correct : P17796535510647507730.Spec := by
  sequence_tactic Tactics.offset_window_closers [A077221] [A077221.P17796535510647507730.a, A077221.P774876381081526617.a] []

end A077221

/-! ## A077221.P774876381081526617

`ogf((x+6x^2+x^3)/(1-2x+2x^3-x^4))`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077221

/-- `ogf((x+6x^2+x^3)/(1-2x+2x^3-x^4))` -/
def P774876381081526617.Spec : Prop :=
  ∀ n, P774876381081526617.a n = A077221 n

theorem P774876381081526617.correct : P774876381081526617.Spec := by
  intro n
  simp only [A077221]

end A077221

/-! ## A077221.P5633681332112256696

`2*n²+((-1)^n-1)/2`
-/

namespace A077221.P5633681332112256696
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n ^ 2 : ℚ) + ((-1) ^ n - 1 : ℚ) / 2

end

end A077221.P5633681332112256696

namespace A077221

/-- `2*n²+((-1)^n-1)/2` -/
def P5633681332112256696.Spec : Prop :=
  ∀ n, P5633681332112256696.a n = (A077221 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5633681332112256696.correct : P5633681332112256696.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077221, Nat.add_sub_cancel, A077221.P5633681332112256696.a, A077221.P774876381081526617.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A077221

/-! ## A077221.P8640133413617045640

`and(n², -2)+n²`
-/

namespace A077221.P8640133413617045640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n ^ 2 : ℤ) (-2) + (n ^ 2 : ℤ)

end

end A077221.P8640133413617045640

namespace A077221

/-- `and(n², -2)+n²` -/
def P8640133413617045640.Spec : Prop :=
  ∀ n, P8640133413617045640.a n = A077221 n

end A077221

/-! ## A077221.P8752473092815933382

`∑[record[and(n, -6)]]-n`
-/

namespace A077221.P8752473092815933382
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-6)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A077221.P8752473092815933382

namespace A077221

/-- `∑[record[and(n, -6)]]-n` -/
def P8752473092815933382.Spec : Prop :=
  ∀ n, P8752473092815933382.a n = A077221 n

end A077221

/-! ## A077221.P3117979761200284490

`2*n²-and(1, n)`
-/

namespace A077221.P3117979761200284490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n ^ 2 : ℤ) - (Nat.land 1 n : ℤ)

end

end A077221.P3117979761200284490

namespace A077221

/-- `2*n²-and(1, n)` -/
def P3117979761200284490.Spec : Prop :=
  ∀ n, P3117979761200284490.a n = A077221 n

end A077221

/-! ## A077221.P7207155687269779459

`∑[a(n-2)+8]` with `a(0)=0, a(1)=1, a(2)=7`
-/

namespace A077221.P7207155687269779459
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 7] fun n f1 =>
  f1 (n - 2) + 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077221.P7207155687269779459

namespace A077221

/-- `∑[a(n-2)+8]` -/
def P7207155687269779459.Spec : Prop :=
  ∀ n, (P7207155687269779459.a n : ℤ) = A077221 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7207155687269779459.correct : P7207155687269779459.Spec := by
  sequence_tactic Tactics.keepers_merged [A077221] [A077221.P7207155687269779459.f1, A077221.P7207155687269779459.a, A077221.P774876381081526617.a] []

end A077221

/-! ## A077221.P11302051260042107591

`gcd(2, n)+2*n²-2`
-/

namespace A077221.P11302051260042107591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n + 2 * n ^ 2 : ℤ) - 2

end

end A077221.P11302051260042107591

namespace A077221

/-- `gcd(2, n)+2*n²-2` -/
def P11302051260042107591.Spec : Prop :=
  ∀ n, P11302051260042107591.a n = A077221 n

end A077221

/-! ## A077221.P7622040513520869235

`abs(and(1, n)-n*2*n)`
-/

namespace A077221.P7622040513520869235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Nat.land 1 n : ℤ) - (n * (2 * n) : ℤ)|

end

end A077221.P7622040513520869235

namespace A077221

/-- `abs(and(1, n)-n*2*n)` -/
def P7622040513520869235.Spec : Prop :=
  ∀ n, P7622040513520869235.a n = A077221 n

end A077221

/-! ## A077221.P3347582151634389061

`n*2*n-sqrt(and(1, n))`
-/

namespace A077221.P3347582151634389061
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n * (2 * n) : ℝ) - Real.sqrt (Nat.land 1 n : ℝ)

end

end A077221.P3347582151634389061

namespace A077221

/-- `n*2*n-sqrt(and(1, n))` -/
def P3347582151634389061.Spec : Prop :=
  ∀ n, P3347582151634389061.a n = (A077221 n : ℝ)

end A077221

/-! ## A077221.P14152289928365270856

`n*2*n-dr(and(1, n))`
-/

namespace A077221.P14152289928365270856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n * (2 * n) : ℤ) - (SequenceMachineLib.digitalRoot (Nat.land 1 n : ℤ) : ℤ)

end

end A077221.P14152289928365270856

namespace A077221

/-- `n*2*n-dr(and(1, n))` -/
def P14152289928365270856.Spec : Prop :=
  ∀ n, P14152289928365270856.a n = A077221 n

end A077221

/-! ## A077221.P5771767626402984595

`∑[∑[8-a(n-1)]]` with `a(0)=0, a(1)=1, a(2)=6`
-/

namespace A077221.P5771767626402984595
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 6] fun n f2 =>
  8 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077221.P5771767626402984595

namespace A077221

/-- `∑[∑[8-a(n-1)]]` -/
def P5771767626402984595.Spec : Prop :=
  ∀ n, P5771767626402984595.a n = A077221 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5771767626402984595.correct : P5771767626402984595.Spec := by
  sequence_tactic Tactics.keepers_merged [A077221] [A077221.P5771767626402984595.f2, A077221.P5771767626402984595.f1, A077221.P5771767626402984595.a, A077221.P774876381081526617.a] []

end A077221

/-! ## A077221.P10216308679967784170

`or(1, C(2*n, 2))+n-1`
-/

namespace A077221.P10216308679967784170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (Nat.choose (2 * n) 2) : ℤ) + ((n : ℤ) - 1)

end

end A077221.P10216308679967784170

namespace A077221

/-- `or(1, C(2*n, 2))+n-1` -/
def P10216308679967784170.Spec : Prop :=
  ∀ n, P10216308679967784170.a n = A077221 n

end A077221

/-! ## A077221.P6342529322990173923

`8*(n-1)+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A077221.P6342529322990173923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  8 * ((n : ℤ) - 1) + a (n - 2)

end

end A077221.P6342529322990173923

namespace A077221

/-- `8*(n-1)+a(n-2)` -/
def P6342529322990173923.Spec : Prop :=
  ∀ n, P6342529322990173923.a n = A077221 n

/-- Found by the tactic `generating_function`. -/
theorem P6342529322990173923.correct : P6342529322990173923.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077221, Nat.add_sub_cancel, A077221.P6342529322990173923.a, A077221.P774876381081526617.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A077221

/-! ## A077221.P10746163839830133631

`or(1, n*(2*n+1))-(n+1)`
-/

namespace A077221.P10746163839830133631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (n * (2 * n + 1)) : ℤ) - (n + 1 : ℤ)

end

end A077221.P10746163839830133631

namespace A077221

/-- `or(1, n*(2*n+1))-(n+1)` -/
def P10746163839830133631.Spec : Prop :=
  ∀ n, P10746163839830133631.a n = A077221 n

end A077221

/-! ## A077221.P15651009998800093107

`floor((2*n-1)²-a(n-1))` with `a(0)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A077221.P15651009998800093107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ((2 * n : ℤ) - 1) ^ 2 - a (n - 1)

end

end A077221.P15651009998800093107

namespace A077221

/-- `floor((2*n-1)²-a(n-1))` -/
def P15651009998800093107.Spec : Prop :=
  ∀ n, P15651009998800093107.a n = A077221 n

/-- Found by the tactic `generating_function`. -/
theorem P15651009998800093107.correct : P15651009998800093107.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077221, Nat.add_sub_cancel, A077221.P15651009998800093107.a, A077221.P774876381081526617.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A077221

/-! ## A077221.P15448816851003868815

`abs(a(n-1)-(n-1+n)²)` with `a(0)=0`
-/

namespace A077221.P15448816851003868815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  |a (n - 1) - ((n : ℤ) - 1 + (n : ℤ)) ^ 2|

end

end A077221.P15448816851003868815

namespace A077221

/-- `abs(a(n-1)-(n-1+n)²)` -/
def P15448816851003868815.Spec : Prop :=
  ∀ n, P15448816851003868815.a n = A077221 n

end A077221

/-! ## A077221.P10825731295779679879

`Δ[(n-1)²]²-floor(a(n-1))` with `a(0)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A077221.P10825731295779679879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (f1 (n + 1) - f1 n) ^ 2 - a (n - 1)

end

end A077221.P10825731295779679879

namespace A077221

/-- `Δ[(n-1)²]²-floor(a(n-1))` -/
def P10825731295779679879.Spec : Prop :=
  ∀ n, P10825731295779679879.a n = A077221 n

/-- Found by the tactic `generating_function`. -/
theorem P10825731295779679879.correct : P10825731295779679879.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077221, Nat.add_sub_cancel, A077221.P10825731295779679879.f1, A077221.P10825731295779679879.a, A077221.P774876381081526617.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A077221

/-! ## A077221.P1888519008222120065

`2*n²-Δ[n-1-a(n-1)]` with `a(0)=0`
-/

namespace A077221.P1888519008222120065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (n : ℤ) - 1 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n ^ 2 : ℤ) - (f1 (n + 1) - f1 n)

end

end A077221.P1888519008222120065

namespace A077221

/-- `2*n²-Δ[n-1-a(n-1)]` -/
def P1888519008222120065.Spec : Prop :=
  ∀ n, P1888519008222120065.a n = A077221 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1888519008222120065.correct : P1888519008222120065.Spec := by
  sequence_tactic Tactics.keepers_merged [A077221] [A077221.P1888519008222120065.f1, A077221.P1888519008222120065.a, A077221.P774876381081526617.a] []

end A077221

/-! ## A077221.P16759113794158299526

`∑[∑[A126664(n)]]`
-/

namespace A077221.P16759113794158299526
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126664 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077221.P16759113794158299526

namespace A077221

/-- `∑[∑[A126664(n)]]` -/
def P16759113794158299526.Spec : Prop :=
  ∀ n, P16759113794158299526.a n = A077221 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16759113794158299526.correct : P16759113794158299526.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077221] [A077221.P16759113794158299526.f2, A077221.P16759113794158299526.f1, A077221.P16759113794158299526.a, A077221.P774876381081526617.a] [A126664, A126664.P8984353107598702816.a]

end A077221

/-!
# A077225: Starting with a(0) = 1, smallest squarefree number k such that, for all a(m), m < n, k + a(m) is not squarefree.

The programs for A077225, there is no canonical definition to state claims against.
-/

/-! ## A077225.P15110255874827401162

`record[A114396(A316983(n))]`
-/

namespace A077225.P15110255874827401162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114396 (A316983 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077225.P15110255874827401162

/-!
# A077226: Inverse of A051261, i.e., (n, a(n), a(n)) is a winning position in 3-pile Wythoff game.

The programs for A077226, there is no canonical definition to state claims against.
-/

/-! ## A077226.P10582300999847109529

`fo[A051261(n)]`
-/

namespace A077226.P10582300999847109529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051261 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A077226.P10582300999847109529

/-!
# A077227: Triangle T(n,k) of compositions of n into exactly k parts each no more than k.

The programs for A077227, there is no canonical definition to state claims against.
-/

/-! ## A077227.P12170635861912628744

`A309858(n)-A157129(A195441(2*n))`
-/

namespace A077227.P12170635861912628744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309858 n - A157129 (A195441 (2 * n)).toNat

end

end A077227.P12170635861912628744

/-! ## A077227.P15530970793742216424

`A010060(A254729(n+4))*A331385(n)`
-/

namespace A077227.P15530970793742216424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A254729 (n + 4)).toNat * A331385 n

end

end A077227.P15530970793742216424

/-! ## A077227.P8390548288369123062

`A026729(n)*A304109(A056881(n+5))`
-/

namespace A077227.P8390548288369123062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026729 n * A304109 (A056881 (n + 5)).toNat

end

end A077227.P8390548288369123062

/-! ## A077227.P11727413703145649885

`A026729(n)%A271665(A268657(n+1))`
-/

namespace A077227.P11727413703145649885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A026729 n) (A271665 (A268657 (n + 1)).toNat)

end

end A077227.P11727413703145649885

/-! ## A077227.P4440923454459553348

`A400706(C(A123125(n), A047884(n+1)))`
-/

namespace A077227.P4440923454459553348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400706 (Nat.choose (A123125 n).toNat (A047884 (n + 1)).toNat)

end

end A077227.P4440923454459553348

/-!
# A077228: Triangle of compositions with a total that is no more than n into exactly k parts each no more than k.

The programs for A077228, there is no canonical definition to state claims against.
-/

/-! ## A077228.P11269163952910962474

`A253676(A156250(A009999(n))²)`
-/

namespace A077228.P11269163952910962474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253676 (A156250 (A009999 n).toNat ^ 2).toNat

end

end A077228.P11269163952910962474

/-! ## A077228.P3118854865950994575

`A027948(n)+A001221(A174791(n))`
-/

namespace A077228.P3118854865950994575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027948 n + A001221 (A174791 n).toNat

end

end A077228.P3118854865950994575

/-! ## A077228.P9744359357669346626

`A267517(A022171(n))%A151800(n)`
-/

namespace A077228.P9744359357669346626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267517 (A022171 n).toNat) (A151800 n)

end

end A077228.P9744359357669346626

/-! ## A077228.P1894565842663029950

`A034296(A202241(n)%A202264(n+1))`
-/

namespace A077228.P1894565842663029950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034296 (Int.tmod (A202241 n) (A202264 (n + 1))).toNat

end

end A077228.P1894565842663029950

/-!
# A077229: Number of compositions of n where the largest part is less than or equal to the number of parts.

The programs for A077229, there is no canonical definition to state claims against.
-/

/-! ## A077229.P5010828364591617687

`A098124(n)+A098125(n)`
-/

namespace A077229.P5010828364591617687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098124 n + A098125 n

end

end A077229.P5010828364591617687

/-! ## A077229.P11489670209222847892

`ceil(2^(n-1))-A348125(A028310(n))`
-/

namespace A077229.P11489670209222847892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ - A348125 (A028310 n).toNat

end

end A077229.P11489670209222847892

/-! ## A077229.P4240235670888738743

`A011782(n)+A153881(n+1)*A348125(A028310(n))`
-/

namespace A077229.P4240235670888738743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n + A153881 (n + 1) * A348125 (A028310 n).toNat

end

end A077229.P4240235670888738743

/-! ## A077229.P16475023708828110259

`A003056(A148483(n))`
-/

namespace A077229.P16475023708828110259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A148483 n).toNat

end

end A077229.P16475023708828110259

/-! ## A077229.P8736603904974972633

`A184427(A001384(n))`
-/

namespace A077229.P8736603904974972633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184427 (A001384 n).toNat

end

end A077229.P8736603904974972633

/-!
# A077232: a(n) is smallest natural number a satisfying Pell equation a^2 - d(n)*b^2= +1 or = -1, with d(n)=A000037(n) (a nonsquare). Corresponding smallest b(n)=A077233(n).

The programs for A077232, there is no canonical definition to state claims against.
-/

/-! ## A077232.P8610396291876178988

`A006702(comp[n²])`
-/

namespace A077232.P8610396291876178988
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006702 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A077232.P8610396291876178988

/-! ## A077232.P2563971283104496159

`A341862(comp[n²])/2`
-/

namespace A077232.P2563971283104496159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A341862 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) : ℚ) / 2

end

end A077232.P2563971283104496159

/-!
# A077233: a(n) is smallest natural number a satisfying Pell equation b^2- d(n)*a^2= +1 or = -1, with d(n)=A000037(n) (nonsquare). Corresponding smallest b(n)=A077232(n).

The programs for A077233, there is no canonical definition to state claims against.
-/

/-! ## A077233.P11215344258037438512

`A006703(comp[n²])`
-/

namespace A077233.P11215344258037438512
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006703 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A077233.P11215344258037438512

/-!
# A077234: Bisection (odd part) of Chebyshev sequence with Diophantine property.

The programs for A077234, the canonical program `A077234.P12622536269084861417` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077234 has offset 0).

The definition of A077234 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077234.P2163724755326734574

`ogf((2+x)/(1-4x+x^2))`
-/

namespace A077234.P2163724755326734574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1] [1, -4, 1] n

end

end A077234.P2163724755326734574

namespace A077234

/-- `ogf((2+x)/(1-4x+x^2))` -/
def P2163724755326734574.Spec : Prop :=
  ∀ n, P2163724755326734574.a n = A077234 n

/-- Found by the tactic `generating_function`. -/
theorem P2163724755326734574.correct : P2163724755326734574.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077234, Nat.add_sub_cancel, A077234.P2163724755326734574.a, A077234.P12622536269084861417.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A077234

/-! ## A077234.P12622536269084861417

`4*a(n-1)-a(n-2)` with `a(0)=2, a(1)=9`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077234

/-- `4*a(n-1)-a(n-2)` -/
def P12622536269084861417.Spec : Prop :=
  ∀ n, P12622536269084861417.a n = A077234 n

theorem P12622536269084861417.correct : P12622536269084861417.Spec := by
  intro n
  simp only [A077234]

end A077234

/-! ## A077234.P5197315383394616697

`ceil((sqrt(3)+2)*a(n-1))` with `a(0)=2, a(1)=9`
-/

namespace A077234.P5197315383394616697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 9] fun n a =>
  ⌈(Real.sqrt (3 : ℝ) + 2) * (a (n - 1) : ℝ)⌉

end

end A077234.P5197315383394616697

namespace A077234

/-- `ceil((sqrt(3)+2)*a(n-1))` -/
def P5197315383394616697.Spec : Prop :=
  ∀ n, P5197315383394616697.a n = A077234 n

end A077234

/-! ## A077234.P68650770270547514

`round((sqrt(3)+2)*a(n-1))` with `a(0)=2, a(1)=9`
-/

namespace A077234.P68650770270547514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 9] fun n a =>
  SequenceMachineLib.roundAway ((Real.sqrt (3 : ℝ) + 2) * (a (n - 1) : ℝ))

end

end A077234.P68650770270547514

namespace A077234

/-- `round((sqrt(3)+2)*a(n-1))` -/
def P68650770270547514.Spec : Prop :=
  ∀ n, P68650770270547514.a n = A077234 n

end A077234

/-! ## A077234.P7258608351200026841

`-round(a(n-1)/(sqrt(3)-2))` with `a(0)=2, a(1)=9`
-/

namespace A077234.P7258608351200026841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 9] fun n a =>
  -SequenceMachineLib.roundAway ((a (n - 1) : ℝ) / (Real.sqrt (3 : ℝ) - 2))

end

end A077234.P7258608351200026841

namespace A077234

/-- `-round(a(n-1)/(sqrt(3)-2))` -/
def P7258608351200026841.Spec : Prop :=
  ∀ n, P7258608351200026841.a n = A077234 n

end A077234

/-! ## A077234.P15304051660082577815

`a(n-1)/(1/2)²-a(n-2)` with `a(0)=2, a(1)=9`
-/

namespace A077234.P15304051660082577815
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 9] fun n a =>
  a (n - 1) / ((1 : ℚ) / 2) ^ 2 - a (n - 2)

end

end A077234.P15304051660082577815

namespace A077234

/-- `a(n-1)/(1/2)²-a(n-2)` -/
def P15304051660082577815.Spec : Prop :=
  ∀ n, P15304051660082577815.a n = (A077234 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15304051660082577815.correct : P15304051660082577815.Spec := by
  sequence_tactic Tactics.offset_window_closers [A077234] [A077234.P15304051660082577815.a, A077234.P12622536269084861417.a] []

end A077234

/-! ## A077234.P672103081709095354

`A077237(Δ[n²])`
-/

namespace A077234.P672103081709095354
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077237 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A077234.P672103081709095354

namespace A077234

/-- `A077237(Δ[n²])` -/
def P672103081709095354.Spec : Prop :=
  ∀ n, P672103081709095354.a n = A077234 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P672103081709095354.correct : P672103081709095354.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077234] [A077234.P672103081709095354.f1, A077234.P672103081709095354.a, A077234.P12622536269084861417.a] [A077237, A077237.P4194021742550917797.a]

end A077234

/-! ## A077234.P1658919130338207073

`A054485(n)+A001075(n)`
-/

namespace A077234.P1658919130338207073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054485 n + A001075 n

end

end A077234.P1658919130338207073

namespace A077234

/-- `A054485(n)+A001075(n)` -/
def P1658919130338207073.Spec : Prop :=
  ∀ n, P1658919130338207073.a n = A077234 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1658919130338207073.correct : P1658919130338207073.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077234] [A077234.P1658919130338207073.a, A077234.P12622536269084861417.a] [A001075, A001075.P11337327749206570882.a, A054485, A054485.P7681277805820408975.a]

end A077234

/-! ## A077234.P94415353385461462

`A055845(n)+A001835(n)`
-/

namespace A077234.P94415353385461462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055845 n + A001835 n

end

end A077234.P94415353385461462

namespace A077234

/-- `A055845(n)+A001835(n)` -/
def P94415353385461462.Spec : Prop :=
  ∀ n, P94415353385461462.a n = A077234 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P94415353385461462.correct : P94415353385461462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077234] [A077234.P94415353385461462.a, A077234.P12622536269084861417.a] [A001835, A001835.P17952656133348368422.a, A055845, A055845.P16576345818623768086.a]

end A077234

/-! ## A077234.P6993600028951535749

`A231896(n)+A144721(n)`
-/

namespace A077234.P6993600028951535749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231896 n + A144721 n

end

end A077234.P6993600028951535749

namespace A077234

/-- `A231896(n)+A144721(n)` -/
def P6993600028951535749.Spec : Prop :=
  ∀ n, P6993600028951535749.a n = A077234 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6993600028951535749.correct : P6993600028951535749.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077234] [A077234.P6993600028951535749.a, A077234.P12622536269084861417.a] [A144721, A144721.P461849978553322276.a, A231896, A231896.P4337462992292041080.a]

end A077234

/-! ## A077234.P7273784310630824299

`A001834(n)+Δ[A061278(n)]`
-/

namespace A077234.P7273784310630824299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061278 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001834 n + (f1 (n + 1) - f1 n)

end

end A077234.P7273784310630824299

namespace A077234

/-- `A001834(n)+Δ[A061278(n)]` -/
def P7273784310630824299.Spec : Prop :=
  ∀ n, P7273784310630824299.a n = A077234 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7273784310630824299.correct : P7273784310630824299.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077234] [A077234.P7273784310630824299.f1, A077234.P7273784310630824299.a, A077234.P12622536269084861417.a] [A001834, A001834.P9583742377851660408.a, A061278, A061278.P11758963265108169364.a]

end A077234

/-! ## A077234.P7574147342282111182

`A001834(n)+A001353(n+1)`
-/

namespace A077234.P7574147342282111182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001834 n + A001353 (n + 1)

end

end A077234.P7574147342282111182

namespace A077234

/-- `A001834(n)+A001353(n+1)` -/
def P7574147342282111182.Spec : Prop :=
  ∀ n, P7574147342282111182.a n = A077234 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7574147342282111182.correct : P7574147342282111182.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077234] [A077234.P7574147342282111182.a, A077234.P12622536269084861417.a] [A001353, A001353.P13512861713370832559.a, A001834, A001834.P9583742377851660408.a]

end A077234

/-! ## A077234.P4161181573780489297

`A052530(n)+A001075(n+1)`
-/

namespace A077234.P4161181573780489297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052530 n + A001075 (n + 1)

end

end A077234.P4161181573780489297

namespace A077234

/-- `A052530(n)+A001075(n+1)` -/
def P4161181573780489297.Spec : Prop :=
  ∀ n, P4161181573780489297.a n = A077234 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4161181573780489297.correct : P4161181573780489297.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077234] [A077234.P4161181573780489297.a, A077234.P12622536269084861417.a] [A001075, A001075.P11337327749206570882.a, A052530, A052530.P4486985900610601816.a]

end A077234

/-! ## A077234.P943178925823819649

`A052530(n+1)+A001353(n)`
-/

namespace A077234.P943178925823819649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052530 (n + 1) + A001353 n

end

end A077234.P943178925823819649

namespace A077234

/-- `A052530(n+1)+A001353(n)` -/
def P943178925823819649.Spec : Prop :=
  ∀ n, P943178925823819649.a n = A077234 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P943178925823819649.correct : P943178925823819649.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077234] [A077234.P943178925823819649.a, A077234.P12622536269084861417.a] [A001353, A001353.P13512861713370832559.a, A052530, A052530.P4486985900610601816.a]

end A077234

/-! ## A077234.P4266955765089984076

`A054491(n)+A001835(n+1)`
-/

namespace A077234.P4266955765089984076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054491 n + A001835 (n + 1)

end

end A077234.P4266955765089984076

namespace A077234

/-- `A054491(n)+A001835(n+1)` -/
def P4266955765089984076.Spec : Prop :=
  ∀ n, P4266955765089984076.a n = A077234 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4266955765089984076.correct : P4266955765089984076.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077234] [A077234.P4266955765089984076.a, A077234.P12622536269084861417.a] [A001835, A001835.P17952656133348368422.a, A054491, A054491.P5284808898361570194.a]

end A077234

/-! ## A077234.P11368564130332180318

`A079935(n+1)+A054491(n)`
-/

namespace A077234.P11368564130332180318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079935 (n + 1) + A054491 n

end

end A077234.P11368564130332180318

namespace A077234

/-- `A079935(n+1)+A054491(n)` -/
def P11368564130332180318.Spec : Prop :=
  ∀ n, P11368564130332180318.a n = A077234 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11368564130332180318.correct : P11368564130332180318.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077234] [A077234.P11368564130332180318.a, A077234.P12622536269084861417.a] [A054491, A054491.P5284808898361570194.a, A079935, A079935.P8837609554070530735.a]

end A077234

/-! ## A077234.P11005915692381853333

`A001834(n)-A106707(n+1)`
-/

namespace A077234.P11005915692381853333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001834 n - A106707 (n + 1)

end

end A077234.P11005915692381853333

namespace A077234

/-- `A001834(n)-A106707(n+1)` -/
def P11005915692381853333.Spec : Prop :=
  ∀ n, P11005915692381853333.a n = A077234 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11005915692381853333.correct : P11005915692381853333.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077234] [A077234.P11005915692381853333.a, A077234.P12622536269084861417.a] [A001834, A001834.P9583742377851660408.a, A106707, A106707.P467990136795639028.a, A001353, A001353.P13512861713370832559.a]

end A077234

/-! ## A077234.P2708553456926893089

`A052530(n+1)-A106707(n)`
-/

namespace A077234.P2708553456926893089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052530 (n + 1) - A106707 n

end

end A077234.P2708553456926893089

namespace A077234

/-- `A052530(n+1)-A106707(n)` -/
def P2708553456926893089.Spec : Prop :=
  ∀ n, P2708553456926893089.a n = A077234 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2708553456926893089.correct : P2708553456926893089.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077234] [A077234.P2708553456926893089.a, A077234.P12622536269084861417.a] [A052530, A052530.P4486985900610601816.a, A106707, A106707.P467990136795639028.a, A001353, A001353.P13512861713370832559.a]

end A077234

/-! ## A077234.P10962396489948519554

`A102871(n+1)-A101879(n)`
-/

namespace A077234.P10962396489948519554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102871 (n + 1) - A101879 n

end

end A077234.P10962396489948519554

namespace A077234

/-- `A102871(n+1)-A101879(n)` -/
def P10962396489948519554.Spec : Prop :=
  ∀ n, P10962396489948519554.a n = A077234 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10962396489948519554.correct : P10962396489948519554.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077234] [A077234.P10962396489948519554.a, A077234.P12622536269084861417.a] [A101879, A101879.P8864909696960729645.a, A102871, A102871.P8703874535526848163.a]

end A077234

/-! ## A077234.P11105355501895088221

`A001835(n+2)-A001075(n)`
-/

namespace A077234.P11105355501895088221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001835 (n + 2) - A001075 n

end

end A077234.P11105355501895088221

namespace A077234

/-- `A001835(n+2)-A001075(n)` -/
def P11105355501895088221.Spec : Prop :=
  ∀ n, P11105355501895088221.a n = A077234 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11105355501895088221.correct : P11105355501895088221.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077234] [A077234.P11105355501895088221.a, A077234.P12622536269084861417.a] [A001075, A001075.P11337327749206570882.a, A001835, A001835.P17952656133348368422.a]

end A077234

/-!
# A077235: Bisection (odd part) of Chebyshev sequence with Diophantine property.

The programs for A077235, the canonical program `A077235.P6251290856030080088` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077235 has offset 0).

The definition of A077235 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077235.P12378977514208945612

`ogf((5-4x)/(1-4x+x^2))`
-/

namespace A077235.P12378977514208945612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -4] [1, -4, 1] n

end

end A077235.P12378977514208945612

namespace A077235

/-- `ogf((5-4x)/(1-4x+x^2))` -/
def P12378977514208945612.Spec : Prop :=
  ∀ n, P12378977514208945612.a n = A077235 n

/-- Found by the tactic `generating_function`. -/
theorem P12378977514208945612.correct : P12378977514208945612.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077235, Nat.add_sub_cancel, A077235.P12378977514208945612.a, A077235.P6251290856030080088.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A077235

/-! ## A077235.P6251290856030080088

`4*a(n-1)-a(n-2)` with `a(0)=5, a(1)=16`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077235

/-- `4*a(n-1)-a(n-2)` -/
def P6251290856030080088.Spec : Prop :=
  ∀ n, P6251290856030080088.a n = A077235 n

theorem P6251290856030080088.correct : P6251290856030080088.Spec := by
  intro n
  simp only [A077235]

end A077235

/-! ## A077235.P5449007582851437165

`floor((sqrt(3)+2)*a(n-1))` with `a(0)=5, a(1)=16`
-/

namespace A077235.P5449007582851437165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 16] fun n a =>
  ⌊(Real.sqrt (3 : ℝ) + 2) * (a (n - 1) : ℝ)⌋

end

end A077235.P5449007582851437165

namespace A077235

/-- `floor((sqrt(3)+2)*a(n-1))` -/
def P5449007582851437165.Spec : Prop :=
  ∀ n, P5449007582851437165.a n = A077235 n

end A077235

/-! ## A077235.P2363663064822381177

`a(n-1)/(1/2)²-a(n-2)` with `a(0)=5, a(1)=16`
-/

namespace A077235.P2363663064822381177
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [5, 16] fun n a =>
  a (n - 1) / ((1 : ℚ) / 2) ^ 2 - a (n - 2)

end

end A077235.P2363663064822381177

namespace A077235

/-- `a(n-1)/(1/2)²-a(n-2)` -/
def P2363663064822381177.Spec : Prop :=
  ∀ n, P2363663064822381177.a n = (A077235 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P2363663064822381177.correct : P2363663064822381177.Spec := by
  sequence_tactic Tactics.offset_window_closers [A077235] [A077235.P2363663064822381177.a, A077235.P6251290856030080088.a] []

end A077235

/-! ## A077235.P2970487553104086673

`A077238(Δ[n²])`
-/

namespace A077235.P2970487553104086673
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077238 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A077235.P2970487553104086673

namespace A077235

/-- `A077238(Δ[n²])` -/
def P2970487553104086673.Spec : Prop :=
  ∀ n, P2970487553104086673.a n = A077235 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2970487553104086673.correct : P2970487553104086673.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077235] [A077235.P2970487553104086673.f1, A077235.P2970487553104086673.a, A077235.P6251290856030080088.a] [A077238, A077238.P5403254022117692508.a]

end A077235

/-! ## A077235.P11364733240680908391

`A010905(n)+A001835(n)`
-/

namespace A077235.P11364733240680908391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010905 n + A001835 n

end

end A077235.P11364733240680908391

namespace A077235

/-- `A010905(n)+A001835(n)` -/
def P11364733240680908391.Spec : Prop :=
  ∀ n, P11364733240680908391.a n = A077235 n

end A077235

/-! ## A077235.P1924867591351631805

`A077236(n)+A001834(n)`
-/

namespace A077235.P1924867591351631805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077236 n + A001834 n

end

end A077235.P1924867591351631805

namespace A077235

/-- `A077236(n)+A001834(n)` -/
def P1924867591351631805.Spec : Prop :=
  ∀ n, P1924867591351631805.a n = A077235 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1924867591351631805.correct : P1924867591351631805.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077235] [A077235.P1924867591351631805.a, A077235.P6251290856030080088.a] [A001834, A001834.P9583742377851660408.a, A077236, A077236.P12637168139624556619.a]

end A077235

/-! ## A077235.P9347630848389754714

`A057819(n)+A054485(n)`
-/

namespace A077235.P9347630848389754714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057819 n + A054485 n

end

end A077235.P9347630848389754714

namespace A077235

/-- `A057819(n)+A054485(n)` -/
def P9347630848389754714.Spec : Prop :=
  ∀ n, P9347630848389754714.a n = A077235 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9347630848389754714.correct : P9347630848389754714.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077235] [A077235.P9347630848389754714.a, A077235.P6251290856030080088.a] [A054485, A054485.P7681277805820408975.a, A057819, A057819.P17947292563105303424.a]

end A077235

/-! ## A077235.P2191410933361103925

`A162563(n)+A005320(n)`
-/

namespace A077235.P2191410933361103925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162563 n + A005320 n

end

end A077235.P2191410933361103925

namespace A077235

/-- `A162563(n)+A005320(n)` -/
def P2191410933361103925.Spec : Prop :=
  ∀ n, P2191410933361103925.a n = A077235 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2191410933361103925.correct : P2191410933361103925.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077235] [A077235.P2191410933361103925.a, A077235.P6251290856030080088.a] [A005320, A005320.P13982231631067851633.a, A162563, A162563.P7324718677832304946.a]

end A077235

/-! ## A077235.P15295782313523146386

`A003500(n)+∑[A082841(n)]`
-/

namespace A077235.P15295782313523146386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082841 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003500 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077235.P15295782313523146386

namespace A077235

/-- `A003500(n)+∑[A082841(n)]` -/
def P15295782313523146386.Spec : Prop :=
  ∀ n, P15295782313523146386.a n = A077235 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15295782313523146386.correct : P15295782313523146386.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077235] [A077235.P15295782313523146386.f1, A077235.P15295782313523146386.a, A077235.P6251290856030080088.a] [A003500, A003500.P8204487719202750174.a, A082841, A082841.P4312559891400620708.a]

end A077235

/-! ## A077235.P13526658505935503806

`A001075(n)+Δ[A001834(n)]`
-/

namespace A077235.P13526658505935503806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001834 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001075 n + (f1 (n + 1) - f1 n)

end

end A077235.P13526658505935503806

namespace A077235

/-- `A001075(n)+Δ[A001834(n)]` -/
def P13526658505935503806.Spec : Prop :=
  ∀ n, P13526658505935503806.a n = A077235 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13526658505935503806.correct : P13526658505935503806.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077235] [A077235.P13526658505935503806.f1, A077235.P13526658505935503806.a, A077235.P6251290856030080088.a] [A001075, A001075.P11337327749206570882.a, A001834, A001834.P9583742377851660408.a]

end A077235

/-! ## A077235.P14117436328934705423

`A082841(n)+Δ[A001571(n)]`
-/

namespace A077235.P14117436328934705423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001571 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082841 n + (f1 (n + 1) - f1 n)

end

end A077235.P14117436328934705423

namespace A077235

/-- `A082841(n)+Δ[A001571(n)]` -/
def P14117436328934705423.Spec : Prop :=
  ∀ n, P14117436328934705423.a n = A077235 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14117436328934705423.correct : P14117436328934705423.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077235] [A077235.P14117436328934705423.f1, A077235.P14117436328934705423.a, A077235.P6251290856030080088.a] [A001571, A001571.P17712931005654912009.a, A082841, A082841.P4312559891400620708.a]

end A077235

/-! ## A077235.P2264824231631231516

`A082841(n)+Δ[A082840(n)]`
-/

namespace A077235.P2264824231631231516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082840 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082841 n + (f1 (n + 1) - f1 n)

end

end A077235.P2264824231631231516

namespace A077235

/-- `A082841(n)+Δ[A082840(n)]` -/
def P2264824231631231516.Spec : Prop :=
  ∀ n, P2264824231631231516.a n = A077235 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2264824231631231516.correct : P2264824231631231516.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077235] [A077235.P2264824231631231516.f1, A077235.P2264824231631231516.a, A077235.P6251290856030080088.a] [A082840, A082840.P18327822922524373484.a, A082841, A082841.P4312559891400620708.a]

end A077235

/-! ## A077235.P13680883580497973333

`A082841(n)+Δ[A102871(n)]`
-/

namespace A077235.P13680883580497973333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102871 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082841 n + (f1 (n + 1) - f1 n)

end

end A077235.P13680883580497973333

namespace A077235

/-- `A082841(n)+Δ[A102871(n)]` -/
def P13680883580497973333.Spec : Prop :=
  ∀ n, P13680883580497973333.a n = A077235 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13680883580497973333.correct : P13680883580497973333.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077235] [A077235.P13680883580497973333.f1, A077235.P13680883580497973333.a, A077235.P6251290856030080088.a] [A082841, A082841.P4312559891400620708.a, A102871, A102871.P8703874535526848163.a]

end A077235

/-! ## A077235.P12974940113047593785

`Δ[A077234(n)]-A077234(n)`
-/

namespace A077235.P12974940113047593785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077234 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A077234 n

end

end A077235.P12974940113047593785

namespace A077235

/-- `Δ[A077234(n)]-A077234(n)` -/
def P12974940113047593785.Spec : Prop :=
  ∀ n, P12974940113047593785.a n = A077235 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12974940113047593785.correct : P12974940113047593785.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077235] [A077235.P12974940113047593785.f1, A077235.P12974940113047593785.a, A077235.P6251290856030080088.a] [A077234, A077234.P12622536269084861417.a]

end A077235

/-! ## A077235.P11070651538165478685

`A003500(n+1)+A001075(n)`
-/

namespace A077235.P11070651538165478685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003500 (n + 1) + A001075 n

end

end A077235.P11070651538165478685

namespace A077235

/-- `A003500(n+1)+A001075(n)` -/
def P11070651538165478685.Spec : Prop :=
  ∀ n, P11070651538165478685.a n = A077235 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11070651538165478685.correct : P11070651538165478685.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077235] [A077235.P11070651538165478685.a, A077235.P6251290856030080088.a] [A001075, A001075.P11337327749206570882.a, A003500, A003500.P8204487719202750174.a]

end A077235

/-! ## A077235.P12679696910463688246

`A005320(n+1)+A003500(n)`
-/

namespace A077235.P12679696910463688246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005320 (n + 1) + A003500 n

end

end A077235.P12679696910463688246

namespace A077235

/-- `A005320(n+1)+A003500(n)` -/
def P12679696910463688246.Spec : Prop :=
  ∀ n, P12679696910463688246.a n = A077235 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12679696910463688246.correct : P12679696910463688246.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077235] [A077235.P12679696910463688246.a, A077235.P6251290856030080088.a] [A003500, A003500.P8204487719202750174.a, A005320, A005320.P13982231631067851633.a]

end A077235

/-! ## A077235.P4271766935556908307

`A082841(n)+A001075(n+1)`
-/

namespace A077235.P4271766935556908307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082841 n + A001075 (n + 1)

end

end A077235.P4271766935556908307

namespace A077235

/-- `A082841(n)+A001075(n+1)` -/
def P4271766935556908307.Spec : Prop :=
  ∀ n, P4271766935556908307.a n = A077235 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4271766935556908307.correct : P4271766935556908307.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077235] [A077235.P4271766935556908307.a, A077235.P6251290856030080088.a] [A001075, A001075.P11337327749206570882.a, A082841, A082841.P4312559891400620708.a]

end A077235

/-! ## A077235.P8073715218729273995

`A121401(n)+A016064(n+1)`
-/

namespace A077235.P8073715218729273995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121401 n + A016064 (n + 1)

end

end A077235.P8073715218729273995

namespace A077235

/-- `A121401(n)+A016064(n+1)` -/
def P8073715218729273995.Spec : Prop :=
  ∀ n, P8073715218729273995.a n = A077235 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8073715218729273995.correct : P8073715218729273995.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077235] [A077235.P8073715218729273995.a, A077235.P6251290856030080088.a] [A016064, A016064.P1719532868807128248.a, A121401, A121401.P16705120384378547019.a]

end A077235

/-! ## A077235.P17185335528710535668

`A335025(n+1)+A092184(n)`
-/

namespace A077235.P17185335528710535668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335025 (n + 1) + A092184 n

end

end A077235.P17185335528710535668

namespace A077235

/-- `A335025(n+1)+A092184(n)` -/
def P17185335528710535668.Spec : Prop :=
  ∀ n, P17185335528710535668.a n = A077235 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17185335528710535668.correct : P17185335528710535668.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077235] [A077235.P17185335528710535668.a, A077235.P6251290856030080088.a] [A092184, A092184.P3874901060963972069.a, A335025, A335025.P6258242990460373930.a]

end A077235

/-!
# A077236: a(n) = 4*a(n-1) - a(n-2) with a(0) = 4 and a(1) = 11.

The programs for A077236, the canonical program `A077236.P12637168139624556619` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077236 has offset 0).

The definition of A077236 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)-a(n-2)` (program `A077236.P12637168139624556619`, by `A077236.P12637168139624556619.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A077236.P17479098752081030230

`ogf((4-5x)/(1-4x+x^2))`
-/

namespace A077236.P17479098752081030230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -5] [1, -4, 1] n

end

end A077236.P17479098752081030230

namespace A077236

/-- `ogf((4-5x)/(1-4x+x^2))` -/
def P17479098752081030230.Spec : Prop :=
  ∀ n, P17479098752081030230.a n = A077236 n

/-- Found by the tactic `generating_function`. -/
theorem P17479098752081030230.correct : P17479098752081030230.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077236, Nat.add_sub_cancel, A077236.P17479098752081030230.a, A077236.P12637168139624556619.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A077236

/-! ## A077236.P12637168139624556619

`4*a(n-1)-a(n-2)` with `a(0)=4, a(1)=11`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077236

/-- `4*a(n-1)-a(n-2)` -/
def P12637168139624556619.Spec : Prop :=
  ∀ n, P12637168139624556619.a n = A077236 n

theorem P12637168139624556619.correct : P12637168139624556619.Spec := by
  intro n
  simp only [A077236]

end A077236

/-! ## A077236.P4476359214686493204

`A077238(2*n)`
-/

namespace A077236.P4476359214686493204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077238 (2 * n)

end

end A077236.P4476359214686493204

namespace A077236

/-- `A077238(2*n)` -/
def P4476359214686493204.Spec : Prop :=
  ∀ n, P4476359214686493204.a n = A077236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4476359214686493204.correct : P4476359214686493204.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077236] [A077236.P4476359214686493204.a, A077236.P12637168139624556619.a] [A077238, A077238.P5403254022117692508.a]

end A077236

/-! ## A077236.P151487751981447617

`record[A077238(and(n, n+1))]`
-/

namespace A077236.P151487751981447617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077238 (Nat.land n (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077236.P151487751981447617

namespace A077236

/-- `record[A077238(and(n, n+1))]` -/
def P151487751981447617.Spec : Prop :=
  ∀ n, P151487751981447617.a n = A077236 n

end A077236

/-! ## A077236.P14839847395199775889

`∑{#}[n, C(n, #)*A162559(#)]`
-/

namespace A077236.P14839847395199775889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A162559 k

end

end A077236.P14839847395199775889

namespace A077236

/-- `∑{#}[n, C(n, #)*A162559(#)]` -/
def P14839847395199775889.Spec : Prop :=
  ∀ n, P14839847395199775889.a n = A077236 n

end A077236

/-! ## A077236.P15595086437201663064

`record[gcd(val(n+1, 2), A077238(n))]`
-/

namespace A077236.P15595086437201663064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.valuation (n + 1) 2 : ℤ) (A077238 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077236.P15595086437201663064

namespace A077236

/-- `record[gcd(val(n+1, 2), A077238(n))]` -/
def P15595086437201663064.Spec : Prop :=
  ∀ n, (P15595086437201663064.a n : ℤ) = A077236 n

end A077236

/-! ## A077236.P9943385766088731846

`A082841(n)+A001075(n)`
-/

namespace A077236.P9943385766088731846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082841 n + A001075 n

end

end A077236.P9943385766088731846

namespace A077236

/-- `A082841(n)+A001075(n)` -/
def P9943385766088731846.Spec : Prop :=
  ∀ n, P9943385766088731846.a n = A077236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9943385766088731846.correct : P9943385766088731846.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077236] [A077236.P9943385766088731846.a, A077236.P12637168139624556619.a] [A001075, A001075.P11337327749206570882.a, A082841, A082841.P4312559891400620708.a]

end A077236

/-! ## A077236.P6331867452070989212

`A057819(n)+A052530(n)`
-/

namespace A077236.P6331867452070989212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057819 n + A052530 n

end

end A077236.P6331867452070989212

namespace A077236

/-- `A057819(n)+A052530(n)` -/
def P6331867452070989212.Spec : Prop :=
  ∀ n, P6331867452070989212.a n = A077236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6331867452070989212.correct : P6331867452070989212.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077236] [A077236.P6331867452070989212.a, A077236.P12637168139624556619.a] [A052530, A052530.P4486985900610601816.a, A057819, A057819.P17947292563105303424.a]

end A077236

/-! ## A077236.P2951734496755020648

`A102206(n)+A016064(n)`
-/

namespace A077236.P2951734496755020648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102206 n + A016064 n

end

end A077236.P2951734496755020648

namespace A077236

/-- `A102206(n)+A016064(n)` -/
def P2951734496755020648.Spec : Prop :=
  ∀ n, P2951734496755020648.a n = A077236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2951734496755020648.correct : P2951734496755020648.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077236] [A077236.P2951734496755020648.a, A077236.P12637168139624556619.a] [A016064, A016064.P1719532868807128248.a, A102206, A102206.P5618594336050092166.a]

end A077236

/-! ## A077236.P10865895900249191124

`A003500(n)+Δ[A001571(n)]`
-/

namespace A077236.P10865895900249191124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001571 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003500 n + (f1 (n + 1) - f1 n)

end

end A077236.P10865895900249191124

namespace A077236

/-- `A003500(n)+Δ[A001571(n)]` -/
def P10865895900249191124.Spec : Prop :=
  ∀ n, P10865895900249191124.a n = A077236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10865895900249191124.correct : P10865895900249191124.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077236] [A077236.P10865895900249191124.f1, A077236.P10865895900249191124.a, A077236.P12637168139624556619.a] [A001571, A001571.P17712931005654912009.a, A003500, A003500.P8204487719202750174.a]

end A077236

/-! ## A077236.P8864594675072664047

`A003500(n)+Δ[A082840(n)]`
-/

namespace A077236.P8864594675072664047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082840 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003500 n + (f1 (n + 1) - f1 n)

end

end A077236.P8864594675072664047

namespace A077236

/-- `A003500(n)+Δ[A082840(n)]` -/
def P8864594675072664047.Spec : Prop :=
  ∀ n, P8864594675072664047.a n = A077236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8864594675072664047.correct : P8864594675072664047.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077236] [A077236.P8864594675072664047.f1, A077236.P8864594675072664047.a, A077236.P12637168139624556619.a] [A003500, A003500.P8204487719202750174.a, A082840, A082840.P18327822922524373484.a]

end A077236

/-! ## A077236.P13776786650700627128

`A003500(n)+Δ[A102871(n)]`
-/

namespace A077236.P13776786650700627128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102871 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003500 n + (f1 (n + 1) - f1 n)

end

end A077236.P13776786650700627128

namespace A077236

/-- `A003500(n)+Δ[A102871(n)]` -/
def P13776786650700627128.Spec : Prop :=
  ∀ n, P13776786650700627128.a n = A077236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13776786650700627128.correct : P13776786650700627128.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077236] [A077236.P13776786650700627128.f1, A077236.P13776786650700627128.a, A077236.P12637168139624556619.a] [A003500, A003500.P8204487719202750174.a, A102871, A102871.P8703874535526848163.a]

end A077236

/-! ## A077236.P17830796096096155745

`A003500(n)+A001075(n+1)`
-/

namespace A077236.P17830796096096155745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003500 n + A001075 (n + 1)

end

end A077236.P17830796096096155745

namespace A077236

/-- `A003500(n)+A001075(n+1)` -/
def P17830796096096155745.Spec : Prop :=
  ∀ n, P17830796096096155745.a n = A077236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17830796096096155745.correct : P17830796096096155745.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077236] [A077236.P17830796096096155745.a, A077236.P12637168139624556619.a] [A001075, A001075.P11337327749206570882.a, A003500, A003500.P8204487719202750174.a]

end A077236

/-! ## A077236.P12504905790285107869

`A121401(n+1)+A016064(n)`
-/

namespace A077236.P12504905790285107869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121401 (n + 1) + A016064 n

end

end A077236.P12504905790285107869

namespace A077236

/-- `A121401(n+1)+A016064(n)` -/
def P12504905790285107869.Spec : Prop :=
  ∀ n, P12504905790285107869.a n = A077236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12504905790285107869.correct : P12504905790285107869.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077236] [A077236.P12504905790285107869.a, A077236.P12637168139624556619.a] [A016064, A016064.P1719532868807128248.a, A121401, A121401.P16705120384378547019.a]

end A077236

/-! ## A077236.P14086837491982316589

`A151961(n+1)+A001834(n)`
-/

namespace A077236.P14086837491982316589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151961 (n + 1) + A001834 n

end

end A077236.P14086837491982316589

namespace A077236

/-- `A151961(n+1)+A001834(n)` -/
def P14086837491982316589.Spec : Prop :=
  ∀ n, P14086837491982316589.a n = A077236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14086837491982316589.correct : P14086837491982316589.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077236] [A077236.P14086837491982316589.a, A077236.P12637168139624556619.a] [A001834, A001834.P9583742377851660408.a, A151961, A151961.P18438859074737648308.a]

end A077236

/-! ## A077236.P947891190600064122

`A082841(n)+A092184(n)+1`
-/

namespace A077236.P947891190600064122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082841 n + (A092184 n + 1)

end

end A077236.P947891190600064122

namespace A077236

/-- `A082841(n)+A092184(n)+1` -/
def P947891190600064122.Spec : Prop :=
  ∀ n, P947891190600064122.a n = A077236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P947891190600064122.correct : P947891190600064122.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077236] [A077236.P947891190600064122.a, A077236.P12637168139624556619.a] [A082841, A082841.P4312559891400620708.a, A092184, A092184.P3874901060963972069.a]

end A077236

/-! ## A077236.P963004862831027887

`A144720(n)+A052530(n+1)`
-/

namespace A077236.P963004862831027887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144720 n + A052530 (n + 1)

end

end A077236.P963004862831027887

namespace A077236

/-- `A144720(n)+A052530(n+1)` -/
def P963004862831027887.Spec : Prop :=
  ∀ n, P963004862831027887.a n = A077236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P963004862831027887.correct : P963004862831027887.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077236] [A077236.P963004862831027887.a, A077236.P12637168139624556619.a] [A052530, A052530.P4486985900610601816.a, A144720, A144720.P16312110491340689107.a]

end A077236

/-! ## A077236.P10956622067579612469

`A005320(n)+2*A003500(n)`
-/

namespace A077236.P10956622067579612469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005320 n + 2 * A003500 n

end

end A077236.P10956622067579612469

namespace A077236

/-- `A005320(n)+2*A003500(n)` -/
def P10956622067579612469.Spec : Prop :=
  ∀ n, P10956622067579612469.a n = A077236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10956622067579612469.correct : P10956622067579612469.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077236] [A077236.P10956622067579612469.a, A077236.P12637168139624556619.a] [A003500, A003500.P8204487719202750174.a, A005320, A005320.P13982231631067851633.a]

end A077236

/-! ## A077236.P14127619915018959116

`A077234(n)+2*A001835(n)`
-/

namespace A077236.P14127619915018959116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077234 n + 2 * A001835 n

end

end A077236.P14127619915018959116

namespace A077236

/-- `A077234(n)+2*A001835(n)` -/
def P14127619915018959116.Spec : Prop :=
  ∀ n, P14127619915018959116.a n = A077236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14127619915018959116.correct : P14127619915018959116.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077236] [A077236.P14127619915018959116.a, A077236.P12637168139624556619.a] [A001835, A001835.P17952656133348368422.a, A077234, A077234.P12622536269084861417.a]

end A077236

/-! ## A077236.P18152637778418252907

`A083336(2*n)+A001075(n)`
-/

namespace A077236.P18152637778418252907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083336 (2 * n) + A001075 n

end

end A077236.P18152637778418252907

namespace A077236

/-- `A083336(2*n)+A001075(n)` -/
def P18152637778418252907.Spec : Prop :=
  ∀ n, P18152637778418252907.a n = A077236 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18152637778418252907.correct : P18152637778418252907.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077236] [A077236.P18152637778418252907.a, A077236.P12637168139624556619.a] [A001075, A001075.P11337327749206570882.a, A083336, A083336.P17290330661510506022.a]

end A077236

/-!
# A077237: Combined Diophantine Chebyshev sequences A054491 and A077234.

The programs for A077237, the canonical program `A077237.P4194021742550917797` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077237 has offset 0).

The definition of A077237 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077237.P1831082047063552846

`ogf((1+2x+2x^2+x^3)/(1-4x^2+x^4))`
-/

namespace A077237.P1831082047063552846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 2, 1] [1, 0, -4, 0, 1] n

end

end A077237.P1831082047063552846

namespace A077237

/-- `ogf((1+2x+2x^2+x^3)/(1-4x^2+x^4))` -/
def P1831082047063552846.Spec : Prop :=
  ∀ n, P1831082047063552846.a n = A077237 n

/-- Found by the tactic `generating_function`. -/
theorem P1831082047063552846.correct : P1831082047063552846.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077237, Nat.add_sub_cancel, A077237.P1831082047063552846.a, A077237.P4194021742550917797.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A077237

/-! ## A077237.P4194021742550917797

`4*a(n-2)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=6, a(3)=9`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077237

/-- `4*a(n-2)-a(n-4)` -/
def P4194021742550917797.Spec : Prop :=
  ∀ n, P4194021742550917797.a n = A077237 n

theorem P4194021742550917797.correct : P4194021742550917797.Spec := by
  intro n
  simp only [A077237]

end A077237

/-! ## A077237.P3233379419151929456

`A005246(n+3)-A005246(n)`
-/

namespace A077237.P3233379419151929456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005246 (n + 3) - A005246 n

end

end A077237.P3233379419151929456

namespace A077237

/-- `A005246(n+3)-A005246(n)` -/
def P3233379419151929456.Spec : Prop :=
  ∀ n, P3233379419151929456.a n = A077237 n

end A077237

/-! ## A077237.P9598857226162971288

`A259592(n)+A052530(A004526(n))`
-/

namespace A077237.P9598857226162971288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259592 n + A052530 (A004526 n).toNat

end

end A077237.P9598857226162971288

namespace A077237

/-- `A259592(n)+A052530(A004526(n))` -/
def P9598857226162971288.Spec : Prop :=
  ∀ n, P9598857226162971288.a n = A077237 n

end A077237

/-! ## A077237.P7223200389501658465

`∪[A054491(n), A077234(n)]`
-/

namespace A077237.P7223200389501658465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054491 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077234 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A077237.P7223200389501658465

namespace A077237

/-- `∪[A054491(n), A077234(n)]` -/
def P7223200389501658465.Spec : Prop :=
  ∀ n, (P7223200389501658465.a n : ℤ) = A077237 n

end A077237

/-! ## A077237.P17710394004343604164

`A131887(n+1)-A237250(n+1)`
-/

namespace A077237.P17710394004343604164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131887 (n + 1) - A237250 (n + 1)

end

end A077237.P17710394004343604164

namespace A077237

/-- `A131887(n+1)-A237250(n+1)` -/
def P17710394004343604164.Spec : Prop :=
  ∀ n, P17710394004343604164.a n = A077237 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17710394004343604164.correct : P17710394004343604164.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077237] [A077237.P17710394004343604164.a, A077237.P4194021742550917797.a] [A131887, A131887.P11176177337889928741.a, A237250, A237250.P5058989911834232645.a]

end A077237

/-! ## A077237.P3024056810108062298

`Δ[A237250(n+1)]+Δ[A005246(n)]`
-/

namespace A077237.P3024056810108062298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237250 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005246 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (f2 (n + 1) - f2 n)

end

end A077237.P3024056810108062298

namespace A077237

/-- `Δ[A237250(n+1)]+Δ[A005246(n)]` -/
def P3024056810108062298.Spec : Prop :=
  ∀ n, P3024056810108062298.a n = A077237 n

end A077237

/-! ## A077237.P13154144183556371708

`Δ[A237250(n+1)+A005246(n)]`
-/

namespace A077237.P13154144183556371708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237250 (n + 1) + A005246 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A077237.P13154144183556371708

namespace A077237

/-- `Δ[A237250(n+1)+A005246(n)]` -/
def P13154144183556371708.Spec : Prop :=
  ∀ n, P13154144183556371708.a n = A077237 n

end A077237

/-! ## A077237.P16176867550177655133

`A002530(n+1)+A272073(n+3)-A143643(n+2)`
-/

namespace A077237.P16176867550177655133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002530 (n + 1) + (A272073 (n + 3) - A143643 (n + 2))

end

end A077237.P16176867550177655133

namespace A077237

/-- `A002530(n+1)+A272073(n+3)-A143643(n+2)` -/
def P16176867550177655133.Spec : Prop :=
  ∀ n, P16176867550177655133.a n = A077237 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16176867550177655133.correct : P16176867550177655133.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077237] [A077237.P16176867550177655133.a, A077237.P4194021742550917797.a] [A002530, A002530.P2191391178083288675.a, A143643, A143643.P8174844702871081505.a, A272073, A272073.P17220463795209194311.a]

end A077237

/-! ## A077237.P13978574315484619544

`∑[round(A144536(n)/A002531(n))]`
-/

namespace A077237.P13978574315484619544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A144536 n : ℚ) / (A002531 n : ℚ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077237.P13978574315484619544

namespace A077237

/-- `∑[round(A144536(n)/A002531(n))]` -/
def P13978574315484619544.Spec : Prop :=
  ∀ n, P13978574315484619544.a n = A077237 n

end A077237

/-! ## A077237.P16447533300841512859

`∑[A005246(n+1)*A117277(A020639(n+1)²)]`
-/

namespace A077237.P16447533300841512859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005246 (n + 1) * A117277 (A020639 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077237.P16447533300841512859

namespace A077237

/-- `∑[A005246(n+1)*A117277(A020639(n+1)²)]` -/
def P16447533300841512859.Spec : Prop :=
  ∀ n, P16447533300841512859.a n = A077237 n

end A077237

/-!
# A077238: Combined Diophantine Chebyshev sequences A077236 and A077235.

The programs for A077238, the canonical program `A077238.P5403254022117692508` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077238 has offset 0).

The definition of A077238 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077238.P11192555153969306550

`ogf((4+5x-5x^2-4x^3)/(1-4x^2+x^4))`
-/

namespace A077238.P11192555153969306550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 5, -5, -4] [1, 0, -4, 0, 1] n

end

end A077238.P11192555153969306550

namespace A077238

/-- `ogf((4+5x-5x^2-4x^3)/(1-4x^2+x^4))` -/
def P11192555153969306550.Spec : Prop :=
  ∀ n, P11192555153969306550.a n = A077238 n

/-- Found by the tactic `generating_function`. -/
theorem P11192555153969306550.correct : P11192555153969306550.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077238, Nat.add_sub_cancel, A077238.P11192555153969306550.a, A077238.P5403254022117692508.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A077238

/-! ## A077238.P5403254022117692508

`4*a(n-2)-a(n-4)` with `a(0)=4, a(1)=5, a(2)=11, a(3)=16`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077238

/-- `4*a(n-2)-a(n-4)` -/
def P5403254022117692508.Spec : Prop :=
  ∀ n, P5403254022117692508.a n = A077238 n

theorem P5403254022117692508.correct : P5403254022117692508.Spec := by
  intro n
  simp only [A077238]

end A077238

/-! ## A077238.P6073847145336582115

`A002531(n+1)+3*A005246(n+1)`
-/

namespace A077238.P6073847145336582115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002531 (n + 1) + 3 * A005246 (n + 1)

end

end A077238.P6073847145336582115

namespace A077238

/-- `A002531(n+1)+3*A005246(n+1)` -/
def P6073847145336582115.Spec : Prop :=
  ∀ n, P6073847145336582115.a n = A077238 n

end A077238

/-! ## A077238.P16105151670516104202

`A237250(n+1)+A108412(n)+A005246(n)`
-/

namespace A077238.P16105151670516104202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237250 (n + 1) + (A108412 n + A005246 n)

end

end A077238.P16105151670516104202

namespace A077238

/-- `A237250(n+1)+A108412(n)+A005246(n)` -/
def P16105151670516104202.Spec : Prop :=
  ∀ n, P16105151670516104202.a n = A077238 n

end A077238

/-! ## A077238.P13261660113280172095

`A005246(n+1)+A048788(n+2)+A005246(n)`
-/

namespace A077238.P13261660113280172095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005246 (n + 1) + (A048788 (n + 2) + A005246 n)

end

end A077238.P13261660113280172095

namespace A077238

/-- `A005246(n+1)+A048788(n+2)+A005246(n)` -/
def P13261660113280172095.Spec : Prop :=
  ∀ n, P13261660113280172095.a n = A077238 n

end A077238

/-! ## A077238.P16447553707050490889

`∪[A077235(n), A077236(n)]`
-/

namespace A077238.P16447553707050490889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077235 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077236 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A077238.P16447553707050490889

namespace A077238

/-- `∪[A077235(n), A077236(n)]` -/
def P16447553707050490889.Spec : Prop :=
  ∀ n, (P16447553707050490889.a n : ℤ) = A077238 n

end A077238

/-! ## A077238.P4917871530137843907

`A077237(n+2)-2*A077237(n)`
-/

namespace A077238.P4917871530137843907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077237 (n + 2) - 2 * A077237 n

end

end A077238.P4917871530137843907

namespace A077238

/-- `A077237(n+2)-2*A077237(n)` -/
def P4917871530137843907.Spec : Prop :=
  ∀ n, P4917871530137843907.a n = A077238 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4917871530137843907.correct : P4917871530137843907.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077238] [A077238.P4917871530137843907.a, A077238.P5403254022117692508.a] [A077237, A077237.P4194021742550917797.a]

end A077238

/-! ## A077238.P8531086945012053488

`A143643(n+1)+A143643(n+2)-A272073(n+2)`
-/

namespace A077238.P8531086945012053488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143643 (n + 1) + (A143643 (n + 2) - A272073 (n + 2))

end

end A077238.P8531086945012053488

namespace A077238

/-- `A143643(n+1)+A143643(n+2)-A272073(n+2)` -/
def P8531086945012053488.Spec : Prop :=
  ∀ n, P8531086945012053488.a n = A077238 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8531086945012053488.correct : P8531086945012053488.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077238] [A077238.P8531086945012053488.a, A077238.P5403254022117692508.a] [A143643, A143643.P8174844702871081505.a, A272073, A272073.P17220463795209194311.a]

end A077238

/-!
# A077239: Bisection (odd part) of Chebyshev sequence with Diophantine property.

The programs for A077239, the canonical program `A077239.P419347365333785728` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077239 has offset 0).

The definition of A077239 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077239.P9946175774595487343

`ogf((7-5x)/(1-6x+x^2))`
-/

namespace A077239.P9946175774595487343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, -5] [1, -6, 1] n

end

end A077239.P9946175774595487343

namespace A077239

/-- `ogf((7-5x)/(1-6x+x^2))` -/
def P9946175774595487343.Spec : Prop :=
  ∀ n, P9946175774595487343.a n = A077239 n

/-- Found by the tactic `generating_function`. -/
theorem P9946175774595487343.correct : P9946175774595487343.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077239, Nat.add_sub_cancel, A077239.P9946175774595487343.a, A077239.P419347365333785728.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A077239

/-! ## A077239.P419347365333785728

`6*a(n-1)-a(n-2)` with `a(0)=7, a(1)=37`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077239

/-- `6*a(n-1)-a(n-2)` -/
def P419347365333785728.Spec : Prop :=
  ∀ n, P419347365333785728.a n = A077239 n

theorem P419347365333785728.correct : P419347365333785728.Spec := by
  intro n
  simp only [A077239]

end A077239

/-! ## A077239.P6535104857545873130

`record[lcm(6, a(n-1))-a(n-2)]` with `a(0)=7, a(1)=5, a(2)=7`
-/

namespace A077239.P6535104857545873130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [7, 5, 7] fun n f1 =>
  (Int.lcm 6 (f1 (n - 1)) : ℤ) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077239.P6535104857545873130

namespace A077239

/-- `record[lcm(6, a(n-1))-a(n-2)]` -/
def P6535104857545873130.Spec : Prop :=
  ∀ n, P6535104857545873130.a n = A077239 n

end A077239

/-! ## A077239.P6853579956695621364

`record[a(n-2)-a(n-1)-a(n-1)]` with `a(0)=7, a(1)=5, a(2)=-1`
-/

namespace A077239.P6853579956695621364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [7, 5, -1] fun n f1 =>
  f1 (n - 2) - f1 (n - 1) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077239.P6853579956695621364

namespace A077239

/-- `record[a(n-2)-a(n-1)-a(n-1)]` -/
def P6853579956695621364.Spec : Prop :=
  ∀ n, P6853579956695621364.a n = A077239 n

end A077239

/-! ## A077239.P14717316831618189684

`A048694(Δ[n²])`
-/

namespace A077239.P14717316831618189684
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048694 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A077239.P14717316831618189684

namespace A077239

/-- `A048694(Δ[n²])` -/
def P14717316831618189684.Spec : Prop :=
  ∀ n, P14717316831618189684.a n = A077239 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14717316831618189684.correct : P14717316831618189684.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077239] [A077239.P14717316831618189684.f1, A077239.P14717316831618189684.a, A077239.P419347365333785728.a] [A048694, A048694.P15724250820898679982.a]

end A077239

/-! ## A077239.P6669410759184863164

`A077242(Δ[n²])`
-/

namespace A077239.P6669410759184863164
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077242 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A077239.P6669410759184863164

namespace A077239

/-- `A077242(Δ[n²])` -/
def P6669410759184863164.Spec : Prop :=
  ∀ n, P6669410759184863164.a n = A077239 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6669410759184863164.correct : P6669410759184863164.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077239] [A077239.P6669410759184863164.f1, A077239.P6669410759184863164.a, A077239.P419347365333785728.a] [A077242, A077242.P13457128912001529896.a]

end A077239

/-! ## A077239.P3389708882969600518

`Δ[A164541(n)/2]`
-/

namespace A077239.P3389708882969600518
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A164541 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A077239.P3389708882969600518

namespace A077239

/-- `Δ[A164541(n)/2]` -/
def P3389708882969600518.Spec : Prop :=
  ∀ n, P3389708882969600518.a n = (A077239 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3389708882969600518.correct : P3389708882969600518.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077239] [A077239.P3389708882969600518.f1, A077239.P3389708882969600518.a, A077239.P419347365333785728.a] [A164541, A164541.P4935771113483653369.a]

end A077239

/-! ## A077239.P5289781770712152304

`Δ[record[∑[A249577(n)]]]`
-/

namespace A077239.P5289781770712152304
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249577 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A077239.P5289781770712152304

namespace A077239

/-- `Δ[record[∑[A249577(n)]]]` -/
def P5289781770712152304.Spec : Prop :=
  ∀ n, P5289781770712152304.a n = A077239 n

end A077239

/-! ## A077239.P11944760172146300605

`Δ[A048694(2*n)/2]`
-/

namespace A077239.P11944760172146300605
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048694 (2 * n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A077239.P11944760172146300605

namespace A077239

/-- `Δ[A048694(2*n)/2]` -/
def P11944760172146300605.Spec : Prop :=
  ∀ n, P11944760172146300605.a n = (A077239 n : ℚ)

end A077239

/-! ## A077239.P16704296486468039180

`Δ[A241976(n+1)]-floor((sqrt(2)+1)^(2*n+1))`
-/

namespace A077239.P16704296486468039180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - ⌊(Real.sqrt (2 : ℝ) + 1) ^ (2 * n + 1)⌋

end

end A077239.P16704296486468039180

namespace A077239

/-- `Δ[A241976(n+1)]-floor((sqrt(2)+1)^(2*n+1))` -/
def P16704296486468039180.Spec : Prop :=
  ∀ n, P16704296486468039180.a n = A077239 n

end A077239

/-! ## A077239.P7655807818916195067

`A155465(n)-A155464(n)`
-/

namespace A077239.P7655807818916195067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155465 n - A155464 n

end

end A077239.P7655807818916195067

namespace A077239

/-- `A155465(n)-A155464(n)` -/
def P7655807818916195067.Spec : Prop :=
  ∀ n, P7655807818916195067.a n = A077239 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7655807818916195067.correct : P7655807818916195067.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077239] [A077239.P7655807818916195067.a, A077239.P419347365333785728.a] [A155464, A155464.P7297807944434187999.a, A155465, A155465.P6086968520252880914.a]

end A077239

/-! ## A077239.P3782526288341415177

`∩[A048694(n), A077242(n)]`
-/

namespace A077239.P3782526288341415177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048694 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077242 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A077239.P3782526288341415177

namespace A077239

/-- `∩[A048694(n), A077242(n)]` -/
def P3782526288341415177.Spec : Prop :=
  ∀ n, (P3782526288341415177.a n : ℤ) = A077239 n

end A077239

/-! ## A077239.P5519232191968269483

`A001541(n)+Δ[A002315(n)]`
-/

namespace A077239.P5519232191968269483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002315 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001541 n + (f1 (n + 1) - f1 n)

end

end A077239.P5519232191968269483

namespace A077239

/-- `A001541(n)+Δ[A002315(n)]` -/
def P5519232191968269483.Spec : Prop :=
  ∀ n, P5519232191968269483.a n = A077239 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5519232191968269483.correct : P5519232191968269483.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077239] [A077239.P5519232191968269483.f1, A077239.P5519232191968269483.a, A077239.P419347365333785728.a] [A001541, A001541.P3730671586373433410.a, A002315, A002315.P5084403563182278193.a]

end A077239

/-! ## A077239.P3141748547358617710

`Δ[A075848(n)+A001108(n)]`
-/

namespace A077239.P3141748547358617710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075848 n + A001108 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A077239.P3141748547358617710

namespace A077239

/-- `Δ[A075848(n)+A001108(n)]` -/
def P3141748547358617710.Spec : Prop :=
  ∀ n, P3141748547358617710.a n = A077239 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3141748547358617710.correct : P3141748547358617710.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077239] [A077239.P3141748547358617710.f1, A077239.P3141748547358617710.a, A077239.P419347365333785728.a] [A001108, A001108.P10275645002028030722.a, A075848, A075848.P12689518413340884517.a]

end A077239

/-! ## A077239.P15797496885470127120

`A002315(n)+Δ[A075848(n)]`
-/

namespace A077239.P15797496885470127120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075848 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002315 n + (f1 (n + 1) - f1 n)

end

end A077239.P15797496885470127120

namespace A077239

/-- `A002315(n)+Δ[A075848(n)]` -/
def P15797496885470127120.Spec : Prop :=
  ∀ n, P15797496885470127120.a n = A077239 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15797496885470127120.correct : P15797496885470127120.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077239] [A077239.P15797496885470127120.f1, A077239.P15797496885470127120.a, A077239.P419347365333785728.a] [A002315, A002315.P5084403563182278193.a, A075848, A075848.P12689518413340884517.a]

end A077239

/-! ## A077239.P10640172020455118854

`A077240(n)+Δ[A001541(n)]`
-/

namespace A077239.P10640172020455118854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001541 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077240 n + (f1 (n + 1) - f1 n)

end

end A077239.P10640172020455118854

namespace A077239

/-- `A077240(n)+Δ[A001541(n)]` -/
def P10640172020455118854.Spec : Prop :=
  ∀ n, P10640172020455118854.a n = A077239 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10640172020455118854.correct : P10640172020455118854.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077239] [A077239.P10640172020455118854.f1, A077239.P10640172020455118854.a, A077239.P419347365333785728.a] [A001541, A001541.P3730671586373433410.a, A077240, A077240.P9403546108475420129.a]

end A077239

/-! ## A077239.P5205261459180571113

`Δ[A182435(n)+A002315(n)]`
-/

namespace A077239.P5205261459180571113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182435 n + A002315 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A077239.P5205261459180571113

namespace A077239

/-- `Δ[A182435(n)+A002315(n)]` -/
def P5205261459180571113.Spec : Prop :=
  ∀ n, P5205261459180571113.a n = A077239 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5205261459180571113.correct : P5205261459180571113.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077239] [A077239.P5205261459180571113.f1, A077239.P5205261459180571113.a, A077239.P419347365333785728.a] [A002315, A002315.P5084403563182278193.a, A182435, A182435.P17348302907344370827.a]

end A077239

/-! ## A077239.P3764956604720401956

`Δ[A038761(n)-A001108(n)]`
-/

namespace A077239.P3764956604720401956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038761 n - A001108 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A077239.P3764956604720401956

namespace A077239

/-- `Δ[A038761(n)-A001108(n)]` -/
def P3764956604720401956.Spec : Prop :=
  ∀ n, P3764956604720401956.a n = A077239 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3764956604720401956.correct : P3764956604720401956.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077239] [A077239.P3764956604720401956.f1, A077239.P3764956604720401956.a, A077239.P419347365333785728.a] [A001108, A001108.P10275645002028030722.a, A038761, A038761.P8696052964661000947.a]

end A077239

/-! ## A077239.P15243327501053387576

`Δ[A038761(n)]-A002315(n)`
-/

namespace A077239.P15243327501053387576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038761 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A002315 n

end

end A077239.P15243327501053387576

namespace A077239

/-- `Δ[A038761(n)]-A002315(n)` -/
def P15243327501053387576.Spec : Prop :=
  ∀ n, P15243327501053387576.a n = A077239 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15243327501053387576.correct : P15243327501053387576.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077239] [A077239.P15243327501053387576.f1, A077239.P15243327501053387576.a, A077239.P419347365333785728.a] [A002315, A002315.P5084403563182278193.a, A038761, A038761.P8696052964661000947.a]

end A077239

/-! ## A077239.P404382775997159415

`A003499(n+1)+A001541(n)`
-/

namespace A077239.P404382775997159415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003499 (n + 1) + A001541 n

end

end A077239.P404382775997159415

namespace A077239

/-- `A003499(n+1)+A001541(n)` -/
def P404382775997159415.Spec : Prop :=
  ∀ n, P404382775997159415.a n = A077239 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P404382775997159415.correct : P404382775997159415.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077239] [A077239.P404382775997159415.a, A077239.P419347365333785728.a] [A001541, A001541.P3730671586373433410.a, A003499, A003499.P14975825228902094244.a]

end A077239

/-!
# A077240: Bisection (even part) of Chebyshev sequence with Diophantine property.

The programs for A077240, the canonical program `A077240.P9403546108475420129` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077240 has offset 0).

The definition of A077240 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077240.P1278057903682585450

`ogf((5-7x)/(1-6x+x^2))`
-/

namespace A077240.P1278057903682585450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -7] [1, -6, 1] n

end

end A077240.P1278057903682585450

namespace A077240

/-- `ogf((5-7x)/(1-6x+x^2))` -/
def P1278057903682585450.Spec : Prop :=
  ∀ n, P1278057903682585450.a n = A077240 n

/-- Found by the tactic `generating_function`. -/
theorem P1278057903682585450.correct : P1278057903682585450.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077240, Nat.add_sub_cancel, A077240.P1278057903682585450.a, A077240.P9403546108475420129.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A077240

/-! ## A077240.P9403546108475420129

`6*a(n-1)-a(n-2)` with `a(0)=5, a(1)=23`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077240

/-- `6*a(n-1)-a(n-2)` -/
def P9403546108475420129.Spec : Prop :=
  ∀ n, P9403546108475420129.a n = A077240 n

theorem P9403546108475420129.correct : P9403546108475420129.Spec := by
  intro n
  simp only [A077240]

end A077240

/-! ## A077240.P16840215306029493360

`record[a(n-2)-(a(n-1)+a(n-1))]` with `a(0)=5, a(1)=1, a(2)=5`
-/

namespace A077240.P16840215306029493360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5, 1, 5] fun n f1 =>
  f1 (n - 2) - (f1 (n - 1) + f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077240.P16840215306029493360

namespace A077240

/-- `record[a(n-2)-(a(n-1)+a(n-1))]` -/
def P16840215306029493360.Spec : Prop :=
  ∀ n, P16840215306029493360.a n = A077240 n

end A077240

/-! ## A077240.P10156573565931950092

`record[a(n-2)-a(n-1)-a(n-1)]` with `a(0)=5, a(1)=1, a(2)=5`
-/

namespace A077240.P10156573565931950092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5, 1, 5] fun n f1 =>
  f1 (n - 2) - f1 (n - 1) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077240.P10156573565931950092

namespace A077240

/-- `record[a(n-2)-a(n-1)-a(n-1)]` -/
def P10156573565931950092.Spec : Prop :=
  ∀ n, P10156573565931950092.a n = A077240 n

end A077240

/-! ## A077240.P4706016234202865376

`A077242(2*n)`
-/

namespace A077240.P4706016234202865376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077242 (2 * n)

end

end A077240.P4706016234202865376

namespace A077240

/-- `A077242(2*n)` -/
def P4706016234202865376.Spec : Prop :=
  ∀ n, P4706016234202865376.a n = A077240 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4706016234202865376.correct : P4706016234202865376.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077240] [A077240.P4706016234202865376.a, A077240.P9403546108475420129.a] [A077242, A077242.P13457128912001529896.a]

end A077240

/-! ## A077240.P8880820068669254263

`A163607(2*n)`
-/

namespace A077240.P8880820068669254263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163607 (2 * n)

end

end A077240.P8880820068669254263

namespace A077240

/-- `A163607(2*n)` -/
def P8880820068669254263.Spec : Prop :=
  ∀ n, P8880820068669254263.a n = A077240 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8880820068669254263.correct : P8880820068669254263.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077240] [A077240.P8880820068669254263.a, A077240.P9403546108475420129.a] [A163607, A163607.P8543922765040950589.a]

end A077240

/-! ## A077240.P14739824066635273484

`∩[A077242(n), A163607(n)]`
-/

namespace A077240.P14739824066635273484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077242 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163607 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A077240.P14739824066635273484

namespace A077240

/-- `∩[A077242(n), A163607(n)]` -/
def P14739824066635273484.Spec : Prop :=
  ∀ n, (P14739824066635273484.a n : ℤ) = A077240 n

end A077240

/-! ## A077240.P7795650100761286803

`A001541(n)+Δ[A005319(n)]`
-/

namespace A077240.P7795650100761286803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005319 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001541 n + (f1 (n + 1) - f1 n)

end

end A077240.P7795650100761286803

namespace A077240

/-- `A001541(n)+Δ[A005319(n)]` -/
def P7795650100761286803.Spec : Prop :=
  ∀ n, P7795650100761286803.a n = A077240 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7795650100761286803.correct : P7795650100761286803.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077240] [A077240.P7795650100761286803.f1, A077240.P7795650100761286803.a, A077240.P9403546108475420129.a] [A001541, A001541.P3730671586373433410.a, A005319, A005319.P15449255435461724459.a]

end A077240

/-! ## A077240.P741911206273262286

`Δ[A002315(n)]-A054490(n)`
-/

namespace A077240.P741911206273262286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002315 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A054490 n

end

end A077240.P741911206273262286

namespace A077240

/-- `Δ[A002315(n)]-A054490(n)` -/
def P741911206273262286.Spec : Prop :=
  ∀ n, P741911206273262286.a n = A077240 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P741911206273262286.correct : P741911206273262286.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077240] [A077240.P741911206273262286.f1, A077240.P741911206273262286.a, A077240.P9403546108475420129.a] [A002315, A002315.P5084403563182278193.a, A054490, A054490.P9234763241834996385.a]

end A077240

/-! ## A077240.P16403423073322175209

`Δ[A075848(n)-A001108(n)]`
-/

namespace A077240.P16403423073322175209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075848 n - A001108 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A077240.P16403423073322175209

namespace A077240

/-- `Δ[A075848(n)-A001108(n)]` -/
def P16403423073322175209.Spec : Prop :=
  ∀ n, P16403423073322175209.a n = A077240 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16403423073322175209.correct : P16403423073322175209.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077240] [A077240.P16403423073322175209.f1, A077240.P16403423073322175209.a, A077240.P9403546108475420129.a] [A001108, A001108.P10275645002028030722.a, A075848, A075848.P12689518413340884517.a]

end A077240

/-! ## A077240.P11848086805830293135

`Δ[A075848(n)]-A002315(n)`
-/

namespace A077240.P11848086805830293135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075848 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A002315 n

end

end A077240.P11848086805830293135

namespace A077240

/-- `Δ[A075848(n)]-A002315(n)` -/
def P11848086805830293135.Spec : Prop :=
  ∀ n, P11848086805830293135.a n = A077240 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11848086805830293135.correct : P11848086805830293135.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077240] [A077240.P11848086805830293135.f1, A077240.P11848086805830293135.a, A077240.P9403546108475420129.a] [A002315, A002315.P5084403563182278193.a, A075848, A075848.P12689518413340884517.a]

end A077240

/-! ## A077240.P3566351317886731440

`Δ[A038761(n)-A072221(n)]`
-/

namespace A077240.P3566351317886731440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038761 n - A072221 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A077240.P3566351317886731440

namespace A077240

/-- `Δ[A038761(n)-A072221(n)]` -/
def P3566351317886731440.Spec : Prop :=
  ∀ n, P3566351317886731440.a n = A077240 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3566351317886731440.correct : P3566351317886731440.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077240] [A077240.P3566351317886731440.f1, A077240.P3566351317886731440.a, A077240.P9403546108475420129.a] [A038761, A038761.P8696052964661000947.a, A072221, A072221.P2930931014994446438.a]

end A077240

/-! ## A077240.P10152989326795377993

`A275795(n)-Δ[A002315(n)]`
-/

namespace A077240.P10152989326795377993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002315 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275795 n - (f1 (n + 1) - f1 n)

end

end A077240.P10152989326795377993

namespace A077240

/-- `A275795(n)-Δ[A002315(n)]` -/
def P10152989326795377993.Spec : Prop :=
  ∀ n, P10152989326795377993.a n = A077240 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10152989326795377993.correct : P10152989326795377993.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077240] [A077240.P10152989326795377993.f1, A077240.P10152989326795377993.a, A077240.P9403546108475420129.a] [A002315, A002315.P5084403563182278193.a, A275795, A275795.P8308298548737595823.a]

end A077240

/-! ## A077240.P6185945594206855984

`A003499(n)+A001541(n+1)`
-/

namespace A077240.P6185945594206855984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003499 n + A001541 (n + 1)

end

end A077240.P6185945594206855984

namespace A077240

/-- `A003499(n)+A001541(n+1)` -/
def P6185945594206855984.Spec : Prop :=
  ∀ n, P6185945594206855984.a n = A077240 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6185945594206855984.correct : P6185945594206855984.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077240] [A077240.P6185945594206855984.a, A077240.P9403546108475420129.a] [A001541, A001541.P3730671586373433410.a, A003499, A003499.P14975825228902094244.a]

end A077240

/-! ## A077240.P17204430537117966521

`A077445(n+1)+A001541(n)`
-/

namespace A077240.P17204430537117966521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077445 (n + 1) + A001541 n

end

end A077240.P17204430537117966521

namespace A077240

/-- `A077445(n+1)+A001541(n)` -/
def P17204430537117966521.Spec : Prop :=
  ∀ n, P17204430537117966521.a n = A077240 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17204430537117966521.correct : P17204430537117966521.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077240] [A077240.P17204430537117966521.a, A077240.P9403546108475420129.a] [A001541, A001541.P3730671586373433410.a, A077445, A077445.P2800442376569899426.a]

end A077240

/-! ## A077240.P8410866288316099035

`2*A038762(n)-A001541(n)`
-/

namespace A077240.P8410866288316099035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A038762 n - A001541 n

end

end A077240.P8410866288316099035

namespace A077240

/-- `2*A038762(n)-A001541(n)` -/
def P8410866288316099035.Spec : Prop :=
  ∀ n, P8410866288316099035.a n = A077240 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8410866288316099035.correct : P8410866288316099035.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077240] [A077240.P8410866288316099035.a, A077240.P9403546108475420129.a] [A001541, A001541.P3730671586373433410.a, A038762, A038762.P13220051109249100831.a]

end A077240

/-! ## A077240.P2997466615286293844

`A101386(n)-2*A001542(n)`
-/

namespace A077240.P2997466615286293844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101386 n - 2 * A001542 n

end

end A077240.P2997466615286293844

namespace A077240

/-- `A101386(n)-2*A001542(n)` -/
def P2997466615286293844.Spec : Prop :=
  ∀ n, P2997466615286293844.a n = A077240 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2997466615286293844.correct : P2997466615286293844.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077240] [A077240.P2997466615286293844.a, A077240.P9403546108475420129.a] [A001542, A001542.P12377176778292333708.a, A101386, A101386.P15589218914966303647.a]

end A077240

/-! ## A077240.P4813075417353622424

`(A275793(n)+A001541(n))/2`
-/

namespace A077240.P4813075417353622424
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A275793 n + A001541 n : ℚ) / 2

end

end A077240.P4813075417353622424

namespace A077240

/-- `(A275793(n)+A001541(n))/2` -/
def P4813075417353622424.Spec : Prop :=
  ∀ n, P4813075417353622424.a n = (A077240 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4813075417353622424.correct : P4813075417353622424.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077240] [A077240.P4813075417353622424.a, A077240.P9403546108475420129.a] [A001541, A001541.P3730671586373433410.a, A275793, A275793.P5134178716369053600.a]

end A077240

/-! ## A077240.P7660617666452690239

`A101386(n)-4*A001109(n)`
-/

namespace A077240.P7660617666452690239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101386 n - 4 * A001109 n

end

end A077240.P7660617666452690239

namespace A077240

/-- `A101386(n)-4*A001109(n)` -/
def P7660617666452690239.Spec : Prop :=
  ∀ n, P7660617666452690239.a n = A077240 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7660617666452690239.correct : P7660617666452690239.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077240] [A077240.P7660617666452690239.a, A077240.P9403546108475420129.a] [A001109, A001109.P14455961844001046772.a, A101386, A101386.P15589218914966303647.a]

end A077240

/-! ## A077240.P6767476976242692187

`A001541(n)+Δ[2*A001542(n)]`
-/

namespace A077240.P6767476976242692187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001542 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001541 n + (f1 (n + 1) - f1 n)

end

end A077240.P6767476976242692187

namespace A077240

/-- `A001541(n)+Δ[2*A001542(n)]` -/
def P6767476976242692187.Spec : Prop :=
  ∀ n, P6767476976242692187.a n = A077240 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6767476976242692187.correct : P6767476976242692187.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077240] [A077240.P6767476976242692187.f1, A077240.P6767476976242692187.a, A077240.P9403546108475420129.a] [A001541, A001541.P3730671586373433410.a, A001542, A001542.P12377176778292333708.a]

end A077240

/-!
# A077241: Combined Diophantine Chebyshev sequences A054488 and A077413.

The programs for A077241, the canonical program `A077241.P9167837334375106320` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077241 has offset 0).

The definition of A077241 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077241.P9167837334375106320

`ogf((1+2x+2x^2+x^3)/(1-6x^2+x^4))`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077241

/-- `ogf((1+2x+2x^2+x^3)/(1-6x^2+x^4))` -/
def P9167837334375106320.Spec : Prop :=
  ∀ n, P9167837334375106320.a n = A077241 n

theorem P9167837334375106320.correct : P9167837334375106320.Spec := by
  intro n
  simp only [A077241]

end A077241

/-! ## A077241.P9250879902616138340

`∑[A040001(n)*A079496(n)]`
-/

namespace A077241.P9250879902616138340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 n * A079496 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077241.P9250879902616138340

namespace A077241

/-- `∑[A040001(n)*A079496(n)]` -/
def P9250879902616138340.Spec : Prop :=
  ∀ n, P9250879902616138340.a n = A077241 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P9250879902616138340.correct : P9250879902616138340.Spec := by
  sequence_tactic Tactics.window7_closers_references [A077241] [A077241.P9250879902616138340.f1, A077241.P9250879902616138340.a, A077241.P9167837334375106320.a] [A040001, A040001.P3736219326973752799.a, A079496, A079496.P13642259077477733113.a]

end A077241

/-! ## A077241.P15366809987688436254

`A143609(1+n)-A006452(n)`
-/

namespace A077241.P15366809987688436254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143609 (1 + n) - A006452 n

end

end A077241.P15366809987688436254

namespace A077241

/-- `A143609(1+n)-A006452(n)` -/
def P15366809987688436254.Spec : Prop :=
  ∀ n, P15366809987688436254.a n = A077241 n

end A077241

/-! ## A077241.P11305553136687888541

`A143608(n)+∑[A126354(n+1)]`
-/

namespace A077241.P11305553136687888541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126354 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143608 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077241.P11305553136687888541

namespace A077241

/-- `A143608(n)+∑[A126354(n+1)]` -/
def P11305553136687888541.Spec : Prop :=
  ∀ n, P11305553136687888541.a n = A077241 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11305553136687888541.correct : P11305553136687888541.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077241] [A077241.P11305553136687888541.f1, A077241.P11305553136687888541.a, A077241.P9167837334375106320.a] [A126354, A126354.P1283488276151876874.a, A143608, A143608.P14849968275609373896.a]

end A077241

/-! ## A077241.P14675950976356090592

`∑[A040003(n)/2*A079496(n)]`
-/

namespace A077241.P14675950976356090592
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A040003 n : ℚ) / 2 * (A079496 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077241.P14675950976356090592

namespace A077241

/-- `∑[A040003(n)/2*A079496(n)]` -/
def P14675950976356090592.Spec : Prop :=
  ∀ n, P14675950976356090592.a n = (A077241 n : ℚ)

end A077241

/-! ## A077241.P3344081690514201097

`A216134(n)+A046090(A004526(n))`
-/

namespace A077241.P3344081690514201097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216134 n + A046090 (A004526 n).toNat

end

end A077241.P3344081690514201097

namespace A077241

/-- `A216134(n)+A046090(A004526(n))` -/
def P3344081690514201097.Spec : Prop :=
  ∀ n, P3344081690514201097.a n = A077241 n

end A077241

/-! ## A077241.P1994317856788525575

`∑[A014709(A103517(n))*A079496(n)]`
-/

namespace A077241.P1994317856788525575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014709 (A103517 n).toNat * A079496 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077241.P1994317856788525575

namespace A077241

/-- `∑[A014709(A103517(n))*A079496(n)]` -/
def P1994317856788525575.Spec : Prop :=
  ∀ n, P1994317856788525575.a n = A077241 n

end A077241

/-! ## A077241.P15242394694131579606

`A144797(n+1)/2`
-/

namespace A077241.P15242394694131579606
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144797 (n + 1) : ℚ) / 2

end

end A077241.P15242394694131579606

namespace A077241

/-- `A144797(n+1)/2` -/
def P15242394694131579606.Spec : Prop :=
  ∀ n, P15242394694131579606.a n = (A077241 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P15242394694131579606.correct : P15242394694131579606.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077241, Nat.add_sub_cancel, A077241.P15242394694131579606.a, A077241.P9167837334375106320.a, A144797, A144797.P2649598675801835323.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 2, 1] [1, 0, -6, 0, 1] [1] [1, 0, -6, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A077241

/-! ## A077241.P9621335295369290886

`Δ[A006451(n)]-A006452(n)`
-/

namespace A077241.P9621335295369290886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006451 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A006452 n

end

end A077241.P9621335295369290886

namespace A077241

/-- `Δ[A006451(n)]-A006452(n)` -/
def P9621335295369290886.Spec : Prop :=
  ∀ n, P9621335295369290886.a n = A077241 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9621335295369290886.correct : P9621335295369290886.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077241] [A077241.P9621335295369290886.f1, A077241.P9621335295369290886.a, A077241.P9167837334375106320.a] [A006451, A006451.P9202226410721621247.a, A006452, A006452.P10442096349668342578.a]

end A077241

/-! ## A077241.P3526740785789128895

`A154138(n+1)-A216134(n)`
-/

namespace A077241.P3526740785789128895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154138 (n + 1) - A216134 n

end

end A077241.P3526740785789128895

namespace A077241

/-- `A154138(n+1)-A216134(n)` -/
def P3526740785789128895.Spec : Prop :=
  ∀ n, P3526740785789128895.a n = A077241 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3526740785789128895.correct : P3526740785789128895.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077241] [A077241.P3526740785789128895.a, A077241.P9167837334375106320.a] [A154138, A154138.P16631486895031572867.a, A216134, A216134.P4956538792221097694.a]

end A077241

/-! ## A077241.P15709914987312736180

`A276599(n+1)-Δ[A079496(n)]`
-/

namespace A077241.P15709914987312736180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079496 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276599 (n + 1) - (f1 (n + 1) - f1 n)

end

end A077241.P15709914987312736180

namespace A077241

/-- `A276599(n+1)-Δ[A079496(n)]` -/
def P15709914987312736180.Spec : Prop :=
  ∀ n, P15709914987312736180.a n = A077241 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15709914987312736180.correct : P15709914987312736180.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077241, Nat.add_sub_cancel, A077241.P15709914987312736180.f1, A077241.P15709914987312736180.a, A077241.P9167837334375106320.a, A079496, A079496.P13642259077477733113.a, A276599, A276599.P10298511495582318171.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 2, 1] [1, 0, -6, 0, 1] [1] [1, 0, -6, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A077241

/-! ## A077241.P4484450230091316928

`Δ[A006451(n)]-A216162(2*n)`
-/

namespace A077241.P4484450230091316928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006451 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A216162 (2 * n)

end

end A077241.P4484450230091316928

namespace A077241

/-- `Δ[A006451(n)]-A216162(2*n)` -/
def P4484450230091316928.Spec : Prop :=
  ∀ n, P4484450230091316928.a n = A077241 n

end A077241

/-! ## A077241.P13758846623638262237

`(A077442(n)+A002315(A004526(n)))/2`
-/

namespace A077241.P13758846623638262237
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077442 n + A002315 (A004526 n).toNat : ℚ) / 2

end

end A077241.P13758846623638262237

namespace A077241

/-- `(A077442(n)+A002315(A004526(n)))/2` -/
def P13758846623638262237.Spec : Prop :=
  ∀ n, P13758846623638262237.a n = (A077241 n : ℚ)

end A077241

/-! ## A077241.P5421568123688930902

`(A077442(n)+A001333(A109613(n)))/2`
-/

namespace A077241.P5421568123688930902
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077442 n + A001333 (A109613 n).toNat : ℚ) / 2

end

end A077241.P5421568123688930902

namespace A077241

/-- `(A077442(n)+A001333(A109613(n)))/2` -/
def P5421568123688930902.Spec : Prop :=
  ∀ n, P5421568123688930902.a n = (A077241 n : ℚ)

end A077241

/-! ## A077241.P12536937456299396504

`A077442(n)+A216134(n)-A006451(n)`
-/

namespace A077241.P12536937456299396504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077442 n + (A216134 n - A006451 n)

end

end A077241.P12536937456299396504

namespace A077241

/-- `A077442(n)+A216134(n)-A006451(n)` -/
def P12536937456299396504.Spec : Prop :=
  ∀ n, P12536937456299396504.a n = A077241 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12536937456299396504.correct : P12536937456299396504.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077241] [A077241.P12536937456299396504.a, A077241.P9167837334375106320.a] [A006451, A006451.P9202226410721621247.a, A077442, A077442.P5365725196135431376.a, A216134, A216134.P4956538792221097694.a]

end A077241

/-! ## A077241.P35398174625097033

`A006451(n+1)-(A006452(n)+A006451(n))`
-/

namespace A077241.P35398174625097033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006451 (n + 1) - (A006452 n + A006451 n)

end

end A077241.P35398174625097033

namespace A077241

/-- `A006451(n+1)-(A006452(n)+A006451(n))` -/
def P35398174625097033.Spec : Prop :=
  ∀ n, P35398174625097033.a n = A077241 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P35398174625097033.correct : P35398174625097033.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077241] [A077241.P35398174625097033.a, A077241.P9167837334375106320.a] [A006451, A006451.P9202226410721621247.a, A006452, A006452.P10442096349668342578.a]

end A077241

/-! ## A077241.P11664190912621215342

`A077442(n)+A077442(n)-A276599(n+1)`
-/

namespace A077241.P11664190912621215342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077442 n + (A077442 n - A276599 (n + 1))

end

end A077241.P11664190912621215342

namespace A077241

/-- `A077442(n)+A077442(n)-A276599(n+1)` -/
def P11664190912621215342.Spec : Prop :=
  ∀ n, P11664190912621215342.a n = A077241 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11664190912621215342.correct : P11664190912621215342.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077241, Nat.add_sub_cancel, A077241.P11664190912621215342.a, A077241.P9167837334375106320.a, A077442, A077442.P5365725196135431376.a, A276599, A276599.P10298511495582318171.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 2, 1] [1, 0, -6, 0, 1] [1] [1, 0, -6, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A077241

/-! ## A077241.P12751841209185113568

`A276599(n+1)+A276599(n+1)-A276601(n+1)`
-/

namespace A077241.P12751841209185113568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276599 (n + 1) + (A276599 (n + 1) - A276601 (n + 1))

end

end A077241.P12751841209185113568

namespace A077241

/-- `A276599(n+1)+A276599(n+1)-A276601(n+1)` -/
def P12751841209185113568.Spec : Prop :=
  ∀ n, P12751841209185113568.a n = A077241 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12751841209185113568.correct : P12751841209185113568.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077241, Nat.add_sub_cancel, A077241.P12751841209185113568.a, A077241.P9167837334375106320.a, A276599, A276599.P10298511495582318171.a, A276601, A276601.P10375617308700922939.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 2, 1] [1, 0, -6, 0, 1] [1] [1, 0, -6, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A077241

/-! ## A077241.P15429578123520927107

`A133326(n+1)-A276601(n+1)`
-/

namespace A077241.P15429578123520927107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133326 (n + 1) - A276601 (n + 1)

end

end A077241.P15429578123520927107

namespace A077241

/-- `A133326(n+1)-A276601(n+1)` -/
def P15429578123520927107.Spec : Prop :=
  ∀ n, P15429578123520927107.a n = A077241 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15429578123520927107.correct : P15429578123520927107.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077241, Nat.add_sub_cancel, A077241.P15429578123520927107.a, A077241.P9167837334375106320.a, A133326, A133326.P17472539028478728904.a, A276601, A276601.P10375617308700922939.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 2, 1] [1, 0, -6, 0, 1] [1] [1, 0, -6, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 8, 8, 2] [1, 0, -6, 0, 1] [1] [1, 0, -6, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A077241

/-! ## A077241.P8533836276126194907

`2*A077442(n)-A276599(n+1)`
-/

namespace A077241.P8533836276126194907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A077442 n - A276599 (n + 1)

end

end A077241.P8533836276126194907

namespace A077241

/-- `2*A077442(n)-A276599(n+1)` -/
def P8533836276126194907.Spec : Prop :=
  ∀ n, P8533836276126194907.a n = A077241 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8533836276126194907.correct : P8533836276126194907.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077241, Nat.add_sub_cancel, A077241.P8533836276126194907.a, A077241.P9167837334375106320.a, A077442, A077442.P5365725196135431376.a, A276599, A276599.P10298511495582318171.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 2, 1] [1, 0, -6, 0, 1] [1] [1, 0, -6, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A077241

/-!
# A077242: Combined Diophantine Chebyshev sequences A077240 and A077239.

The programs for A077242, the canonical program `A077242.P13457128912001529896` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077242 has offset 0).

The definition of A077242 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077242.P13427143259893526046

`ogf((5+7x-7x^2-5x^3)/(1-6x^2+x^4))`
-/

namespace A077242.P13427143259893526046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 7, -7, -5] [1, 0, -6, 0, 1] n

end

end A077242.P13427143259893526046

namespace A077242

/-- `ogf((5+7x-7x^2-5x^3)/(1-6x^2+x^4))` -/
def P13427143259893526046.Spec : Prop :=
  ∀ n, P13427143259893526046.a n = A077242 n

/-- Found by the tactic `generating_function`. -/
theorem P13427143259893526046.correct : P13427143259893526046.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077242, Nat.add_sub_cancel, A077242.P13427143259893526046.a, A077242.P13457128912001529896.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A077242

/-! ## A077242.P13457128912001529896

`6*a(n-2)-a(n-4)` with `a(0)=5, a(1)=7, a(2)=23, a(3)=37`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077242

/-- `6*a(n-2)-a(n-4)` -/
def P13457128912001529896.Spec : Prop :=
  ∀ n, P13457128912001529896.a n = A077242 n

theorem P13457128912001529896.correct : P13457128912001529896.Spec := by
  intro n
  simp only [A077242]

end A077242

/-! ## A077242.P3026962684121228543

`4*A156066(n+1)-A077443(n+1)`
-/

namespace A077242.P3026962684121228543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A156066 (n + 1) - A077443 (n + 1)

end

end A077242.P3026962684121228543

namespace A077242

/-- `4*A156066(n+1)-A077443(n+1)` -/
def P3026962684121228543.Spec : Prop :=
  ∀ n, P3026962684121228543.a n = A077242 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3026962684121228543.correct : P3026962684121228543.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077242] [A077242.P3026962684121228543.a, A077242.P13457128912001529896.a] [A077443, A077443.P9244369192480918975.a, A156066, A156066.P5977373955940047997.a, A124124, A124124.P2045263938805169186.a]

end A077242

/-! ## A077242.P3240864148730802561

`A143609(A109613(n))+A077443(n+1)`
-/

namespace A077242.P3240864148730802561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143609 (A109613 n).toNat + A077443 (n + 1)

end

end A077242.P3240864148730802561

namespace A077242

/-- `A143609(A109613(n))+A077443(n+1)` -/
def P3240864148730802561.Spec : Prop :=
  ∀ n, P3240864148730802561.a n = A077242 n

end A077242

/-! ## A077242.P9923991664574082958

`A001333(A052928(n))+Δ[A077446(n+1)]`
-/

namespace A077242.P9923991664574082958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077446 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (A052928 n).toNat + (f1 (n + 1) - f1 n)

end

end A077242.P9923991664574082958

namespace A077242

/-- `A001333(A052928(n))+Δ[A077446(n+1)]` -/
def P9923991664574082958.Spec : Prop :=
  ∀ n, P9923991664574082958.a n = A077242 n

end A077242

/-! ## A077242.P12596158902452141443

`A077443(n+1)+A123335(n)+A078057(n)`
-/

namespace A077242.P12596158902452141443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077443 (n + 1) + (A123335 n + A078057 n)

end

end A077242.P12596158902452141443

namespace A077242

/-- `A077443(n+1)+A123335(n)+A078057(n)` -/
def P12596158902452141443.Spec : Prop :=
  ∀ n, P12596158902452141443.a n = A077242 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12596158902452141443.correct : P12596158902452141443.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077242] [A077242.P12596158902452141443.a, A077242.P13457128912001529896.a] [A077443, A077443.P9244369192480918975.a, A078057, A078057.P11711622473166393026.a, A123335, A123335.P5525109471307577526.a, A124124, A124124.P2045263938805169186.a]

end A077242

/-! ## A077242.P6678982580255579396

`(A143608(n+2)+A143608(n+7))%A143608(n+3)`
-/

namespace A077242.P6678982580255579396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A143608 (n + 2) + A143608 (n + 7)) (A143608 (n + 3))

end

end A077242.P6678982580255579396

namespace A077242

/-- `(A143608(n+2)+A143608(n+7))%A143608(n+3)` -/
def P6678982580255579396.Spec : Prop :=
  ∀ n, P6678982580255579396.a n = A077242 n

end A077242

/-! ## A077242.P11075630275004487975

`A048655(n)+A265185(n)/A143095(n)`
-/

namespace A077242.P11075630275004487975
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048655 n : ℚ) + (A265185 n : ℚ) / (A143095 n : ℚ)

end

end A077242.P11075630275004487975

namespace A077242

/-- `A048655(n)+A265185(n)/A143095(n)` -/
def P11075630275004487975.Spec : Prop :=
  ∀ n, P11075630275004487975.a n = (A077242 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P11075630275004487975.correct : P11075630275004487975.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A077242] [A077242.P11075630275004487975.a, A077242.P13457128912001529896.a] [A048655, A048655.P1606543997500894648.a, A143095, A143095.P12742843081317708221.a, A265185, A265185.P13911797425153417806.a, A056236, A056236.P4307867653412060877.a]

end A077242

/-!
# A077243: Bisection (odd part) of Chebyshev sequence with Diophantine property.

The programs for A077243, the canonical program `A077243.P15057174032571978223` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077243 has offset 0).

The definition of A077243 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077243.P12259073985118108384

`ogf((2+x)/(1-8x+x^2))`
-/

namespace A077243.P12259073985118108384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1] [1, -8, 1] n

end

end A077243.P12259073985118108384

namespace A077243

/-- `ogf((2+x)/(1-8x+x^2))` -/
def P12259073985118108384.Spec : Prop :=
  ∀ n, P12259073985118108384.a n = A077243 n

/-- Found by the tactic `generating_function`. -/
theorem P12259073985118108384.correct : P12259073985118108384.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077243, Nat.add_sub_cancel, A077243.P12259073985118108384.a, A077243.P15057174032571978223.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A077243

/-! ## A077243.P15057174032571978223

`8*a(n-1)-a(n-2)` with `a(0)=2, a(1)=17`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077243

/-- `8*a(n-1)-a(n-2)` -/
def P15057174032571978223.Spec : Prop :=
  ∀ n, P15057174032571978223.a n = A077243 n

theorem P15057174032571978223.correct : P15057174032571978223.Spec := by
  intro n
  simp only [A077243]

end A077243

/-! ## A077243.P7886618140212273075

`A077247(Δ[n²])`
-/

namespace A077243.P7886618140212273075
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077247 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A077243.P7886618140212273075

namespace A077243

/-- `A077247(Δ[n²])` -/
def P7886618140212273075.Spec : Prop :=
  ∀ n, P7886618140212273075.a n = A077243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7886618140212273075.correct : P7886618140212273075.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077243] [A077243.P7886618140212273075.f1, A077243.P7886618140212273075.a, A077243.P15057174032571978223.a] [A077247, A077247.P10612242558349974753.a]

end A077243

/-! ## A077243.P16442860190868544420

`Δ[A105045(Δ[n²])]`
-/

namespace A077243.P16442860190868544420
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105045 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A077243.P16442860190868544420

namespace A077243

/-- `Δ[A105045(Δ[n²])]` -/
def P16442860190868544420.Spec : Prop :=
  ∀ n, P16442860190868544420.a n = A077243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16442860190868544420.correct : P16442860190868544420.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077243] [A077243.P16442860190868544420.f2, A077243.P16442860190868544420.f1, A077243.P16442860190868544420.a, A077243.P15057174032571978223.a] [A105045, A105045.P17727958157420858603.a]

end A077243

/-! ## A077243.P1967985554846582973

`Δ[A105076(Δ[n²])]`
-/

namespace A077243.P1967985554846582973
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105076 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A077243.P1967985554846582973

namespace A077243

/-- `Δ[A105076(Δ[n²])]` -/
def P1967985554846582973.Spec : Prop :=
  ∀ n, P1967985554846582973.a n = A077243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1967985554846582973.correct : P1967985554846582973.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077243] [A077243.P1967985554846582973.f2, A077243.P1967985554846582973.f1, A077243.P1967985554846582973.a, A077243.P15057174032571978223.a] [A105076, A105076.P8360830396209348555.a]

end A077243

/-! ## A077243.P2206683850018827209

`3*A095003(n+1)-1`
-/

namespace A077243.P2206683850018827209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A095003 (n + 1) - 1

end

end A077243.P2206683850018827209

namespace A077243

/-- `3*A095003(n+1)-1` -/
def P2206683850018827209.Spec : Prop :=
  ∀ n, P2206683850018827209.a n = A077243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2206683850018827209.correct : P2206683850018827209.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077243] [A077243.P2206683850018827209.a, A077243.P15057174032571978223.a] [A095003, A095003.P11937971178776369156.a]

end A077243

/-! ## A077243.P12577575450712739461

`A057080(n)+A001090(n+1)`
-/

namespace A077243.P12577575450712739461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057080 n + A001090 (n + 1)

end

end A077243.P12577575450712739461

namespace A077243

/-- `A057080(n)+A001090(n+1)` -/
def P12577575450712739461.Spec : Prop :=
  ∀ n, P12577575450712739461.a n = A077243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12577575450712739461.correct : P12577575450712739461.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077243] [A077243.P12577575450712739461.a, A077243.P15057174032571978223.a] [A001090, A001090.P18442934862726773041.a, A057080, A057080.P5160504863345441443.a]

end A077243

/-! ## A077243.P14199020957239679905

`A136325(n+1)-A070997(n)`
-/

namespace A077243.P14199020957239679905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136325 (n + 1) - A070997 n

end

end A077243.P14199020957239679905

namespace A077243

/-- `A136325(n+1)-A070997(n)` -/
def P14199020957239679905.Spec : Prop :=
  ∀ n, P14199020957239679905.a n = A077243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14199020957239679905.correct : P14199020957239679905.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077243] [A077243.P14199020957239679905.a, A077243.P15057174032571978223.a] [A070997, A070997.P10308215639543342380.a, A136325, A136325.P3497085767817226290.a]

end A077243

/-! ## A077243.P7010458026724992621

`A136325(n)+2*A070997(n)`
-/

namespace A077243.P7010458026724992621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136325 n + 2 * A070997 n

end

end A077243.P7010458026724992621

namespace A077243

/-- `A136325(n)+2*A070997(n)` -/
def P7010458026724992621.Spec : Prop :=
  ∀ n, P7010458026724992621.a n = A077243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7010458026724992621.correct : P7010458026724992621.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077243] [A077243.P7010458026724992621.a, A077243.P15057174032571978223.a] [A070997, A070997.P10308215639543342380.a, A136325, A136325.P3497085767817226290.a]

end A077243

/-! ## A077243.P11305729338381816728

`2*A057080(n)-A001090(n)`
-/

namespace A077243.P11305729338381816728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A057080 n - A001090 n

end

end A077243.P11305729338381816728

namespace A077243

/-- `2*A057080(n)-A001090(n)` -/
def P11305729338381816728.Spec : Prop :=
  ∀ n, P11305729338381816728.a n = A077243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11305729338381816728.correct : P11305729338381816728.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077243] [A077243.P11305729338381816728.a, A077243.P15057174032571978223.a] [A001090, A001090.P18442934862726773041.a, A057080, A057080.P5160504863345441443.a]

end A077243

/-! ## A077243.P15410507451199202615

`A136325(n+1)-Δ[A001090(n)]`
-/

namespace A077243.P15410507451199202615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001090 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136325 (n + 1) - (f1 (n + 1) - f1 n)

end

end A077243.P15410507451199202615

namespace A077243

/-- `A136325(n+1)-Δ[A001090(n)]` -/
def P15410507451199202615.Spec : Prop :=
  ∀ n, P15410507451199202615.a n = A077243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15410507451199202615.correct : P15410507451199202615.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077243] [A077243.P15410507451199202615.f1, A077243.P15410507451199202615.a, A077243.P15057174032571978223.a] [A001090, A001090.P18442934862726773041.a, A136325, A136325.P3497085767817226290.a]

end A077243

/-! ## A077243.P6050933345748794433

`A001090(n)+∑[2*A070997(n)]`
-/

namespace A077243.P6050933345748794433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A070997 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001090 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077243.P6050933345748794433

namespace A077243

/-- `A001090(n)+∑[2*A070997(n)]` -/
def P6050933345748794433.Spec : Prop :=
  ∀ n, P6050933345748794433.a n = A077243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6050933345748794433.correct : P6050933345748794433.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077243] [A077243.P6050933345748794433.f1, A077243.P6050933345748794433.a, A077243.P15057174032571978223.a] [A001090, A001090.P18442934862726773041.a, A070997, A070997.P10308215639543342380.a]

end A077243

/-! ## A077243.P8442784256930335267

`A136325(n)+Δ[2*A001090(n)]`
-/

namespace A077243.P8442784256930335267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001090 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136325 n + (f1 (n + 1) - f1 n)

end

end A077243.P8442784256930335267

namespace A077243

/-- `A136325(n)+Δ[2*A001090(n)]` -/
def P8442784256930335267.Spec : Prop :=
  ∀ n, P8442784256930335267.a n = A077243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8442784256930335267.correct : P8442784256930335267.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077243] [A077243.P8442784256930335267.f1, A077243.P8442784256930335267.a, A077243.P15057174032571978223.a] [A001090, A001090.P18442934862726773041.a, A136325, A136325.P3497085767817226290.a]

end A077243

/-! ## A077243.P14593849637029518335

`A057080(n)+A041023(2*n+1)`
-/

namespace A077243.P14593849637029518335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057080 n + A041023 (2 * n + 1)

end

end A077243.P14593849637029518335

namespace A077243

/-- `A057080(n)+A041023(2*n+1)` -/
def P14593849637029518335.Spec : Prop :=
  ∀ n, P14593849637029518335.a n = A077243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14593849637029518335.correct : P14593849637029518335.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077243] [A077243.P14593849637029518335.a, A077243.P15057174032571978223.a] [A041023, A041023.P1461513321263085676.a, A057080, A057080.P5160504863345441443.a]

end A077243

/-! ## A077243.P1582979821821670425

`A177187(2*(n+1))+A057080(n)`
-/

namespace A077243.P1582979821821670425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177187 (2 * (n + 1)) + A057080 n

end

end A077243.P1582979821821670425

namespace A077243

/-- `A177187(2*(n+1))+A057080(n)` -/
def P1582979821821670425.Spec : Prop :=
  ∀ n, P1582979821821670425.a n = A077243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1582979821821670425.correct : P1582979821821670425.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077243] [A077243.P1582979821821670425.a, A077243.P15057174032571978223.a] [A057080, A057080.P5160504863345441443.a, A177187, A177187.P13677224668051193303.a]

end A077243

/-! ## A077243.P14607374314295517483

`A136325(n+1)-A041023(2*n)`
-/

namespace A077243.P14607374314295517483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136325 (n + 1) - A041023 (2 * n)

end

end A077243.P14607374314295517483

namespace A077243

/-- `A136325(n+1)-A041023(2*n)` -/
def P14607374314295517483.Spec : Prop :=
  ∀ n, P14607374314295517483.a n = A077243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14607374314295517483.correct : P14607374314295517483.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077243] [A077243.P14607374314295517483.a, A077243.P15057174032571978223.a] [A041023, A041023.P1461513321263085676.a, A136325, A136325.P3497085767817226290.a]

end A077243

/-! ## A077243.P15469609659991094841

`A145542(2*(n+1))-A070997(n)`
-/

namespace A077243.P15469609659991094841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145542 (2 * (n + 1)) - A070997 n

end

end A077243.P15469609659991094841

namespace A077243

/-- `A145542(2*(n+1))-A070997(n)` -/
def P15469609659991094841.Spec : Prop :=
  ∀ n, P15469609659991094841.a n = A077243 n

end A077243

/-! ## A077243.P4859867259560830751

`A077244(n)-A199336(2*n+1)`
-/

namespace A077243.P4859867259560830751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077244 n - A199336 (2 * n + 1)

end

end A077243.P4859867259560830751

namespace A077243

/-- `A077244(n)-A199336(2*n+1)` -/
def P4859867259560830751.Spec : Prop :=
  ∀ n, P4859867259560830751.a n = A077243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4859867259560830751.correct : P4859867259560830751.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077243] [A077243.P4859867259560830751.a, A077243.P15057174032571978223.a] [A077244, A077244.P7143022164104243357.a, A199336, A199336.P181522057124853812.a]

end A077243

/-! ## A077243.P5992104726932696520

`A199336(2*(n+1))-A341927(n)`
-/

namespace A077243.P5992104726932696520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199336 (2 * (n + 1)) - A341927 n

end

end A077243.P5992104726932696520

namespace A077243

/-- `A199336(2*(n+1))-A341927(n)` -/
def P5992104726932696520.Spec : Prop :=
  ∀ n, P5992104726932696520.a n = A077243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5992104726932696520.correct : P5992104726932696520.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077243] [A077243.P5992104726932696520.a, A077243.P15057174032571978223.a] [A199336, A199336.P181522057124853812.a, A341927, A341927.P4772011857449521180.a]

end A077243

/-! ## A077243.P5795330035268978184

`A145543(2*n+1)+A001090(n+1)`
-/

namespace A077243.P5795330035268978184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145543 (2 * n + 1) + A001090 (n + 1)

end

end A077243.P5795330035268978184

namespace A077243

/-- `A145543(2*n+1)+A001090(n+1)` -/
def P5795330035268978184.Spec : Prop :=
  ∀ n, P5795330035268978184.a n = A077243 n

end A077243

/-!
# A077244: Bisection (odd part) of Chebyshev sequence with Diophantine property.

The programs for A077244, the canonical program `A077244.P7143022164104243357` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077244 has offset 0).

The definition of A077244 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077244.P7236409208919952306

`ogf((3-2x)/(1-8x+x^2))`
-/

namespace A077244.P7236409208919952306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -2] [1, -8, 1] n

end

end A077244.P7236409208919952306

namespace A077244

/-- `ogf((3-2x)/(1-8x+x^2))` -/
def P7236409208919952306.Spec : Prop :=
  ∀ n, P7236409208919952306.a n = A077244 n

/-- Found by the tactic `generating_function`. -/
theorem P7236409208919952306.correct : P7236409208919952306.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077244, Nat.add_sub_cancel, A077244.P7236409208919952306.a, A077244.P7143022164104243357.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A077244

/-! ## A077244.P7143022164104243357

`8*a(n-1)-a(n-2)` with `a(0)=3, a(1)=22`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077244

/-- `8*a(n-1)-a(n-2)` -/
def P7143022164104243357.Spec : Prop :=
  ∀ n, P7143022164104243357.a n = A077244 n

theorem P7143022164104243357.correct : P7143022164104243357.Spec := by
  intro n
  simp only [A077244]

end A077244

/-! ## A077244.P14372263956117206335

`A077248(Δ[n²])`
-/

namespace A077244.P14372263956117206335
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077248 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A077244.P14372263956117206335

namespace A077244

/-- `A077248(Δ[n²])` -/
def P14372263956117206335.Spec : Prop :=
  ∀ n, P14372263956117206335.a n = A077244 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14372263956117206335.correct : P14372263956117206335.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077244] [A077244.P14372263956117206335.f1, A077244.P14372263956117206335.a, A077244.P7143022164104243357.a] [A077248, A077248.P622280321494726667.a]

end A077244

/-! ## A077244.P2621993201850669134

`∑[A199338(2*n+1)]+2`
-/

namespace A077244.P2621993201850669134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199338 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A077244.P2621993201850669134

namespace A077244

/-- `∑[A199338(2*n+1)]+2` -/
def P2621993201850669134.Spec : Prop :=
  ∀ n, P2621993201850669134.a n = A077244 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2621993201850669134.correct : P2621993201850669134.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077244] [A077244.P2621993201850669134.f1, A077244.P2621993201850669134.a, A077244.P7143022164104243357.a] [A199338, A199338.P7413296579846047542.a]

end A077244

/-! ## A077244.P13683246069478811018

`record[A077248(A014681(n)+1)]`
-/

namespace A077244.P13683246069478811018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077248 (A014681 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077244.P13683246069478811018

namespace A077244

/-- `record[A077248(A014681(n)+1)]` -/
def P13683246069478811018.Spec : Prop :=
  ∀ n, P13683246069478811018.a n = A077244 n

end A077244

/-! ## A077244.P15482197747183948672

`A001090(n)+Δ[A136325(n)]`
-/

namespace A077244.P15482197747183948672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136325 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001090 n + (f1 (n + 1) - f1 n)

end

end A077244.P15482197747183948672

namespace A077244

/-- `A001090(n)+Δ[A136325(n)]` -/
def P15482197747183948672.Spec : Prop :=
  ∀ n, P15482197747183948672.a n = A077244 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15482197747183948672.correct : P15482197747183948672.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077244] [A077244.P15482197747183948672.f1, A077244.P15482197747183948672.a, A077244.P7143022164104243357.a] [A001090, A001090.P18442934862726773041.a, A136325, A136325.P3497085767817226290.a]

end A077244

/-! ## A077244.P10556262900106150127

`record[A077248(A033999(n)+n)]`
-/

namespace A077244.P10556262900106150127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077248 (A033999 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077244.P10556262900106150127

namespace A077244

/-- `record[A077248(A033999(n)+n)]` -/
def P10556262900106150127.Spec : Prop :=
  ∀ n, P10556262900106150127.a n = A077244 n

end A077244

/-! ## A077244.P5127123211683278431

`A341929(n+1)+A070997(n)`
-/

namespace A077244.P5127123211683278431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341929 (n + 1) + A070997 n

end

end A077244.P5127123211683278431

namespace A077244

/-- `A341929(n+1)+A070997(n)` -/
def P5127123211683278431.Spec : Prop :=
  ∀ n, P5127123211683278431.a n = A077244 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5127123211683278431.correct : P5127123211683278431.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077244] [A077244.P5127123211683278431.a, A077244.P7143022164104243357.a] [A070997, A070997.P10308215639543342380.a, A341929, A341929.P8999668053479383594.a]

end A077244

/-! ## A077244.P876139327347687710

`A144479(n+1)-A001090(n)`
-/

namespace A077244.P876139327347687710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144479 (n + 1) - A001090 n

end

end A077244.P876139327347687710

namespace A077244

/-- `A144479(n+1)-A001090(n)` -/
def P876139327347687710.Spec : Prop :=
  ∀ n, P876139327347687710.a n = A077244 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P876139327347687710.correct : P876139327347687710.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077244] [A077244.P876139327347687710.a, A077244.P7143022164104243357.a] [A001090, A001090.P18442934862726773041.a, A144479, A144479.P3142805812909204977.a]

end A077244

/-! ## A077244.P15863064150428816101

`A001091(n)+2*A057080(n)`
-/

namespace A077244.P15863064150428816101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001091 n + 2 * A057080 n

end

end A077244.P15863064150428816101

namespace A077244

/-- `A001091(n)+2*A057080(n)` -/
def P15863064150428816101.Spec : Prop :=
  ∀ n, P15863064150428816101.a n = A077244 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15863064150428816101.correct : P15863064150428816101.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077244] [A077244.P15863064150428816101.a, A077244.P7143022164104243357.a] [A001091, A001091.P16201814864229132762.a, A057080, A057080.P5160504863345441443.a]

end A077244

/-! ## A077244.P2493857541589583974

`2*A077246(n)-A001091(n)`
-/

namespace A077244.P2493857541589583974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A077246 n - A001091 n

end

end A077244.P2493857541589583974

namespace A077244

/-- `2*A077246(n)-A001091(n)` -/
def P2493857541589583974.Spec : Prop :=
  ∀ n, P2493857541589583974.a n = A077244 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2493857541589583974.correct : P2493857541589583974.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077244] [A077244.P2493857541589583974.a, A077244.P7143022164104243357.a] [A001091, A001091.P16201814864229132762.a, A077246, A077246.P3618304788169520106.a]

end A077244

/-! ## A077244.P5152750457698426046

`A001090(n+1)+2*A070997(n)`
-/

namespace A077244.P5152750457698426046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001090 (n + 1) + 2 * A070997 n

end

end A077244.P5152750457698426046

namespace A077244

/-- `A001090(n+1)+2*A070997(n)` -/
def P5152750457698426046.Spec : Prop :=
  ∀ n, P5152750457698426046.a n = A077244 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5152750457698426046.correct : P5152750457698426046.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077244] [A077244.P5152750457698426046.a, A077244.P7143022164104243357.a] [A001090, A001090.P18442934862726773041.a, A070997, A070997.P10308215639543342380.a]

end A077244

/-! ## A077244.P38787277592848519

`A237262(2*(n+1))+A070997(n)`
-/

namespace A077244.P38787277592848519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237262 (2 * (n + 1)) + A070997 n

end

end A077244.P38787277592848519

namespace A077244

/-- `A237262(2*(n+1))+A070997(n)` -/
def P38787277592848519.Spec : Prop :=
  ∀ n, P38787277592848519.a n = A077244 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P38787277592848519.correct : P38787277592848519.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077244] [A077244.P38787277592848519.a, A077244.P7143022164104243357.a] [A070997, A070997.P10308215639543342380.a, A237262, A237262.P1154597669639329593.a]

end A077244

/-! ## A077244.P3167064093367559669

`A199336(2*(n+1))-A001090(n)`
-/

namespace A077244.P3167064093367559669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199336 (2 * (n + 1)) - A001090 n

end

end A077244.P3167064093367559669

namespace A077244

/-- `A199336(2*(n+1))-A001090(n)` -/
def P3167064093367559669.Spec : Prop :=
  ∀ n, P3167064093367559669.a n = A077244 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3167064093367559669.correct : P3167064093367559669.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077244] [A077244.P3167064093367559669.a, A077244.P7143022164104243357.a] [A001090, A001090.P18442934862726773041.a, A199336, A199336.P181522057124853812.a]

end A077244

/-! ## A077244.P8069784528594013040

`A001090(n+1)+2*A041023(2*n)`
-/

namespace A077244.P8069784528594013040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001090 (n + 1) + 2 * A041023 (2 * n)

end

end A077244.P8069784528594013040

namespace A077244

/-- `A001090(n+1)+2*A041023(2*n)` -/
def P8069784528594013040.Spec : Prop :=
  ∀ n, P8069784528594013040.a n = A077244 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8069784528594013040.correct : P8069784528594013040.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077244] [A077244.P8069784528594013040.a, A077244.P7143022164104243357.a] [A001090, A001090.P18442934862726773041.a, A041023, A041023.P1461513321263085676.a]

end A077244

/-! ## A077244.P4976980793766537379

`A237262(2*(n+1))+A041023(2*n)`
-/

namespace A077244.P4976980793766537379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237262 (2 * (n + 1)) + A041023 (2 * n)

end

end A077244.P4976980793766537379

namespace A077244

/-- `A237262(2*(n+1))+A041023(2*n)` -/
def P4976980793766537379.Spec : Prop :=
  ∀ n, P4976980793766537379.a n = A077244 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4976980793766537379.correct : P4976980793766537379.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077244] [A077244.P4976980793766537379.a, A077244.P7143022164104243357.a] [A041023, A041023.P1461513321263085676.a, A237262, A237262.P1154597669639329593.a]

end A077244

/-! ## A077244.P16605672235408872608

`A001090(n+1)+2*A080871(2*n+1)`
-/

namespace A077244.P16605672235408872608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001090 (n + 1) + 2 * A080871 (2 * n + 1)

end

end A077244.P16605672235408872608

namespace A077244

/-- `A001090(n+1)+2*A080871(2*n+1)` -/
def P16605672235408872608.Spec : Prop :=
  ∀ n, P16605672235408872608.a n = A077244 n

end A077244

/-! ## A077244.P13900329107504785658

`A105045(2*n+1)+A103200(2*(n+1))`
-/

namespace A077244.P13900329107504785658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105045 (2 * n + 1) + A103200 (2 * (n + 1))

end

end A077244.P13900329107504785658

namespace A077244

/-- `A105045(2*n+1)+A103200(2*(n+1))` -/
def P13900329107504785658.Spec : Prop :=
  ∀ n, P13900329107504785658.a n = A077244 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13900329107504785658.correct : P13900329107504785658.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077244] [A077244.P13900329107504785658.a, A077244.P7143022164104243357.a] [A103200, A103200.P6274132736230566760.a, A105045, A105045.P17727958157420858603.a]

end A077244

/-! ## A077244.P5180351171238180616

`A237262(2*n+1)+2*A001090(n+1)`
-/

namespace A077244.P5180351171238180616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237262 (2 * n + 1) + 2 * A001090 (n + 1)

end

end A077244.P5180351171238180616

namespace A077244

/-- `A237262(2*n+1)+2*A001090(n+1)` -/
def P5180351171238180616.Spec : Prop :=
  ∀ n, P5180351171238180616.a n = A077244 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5180351171238180616.correct : P5180351171238180616.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077244] [A077244.P5180351171238180616.a, A077244.P7143022164104243357.a] [A001090, A001090.P18442934862726773041.a, A237262, A237262.P1154597669639329593.a]

end A077244

/-! ## A077244.P2030830592335173589

`A077246(n)+A077245(n)-A001090(n)`
-/

namespace A077244.P2030830592335173589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077246 n + A077245 n - A001090 n

end

end A077244.P2030830592335173589

namespace A077244

/-- `A077246(n)+A077245(n)-A001090(n)` -/
def P2030830592335173589.Spec : Prop :=
  ∀ n, P2030830592335173589.a n = A077244 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2030830592335173589.correct : P2030830592335173589.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077244] [A077244.P2030830592335173589.a, A077244.P7143022164104243357.a] [A001090, A001090.P18442934862726773041.a, A077245, A077245.P15138660708331962464.a, A077246, A077246.P3618304788169520106.a]

end A077244

/-!
# A077245: Bisection (even part) of Chebyshev sequence with Diophantine property.

The programs for A077245, the canonical program `A077245.P15138660708331962464` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077245 has offset 0).

The definition of A077245 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077245.P4241743479718382365

`ogf((1+2x)/(1-8x+x^2))`
-/

namespace A077245.P4241743479718382365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, -8, 1] n

end

end A077245.P4241743479718382365

namespace A077245

/-- `ogf((1+2x)/(1-8x+x^2))` -/
def P4241743479718382365.Spec : Prop :=
  ∀ n, P4241743479718382365.a n = A077245 n

/-- Found by the tactic `generating_function`. -/
theorem P4241743479718382365.correct : P4241743479718382365.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077245, Nat.add_sub_cancel, A077245.P4241743479718382365.a, A077245.P15138660708331962464.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A077245

/-! ## A077245.P15138660708331962464

`8*a(n-1)-a(n-2)` with `a(0)=1, a(1)=10`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077245

/-- `8*a(n-1)-a(n-2)` -/
def P15138660708331962464.Spec : Prop :=
  ∀ n, P15138660708331962464.a n = A077245 n

theorem P15138660708331962464.correct : P15138660708331962464.Spec := by
  intro n
  simp only [A077245]

end A077245

/-! ## A077245.P1335454398291017831

`a(n-1)/(1/2)^3-a(n-2)` with `a(0)=1, a(1)=10`
-/

namespace A077245.P1335454398291017831
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 10] fun n a =>
  a (n - 1) / ((1 : ℚ) / 2) ^ 3 - a (n - 2)

end

end A077245.P1335454398291017831

namespace A077245

/-- `a(n-1)/(1/2)^3-a(n-2)` -/
def P1335454398291017831.Spec : Prop :=
  ∀ n, P1335454398291017831.a n = (A077245 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P1335454398291017831.correct : P1335454398291017831.Spec := by
  sequence_tactic Tactics.offset_window_closers [A077245] [A077245.P1335454398291017831.a, A077245.P15138660708331962464.a] []

end A077245

/-! ## A077245.P3703559538502696675

`A077247(2*n)`
-/

namespace A077245.P3703559538502696675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077247 (2 * n)

end

end A077245.P3703559538502696675

namespace A077245

/-- `A077247(2*n)` -/
def P3703559538502696675.Spec : Prop :=
  ∀ n, P3703559538502696675.a n = A077245 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3703559538502696675.correct : P3703559538502696675.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077245] [A077245.P3703559538502696675.a, A077245.P15138660708331962464.a] [A077247, A077247.P10612242558349974753.a]

end A077245

/-! ## A077245.P15609911779975568752

`Δ[A144479(n)/2]`
-/

namespace A077245.P15609911779975568752
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144479 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A077245.P15609911779975568752

namespace A077245

/-- `Δ[A144479(n)/2]` -/
def P15609911779975568752.Spec : Prop :=
  ∀ n, P15609911779975568752.a n = (A077245 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15609911779975568752.correct : P15609911779975568752.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077245] [A077245.P15609911779975568752.f1, A077245.P15609911779975568752.a, A077245.P15138660708331962464.a] [A144479, A144479.P3142805812909204977.a]

end A077245

/-! ## A077245.P4531872249379938601

`A199338(2*n)-a(n-1)` with `a(0)=1`
-/

namespace A077245.P4531872249379938601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A199338 (2 * n) - a (n - 1)

end

end A077245.P4531872249379938601

namespace A077245

/-- `A199338(2*n)-a(n-1)` -/
def P4531872249379938601.Spec : Prop :=
  ∀ n, P4531872249379938601.a n = A077245 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4531872249379938601.correct : P4531872249379938601.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077245] [A077245.P4531872249379938601.a, A077245.P15138660708331962464.a] [A199338, A199338.P7413296579846047542.a]

end A077245

/-! ## A077245.P5553858587836862770

`Δ[A105045(A004277(n))]`
-/

namespace A077245.P5553858587836862770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105045 (A004277 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A077245.P5553858587836862770

namespace A077245

/-- `Δ[A105045(A004277(n))]` -/
def P5553858587836862770.Spec : Prop :=
  ∀ n, P5553858587836862770.a n = A077245 n

end A077245

/-! ## A077245.P9265163601626490927

`A057080(n)+A001090(n)`
-/

namespace A077245.P9265163601626490927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057080 n + A001090 n

end

end A077245.P9265163601626490927

namespace A077245

/-- `A057080(n)+A001090(n)` -/
def P9265163601626490927.Spec : Prop :=
  ∀ n, P9265163601626490927.a n = A077245 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9265163601626490927.correct : P9265163601626490927.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077245] [A077245.P9265163601626490927.a, A077245.P15138660708331962464.a] [A001090, A001090.P18442934862726773041.a, A057080, A057080.P5160504863345441443.a]

end A077245

/-! ## A077245.P14218368669494243997

`A136325(n)+A070997(n)`
-/

namespace A077245.P14218368669494243997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136325 n + A070997 n

end

end A077245.P14218368669494243997

namespace A077245

/-- `A136325(n)+A070997(n)` -/
def P14218368669494243997.Spec : Prop :=
  ∀ n, P14218368669494243997.a n = A077245 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14218368669494243997.correct : P14218368669494243997.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077245] [A077245.P14218368669494243997.a, A077245.P15138660708331962464.a] [A070997, A070997.P10308215639543342380.a, A136325, A136325.P3497085767817226290.a]

end A077245

/-! ## A077245.P7508557730133662413

`Δ[A105076(A028310(2*n))]`
-/

namespace A077245.P7508557730133662413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105076 (A028310 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A077245.P7508557730133662413

namespace A077245

/-- `Δ[A105076(A028310(2*n))]` -/
def P7508557730133662413.Spec : Prop :=
  ∀ n, P7508557730133662413.a n = A077245 n

end A077245

/-! ## A077245.P6459550756026319690

`Δ[A105076(A028310(n)+n)]`
-/

namespace A077245.P6459550756026319690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105076 (A028310 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A077245.P6459550756026319690

namespace A077245

/-- `Δ[A105076(A028310(n)+n)]` -/
def P6459550756026319690.Spec : Prop :=
  ∀ n, P6459550756026319690.a n = A077245 n

end A077245

/-! ## A077245.P10670280930251418556

`A136325(n)+Δ[A001090(n)]`
-/

namespace A077245.P10670280930251418556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001090 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136325 n + (f1 (n + 1) - f1 n)

end

end A077245.P10670280930251418556

namespace A077245

/-- `A136325(n)+Δ[A001090(n)]` -/
def P10670280930251418556.Spec : Prop :=
  ∀ n, P10670280930251418556.a n = A077245 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10670280930251418556.correct : P10670280930251418556.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077245] [A077245.P10670280930251418556.f1, A077245.P10670280930251418556.a, A077245.P15138660708331962464.a] [A001090, A001090.P18442934862726773041.a, A136325, A136325.P3497085767817226290.a]

end A077245

/-! ## A077245.P6052970199523383828

`Δ[A341929(n)]-A136325(n)`
-/

namespace A077245.P6052970199523383828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341929 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A136325 n

end

end A077245.P6052970199523383828

namespace A077245

/-- `Δ[A341929(n)]-A136325(n)` -/
def P6052970199523383828.Spec : Prop :=
  ∀ n, P6052970199523383828.a n = A077245 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6052970199523383828.correct : P6052970199523383828.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077245] [A077245.P6052970199523383828.f1, A077245.P6052970199523383828.a, A077245.P15138660708331962464.a] [A136325, A136325.P3497085767817226290.a, A341929, A341929.P8999668053479383594.a]

end A077245

/-! ## A077245.P2323464122673485354

`A341929(n+1)-A105426(n)`
-/

namespace A077245.P2323464122673485354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341929 (n + 1) - A105426 n

end

end A077245.P2323464122673485354

namespace A077245

/-- `A341929(n+1)-A105426(n)` -/
def P2323464122673485354.Spec : Prop :=
  ∀ n, P2323464122673485354.a n = A077245 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2323464122673485354.correct : P2323464122673485354.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077245] [A077245.P2323464122673485354.a, A077245.P15138660708331962464.a] [A105426, A105426.P9354949018413066780.a, A341929, A341929.P8999668053479383594.a]

end A077245

/-! ## A077245.P13074583240468371764

`A136325(n)+A041023(2*n)`
-/

namespace A077245.P13074583240468371764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136325 n + A041023 (2 * n)

end

end A077245.P13074583240468371764

namespace A077245

/-- `A136325(n)+A041023(2*n)` -/
def P13074583240468371764.Spec : Prop :=
  ∀ n, P13074583240468371764.a n = A077245 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13074583240468371764.correct : P13074583240468371764.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077245] [A077245.P13074583240468371764.a, A077245.P15138660708331962464.a] [A041023, A041023.P1461513321263085676.a, A136325, A136325.P3497085767817226290.a]

end A077245

/-! ## A077245.P3082448197715355095

`2*A070997(n)-A001091(n)`
-/

namespace A077245.P3082448197715355095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A070997 n - A001091 n

end

end A077245.P3082448197715355095

namespace A077245

/-- `2*A070997(n)-A001091(n)` -/
def P3082448197715355095.Spec : Prop :=
  ∀ n, P3082448197715355095.a n = A077245 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3082448197715355095.correct : P3082448197715355095.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077245] [A077245.P3082448197715355095.a, A077245.P15138660708331962464.a] [A001091, A001091.P16201814864229132762.a, A070997, A070997.P10308215639543342380.a]

end A077245

/-! ## A077245.P12206213308950630884

`2*A341927(n)-A341929(n)`
-/

namespace A077245.P12206213308950630884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A341927 n - A341929 n

end

end A077245.P12206213308950630884

namespace A077245

/-- `2*A341927(n)-A341929(n)` -/
def P12206213308950630884.Spec : Prop :=
  ∀ n, P12206213308950630884.a n = A077245 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12206213308950630884.correct : P12206213308950630884.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077245] [A077245.P12206213308950630884.a, A077245.P15138660708331962464.a] [A341927, A341927.P4772011857449521180.a, A341929, A341929.P8999668053479383594.a]

end A077245

/-! ## A077245.P12976103782583381511

`∑[A070997(n)]+2*A001090(n)`
-/

namespace A077245.P12976103782583381511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070997 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * A001090 n

end

end A077245.P12976103782583381511

namespace A077245

/-- `∑[A070997(n)]+2*A001090(n)` -/
def P12976103782583381511.Spec : Prop :=
  ∀ n, P12976103782583381511.a n = A077245 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12976103782583381511.correct : P12976103782583381511.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077245] [A077245.P12976103782583381511.f1, A077245.P12976103782583381511.a, A077245.P15138660708331962464.a] [A001090, A001090.P18442934862726773041.a, A070997, A070997.P10308215639543342380.a]

end A077245

/-! ## A077245.P4431758521723084348

`Δ[2*A001090(n)]-A001091(n)`
-/

namespace A077245.P4431758521723084348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001090 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A001091 n

end

end A077245.P4431758521723084348

namespace A077245

/-- `Δ[2*A001090(n)]-A001091(n)` -/
def P4431758521723084348.Spec : Prop :=
  ∀ n, P4431758521723084348.a n = A077245 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4431758521723084348.correct : P4431758521723084348.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077245] [A077245.P4431758521723084348.f1, A077245.P4431758521723084348.a, A077245.P15138660708331962464.a] [A001090, A001090.P18442934862726773041.a, A001091, A001091.P16201814864229132762.a]

end A077245

/-! ## A077245.P4321898374792081141

`A001090(n+1)+2*A001090(n)`
-/

namespace A077245.P4321898374792081141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001090 (n + 1) + 2 * A001090 n

end

end A077245.P4321898374792081141

namespace A077245

/-- `A001090(n+1)+2*A001090(n)` -/
def P4321898374792081141.Spec : Prop :=
  ∀ n, P4321898374792081141.a n = A077245 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4321898374792081141.correct : P4321898374792081141.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077245] [A077245.P4321898374792081141.a, A077245.P15138660708331962464.a] [A001090, A001090.P18442934862726773041.a]

end A077245

/-!
# A077246: Bisection (even part) of Chebyshev sequence with Diophantine property.

The programs for A077246, the canonical program `A077246.P3618304788169520106` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077246 has offset 0).

The definition of A077246 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077246.P514292539446043157

`ogf((2-3x)/(1-8x+x^2))`
-/

namespace A077246.P514292539446043157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -3] [1, -8, 1] n

end

end A077246.P514292539446043157

namespace A077246

/-- `ogf((2-3x)/(1-8x+x^2))` -/
def P514292539446043157.Spec : Prop :=
  ∀ n, P514292539446043157.a n = A077246 n

/-- Found by the tactic `generating_function`. -/
theorem P514292539446043157.correct : P514292539446043157.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077246, Nat.add_sub_cancel, A077246.P514292539446043157.a, A077246.P3618304788169520106.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A077246

/-! ## A077246.P3618304788169520106

`8*a(n-1)-a(n-2)` with `a(0)=2, a(1)=13`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077246

/-- `8*a(n-1)-a(n-2)` -/
def P3618304788169520106.Spec : Prop :=
  ∀ n, P3618304788169520106.a n = A077246 n

theorem P3618304788169520106.correct : P3618304788169520106.Spec := by
  intro n
  simp only [A077246]

end A077246

/-! ## A077246.P12030107791080180073

`A077248(2*n)`
-/

namespace A077246.P12030107791080180073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077248 (2 * n)

end

end A077246.P12030107791080180073

namespace A077246

/-- `A077248(2*n)` -/
def P12030107791080180073.Spec : Prop :=
  ∀ n, P12030107791080180073.a n = A077246 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12030107791080180073.correct : P12030107791080180073.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077246] [A077246.P12030107791080180073.a, A077246.P3618304788169520106.a] [A077248, A077248.P622280321494726667.a]

end A077246

/-! ## A077246.P14832389143706295809

`record[A077248(n)^((n+1)%2)]`
-/

namespace A077246.P14832389143706295809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077248 n ^ ((n + 1) % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077246.P14832389143706295809

namespace A077246

/-- `record[A077248(n)^((n+1)%2)]` -/
def P14832389143706295809.Spec : Prop :=
  ∀ n, P14832389143706295809.a n = A077246 n

end A077246

/-! ## A077246.P11457291946282715972

`record[A077248(A014681(n))]`
-/

namespace A077246.P11457291946282715972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077248 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077246.P11457291946282715972

namespace A077246

/-- `record[A077248(A014681(n))]` -/
def P11457291946282715972.Spec : Prop :=
  ∀ n, P11457291946282715972.a n = A077246 n

end A077246

/-! ## A077246.P4834463240844491294

`A057080(n)+A001091(n)`
-/

namespace A077246.P4834463240844491294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057080 n + A001091 n

end

end A077246.P4834463240844491294

namespace A077246

/-- `A057080(n)+A001091(n)` -/
def P4834463240844491294.Spec : Prop :=
  ∀ n, P4834463240844491294.a n = A077246 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4834463240844491294.correct : P4834463240844491294.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077246] [A077246.P4834463240844491294.a, A077246.P3618304788169520106.a] [A001091, A001091.P16201814864229132762.a, A057080, A057080.P5160504863345441443.a]

end A077246

/-! ## A077246.P17709198276500072364

`A341927(n)+A070997(n)`
-/

namespace A077246.P17709198276500072364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341927 n + A070997 n

end

end A077246.P17709198276500072364

namespace A077246

/-- `A341927(n)+A070997(n)` -/
def P17709198276500072364.Spec : Prop :=
  ∀ n, P17709198276500072364.a n = A077246 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17709198276500072364.correct : P17709198276500072364.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077246] [A077246.P17709198276500072364.a, A077246.P3618304788169520106.a] [A070997, A070997.P10308215639543342380.a, A341927, A341927.P4772011857449521180.a]

end A077246

/-! ## A077246.P9149110306363504101

`A077244(n)-A057080(n)`
-/

namespace A077246.P9149110306363504101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077244 n - A057080 n

end

end A077246.P9149110306363504101

namespace A077246

/-- `A077244(n)-A057080(n)` -/
def P9149110306363504101.Spec : Prop :=
  ∀ n, P9149110306363504101.a n = A077246 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9149110306363504101.correct : P9149110306363504101.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077246] [A077246.P9149110306363504101.a, A077246.P3618304788169520106.a] [A057080, A057080.P5160504863345441443.a, A077244, A077244.P7143022164104243357.a]

end A077246

/-! ## A077246.P8079837266378433309

`A341927(n)+Δ[A001090(n)]`
-/

namespace A077246.P8079837266378433309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001090 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341927 n + (f1 (n + 1) - f1 n)

end

end A077246.P8079837266378433309

namespace A077246

/-- `A341927(n)+Δ[A001090(n)]` -/
def P8079837266378433309.Spec : Prop :=
  ∀ n, P8079837266378433309.a n = A077246 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8079837266378433309.correct : P8079837266378433309.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077246] [A077246.P8079837266378433309.f1, A077246.P8079837266378433309.a, A077246.P3618304788169520106.a] [A001090, A001090.P18442934862726773041.a, A341927, A341927.P4772011857449521180.a]

end A077246

/-! ## A077246.P9610445772263970288

`record[A077248(n)/A000034(n)]`
-/

namespace A077246.P9610445772263970288
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077248 n : ℚ) / (A000034 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077246.P9610445772263970288

namespace A077246

/-- `record[A077248(n)/A000034(n)]` -/
def P9610445772263970288.Spec : Prop :=
  ∀ n, P9610445772263970288.a n = (A077246 n : ℚ)

end A077246

/-! ## A077246.P13879518399059589048

`record[A077248(n)^A033999(n)]`
-/

namespace A077246.P13879518399059589048
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077248 n : ℚ) ^ (A033999 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077246.P13879518399059589048

namespace A077246

/-- `record[A077248(n)^A033999(n)]` -/
def P13879518399059589048.Spec : Prop :=
  ∀ n, P13879518399059589048.a n = (A077246 n : ℚ)

end A077246

/-! ## A077246.P7248101397141111563

`A105426(n)+A001090(n+1)`
-/

namespace A077246.P7248101397141111563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105426 n + A001090 (n + 1)

end

end A077246.P7248101397141111563

namespace A077246

/-- `A105426(n)+A001090(n+1)` -/
def P7248101397141111563.Spec : Prop :=
  ∀ n, P7248101397141111563.a n = A077246 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7248101397141111563.correct : P7248101397141111563.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077246] [A077246.P7248101397141111563.a, A077246.P3618304788169520106.a] [A001090, A001090.P18442934862726773041.a, A105426, A105426.P9354949018413066780.a]

end A077246

/-! ## A077246.P7878946963086299856

`A080871(2*n)+A057080(n)`
-/

namespace A077246.P7878946963086299856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080871 (2 * n) + A057080 n

end

end A077246.P7878946963086299856

namespace A077246

/-- `A080871(2*n)+A057080(n)` -/
def P7878946963086299856.Spec : Prop :=
  ∀ n, P7878946963086299856.a n = A077246 n

end A077246

/-! ## A077246.P4465097634075078925

`2*A070997(n)-A001090(n)`
-/

namespace A077246.P4465097634075078925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A070997 n - A001090 n

end

end A077246.P4465097634075078925

namespace A077246

/-- `2*A070997(n)-A001090(n)` -/
def P4465097634075078925.Spec : Prop :=
  ∀ n, P4465097634075078925.a n = A077246 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4465097634075078925.correct : P4465097634075078925.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077246] [A077246.P4465097634075078925.a, A077246.P3618304788169520106.a] [A001090, A001090.P18442934862726773041.a, A070997, A070997.P10308215639543342380.a]

end A077246

/-! ## A077246.P3316173565079078215

`Δ[A136325(n)]-A001090(n+1)`
-/

namespace A077246.P3316173565079078215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136325 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A001090 (n + 1)

end

end A077246.P3316173565079078215

namespace A077246

/-- `Δ[A136325(n)]-A001090(n+1)` -/
def P3316173565079078215.Spec : Prop :=
  ∀ n, P3316173565079078215.a n = A077246 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3316173565079078215.correct : P3316173565079078215.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077246] [A077246.P3316173565079078215.f1, A077246.P3316173565079078215.a, A077246.P3618304788169520106.a] [A001090, A001090.P18442934862726773041.a, A136325, A136325.P3497085767817226290.a]

end A077246

/-! ## A077246.P5367680069103711987

`A144479(n)+Δ[A144479(n)/2]`
-/

namespace A077246.P5367680069103711987
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144479 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144479 n : ℚ) + (f1 (n + 1) - f1 n)

end

end A077246.P5367680069103711987

namespace A077246

/-- `A144479(n)+Δ[A144479(n)/2]` -/
def P5367680069103711987.Spec : Prop :=
  ∀ n, P5367680069103711987.a n = (A077246 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5367680069103711987.correct : P5367680069103711987.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077246] [A077246.P5367680069103711987.f1, A077246.P5367680069103711987.a, A077246.P3618304788169520106.a] [A144479, A144479.P3142805812909204977.a]

end A077246

/-! ## A077246.P14165771353890218035

`record[A077248(n)/A033999(n+2)]`
-/

namespace A077246.P14165771353890218035
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077248 n : ℚ) / (A033999 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077246.P14165771353890218035

namespace A077246

/-- `record[A077248(n)/A033999(n+2)]` -/
def P14165771353890218035.Spec : Prop :=
  ∀ n, P14165771353890218035.a n = (A077246 n : ℚ)

end A077246

/-! ## A077246.P18200428968098920610

`A177187(2*(n+1))+A105426(n)`
-/

namespace A077246.P18200428968098920610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177187 (2 * (n + 1)) + A105426 n

end

end A077246.P18200428968098920610

namespace A077246

/-- `A177187(2*(n+1))+A105426(n)` -/
def P18200428968098920610.Spec : Prop :=
  ∀ n, P18200428968098920610.a n = A077246 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18200428968098920610.correct : P18200428968098920610.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077246] [A077246.P18200428968098920610.a, A077246.P3618304788169520106.a] [A105426, A105426.P9354949018413066780.a, A177187, A177187.P13677224668051193303.a]

end A077246

/-! ## A077246.P10815259326851378078

`A237262(2*n+1)+A070997(n)`
-/

namespace A077246.P10815259326851378078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237262 (2 * n + 1) + A070997 n

end

end A077246.P10815259326851378078

namespace A077246

/-- `A237262(2*n+1)+A070997(n)` -/
def P10815259326851378078.Spec : Prop :=
  ∀ n, P10815259326851378078.a n = A077246 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10815259326851378078.correct : P10815259326851378078.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077246] [A077246.P10815259326851378078.a, A077246.P3618304788169520106.a] [A070997, A070997.P10308215639543342380.a, A237262, A237262.P1154597669639329593.a]

end A077246

/-! ## A077246.P18140309346688476325

`A322780(2*n+1)+A001091(n)`
-/

namespace A077246.P18140309346688476325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322780 (2 * n + 1) + A001091 n

end

end A077246.P18140309346688476325

namespace A077246

/-- `A322780(2*n+1)+A001091(n)` -/
def P18140309346688476325.Spec : Prop :=
  ∀ n, P18140309346688476325.a n = A077246 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18140309346688476325.correct : P18140309346688476325.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077246] [A077246.P18140309346688476325.a, A077246.P3618304788169520106.a] [A001091, A001091.P16201814864229132762.a, A322780, A322780.P6283503046525586684.a]

end A077246

/-!
# A077247: Combined Diophantine Chebyshev sequences A077245 and A077243.

The programs for A077247, the canonical program `A077247.P10612242558349974753` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077247 has offset 0).

The definition of A077247 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077247.P1935761814350181836

`ogf((1+2x+2x^2+x^3)/(1-8x^2+x^4))`
-/

namespace A077247.P1935761814350181836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 2, 1] [1, 0, -8, 0, 1] n

end

end A077247.P1935761814350181836

namespace A077247

/-- `ogf((1+2x+2x^2+x^3)/(1-8x^2+x^4))` -/
def P1935761814350181836.Spec : Prop :=
  ∀ n, P1935761814350181836.a n = A077247 n

/-- Found by the tactic `generating_function`. -/
theorem P1935761814350181836.correct : P1935761814350181836.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077247, Nat.add_sub_cancel, A077247.P1935761814350181836.a, A077247.P10612242558349974753.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A077247

/-! ## A077247.P10612242558349974753

`8*a(n-2)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=10, a(3)=17`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077247

/-- `8*a(n-2)-a(n-4)` -/
def P10612242558349974753.Spec : Prop :=
  ∀ n, P10612242558349974753.a n = A077247 n

theorem P10612242558349974753.correct : P10612242558349974753.Spec := by
  intro n
  simp only [A077247]

end A077247

/-! ## A077247.P15240129937084209331

`∑[A040001(n)*A080871(n)]`
-/

namespace A077247.P15240129937084209331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 n * A080871 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077247.P15240129937084209331

namespace A077247

/-- `∑[A040001(n)*A080871(n)]` -/
def P15240129937084209331.Spec : Prop :=
  ∀ n, P15240129937084209331.a n = A077247 n

end A077247

/-! ## A077247.P8420626346341073399

`A103200(n+1)-A105076(round(sqrt(n²+1)))`
-/

namespace A077247.P8420626346341073399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103200 (n + 1) - A105076 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

end

end A077247.P8420626346341073399

namespace A077247

/-- `A103200(n+1)-A105076(round(sqrt(n²+1)))` -/
def P8420626346341073399.Spec : Prop :=
  ∀ n, P8420626346341073399.a n = A077247 n

end A077247

/-! ## A077247.P14405093577771471812

`A105076(n+2)-A105076(A028310(n))`
-/

namespace A077247.P14405093577771471812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105076 (n + 2) - A105076 (A028310 n).toNat

end

end A077247.P14405093577771471812

namespace A077247

/-- `A105076(n+2)-A105076(A028310(n))` -/
def P14405093577771471812.Spec : Prop :=
  ∀ n, P14405093577771471812.a n = A077247 n

end A077247

/-! ## A077247.P14121397289328050399

`∑[A000034(A028310(n)+1)*A080871(n)]`
-/

namespace A077247.P14121397289328050399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A028310 n + 1).toNat * A080871 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077247.P14121397289328050399

namespace A077247

/-- `∑[A000034(A028310(n)+1)*A080871(n)]` -/
def P14121397289328050399.Spec : Prop :=
  ∀ n, P14121397289328050399.a n = A077247 n

end A077247

/-! ## A077247.P16327071089967811600

`Δ[A000034(n)*A080871(n)]`
-/

namespace A077247.P16327071089967811600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A080871 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A077247.P16327071089967811600

namespace A077247

/-- `Δ[A000034(n)*A080871(n)]` -/
def P16327071089967811600.Spec : Prop :=
  ∀ n, P16327071089967811600.a n = A077247 n

end A077247

/-! ## A077247.P9568651436949343554

`A199336(n+2)-A077248(n)`
-/

namespace A077247.P9568651436949343554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199336 (n + 2) - A077248 n

end

end A077247.P9568651436949343554

namespace A077247

/-- `A199336(n+2)-A077248(n)` -/
def P9568651436949343554.Spec : Prop :=
  ∀ n, P9568651436949343554.a n = A077247 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9568651436949343554.correct : P9568651436949343554.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077247] [A077247.P9568651436949343554.a, A077247.P10612242558349974753.a] [A077248, A077248.P622280321494726667.a, A199336, A199336.P181522057124853812.a]

end A077247

/-! ## A077247.P4767823399250696297

`Δ[ratio[A016116(n)]*A080871(n)]`
-/

namespace A077247.P4767823399250696297
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ) * (A080871 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A077247.P4767823399250696297

namespace A077247

/-- `Δ[ratio[A016116(n)]*A080871(n)]` -/
def P4767823399250696297.Spec : Prop :=
  ∀ n, P4767823399250696297.a n = (A077247 n : ℚ)

end A077247

/-! ## A077247.P15770671565224418016

`Δ[A077248(n)-A177187(n+1)]`
-/

namespace A077247.P15770671565224418016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077248 n - A177187 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A077247.P15770671565224418016

namespace A077247

/-- `Δ[A077248(n)-A177187(n+1)]` -/
def P15770671565224418016.Spec : Prop :=
  ∀ n, P15770671565224418016.a n = A077247 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15770671565224418016.correct : P15770671565224418016.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077247] [A077247.P15770671565224418016.f1, A077247.P15770671565224418016.a, A077247.P10612242558349974753.a] [A077248, A077248.P622280321494726667.a, A177187, A177187.P13677224668051193303.a]

end A077247

/-! ## A077247.P17932059639357042912

`Δ[A105076(n+1)+A105076(A028310(n))]`
-/

namespace A077247.P17932059639357042912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105076 (n + 1) + A105076 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A077247.P17932059639357042912

namespace A077247

/-- `Δ[A105076(n+1)+A105076(A028310(n))]` -/
def P17932059639357042912.Spec : Prop :=
  ∀ n, P17932059639357042912.a n = A077247 n

end A077247

/-!
# A077248: Combined Diophantine Chebyshev sequences A077246 and A077244.

The programs for A077248, the canonical program `A077248.P622280321494726667` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077248 has offset 0).

The definition of A077248 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077248.P622280321494726667

`ogf((2+3x-3x^2-2x^3)/(1-8x^2+x^4))`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077248

/-- `ogf((2+3x-3x^2-2x^3)/(1-8x^2+x^4))` -/
def P622280321494726667.Spec : Prop :=
  ∀ n, P622280321494726667.a n = A077248 n

theorem P622280321494726667.correct : P622280321494726667.Spec := by
  intro n
  simp only [A077248]

end A077248

/-! ## A077248.P6126763635424257793

`A105045(round(sqrt(n²+1)))+A103200(n+1)`
-/

namespace A077248.P6126763635424257793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105045 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat + A103200 (n + 1)

end

end A077248.P6126763635424257793

namespace A077248

/-- `A105045(round(sqrt(n²+1)))+A103200(n+1)` -/
def P6126763635424257793.Spec : Prop :=
  ∀ n, P6126763635424257793.a n = A077248 n

end A077248

/-! ## A077248.P17908930713760547494

`A237262(1+n)+A070997(A004526(n))`
-/

namespace A077248.P17908930713760547494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237262 (1 + n) + A070997 (A004526 n).toNat

end

end A077248.P17908930713760547494

namespace A077248

/-- `A237262(1+n)+A070997(A004526(n))` -/
def P17908930713760547494.Spec : Prop :=
  ∀ n, P17908930713760547494.a n = A077248 n

end A077248

/-! ## A077248.P13446075745255024013

`A237262(n+1)+A041023(A052928(n))`
-/

namespace A077248.P13446075745255024013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237262 (n + 1) + A041023 (A052928 n).toNat

end

end A077248.P13446075745255024013

namespace A077248

/-- `A237262(n+1)+A041023(A052928(n))` -/
def P13446075745255024013.Spec : Prop :=
  ∀ n, P13446075745255024013.a n = A077248 n

end A077248

/-! ## A077248.P6754551969959072084

`A103200(n+1)+A105045(A000007(n)+n)`
-/

namespace A077248.P6754551969959072084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103200 (n + 1) + A105045 (A000007 n + (n : ℤ)).toNat

end

end A077248.P6754551969959072084

namespace A077248

/-- `A103200(n+1)+A105045(A000007(n)+n)` -/
def P6754551969959072084.Spec : Prop :=
  ∀ n, P6754551969959072084.a n = A077248 n

end A077248

/-! ## A077248.P13855415633378898126

`3*A237262(n+1)-A199336(n+1)`
-/

namespace A077248.P13855415633378898126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A237262 (n + 1) - A199336 (n + 1)

end

end A077248.P13855415633378898126

namespace A077248

/-- `3*A237262(n+1)-A199336(n+1)` -/
def P13855415633378898126.Spec : Prop :=
  ∀ n, P13855415633378898126.a n = A077248 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13855415633378898126.correct : P13855415633378898126.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077248, Nat.add_sub_cancel, A077248.P13855415633378898126.a, A077248.P622280321494726667.a, A199336, A199336.P181522057124853812.a, A237262, A237262.P1154597669639329593.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 3, -3, -2] [1, 0, -8, 0, 1] [1] [1, 0, -8, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 3, -3, -1] [1, 0, -8, 0, 1] [1] [1, 0, -8, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A077248

/-!
# A077249: Bisection (odd part) of Chebyshev sequence with Diophantine property.

The programs for A077249, the canonical program `A077249.P14730453798808408170` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077249 has offset 0).

The definition of A077249 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077249.P16262898066977809152

`ogf((2+x)/(1-10x+x^2))`
-/

namespace A077249.P16262898066977809152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1] [1, -10, 1] n

end

end A077249.P16262898066977809152

namespace A077249

/-- `ogf((2+x)/(1-10x+x^2))` -/
def P16262898066977809152.Spec : Prop :=
  ∀ n, P16262898066977809152.a n = A077249 n

/-- Found by the tactic `generating_function`. -/
theorem P16262898066977809152.correct : P16262898066977809152.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077249, Nat.add_sub_cancel, A077249.P16262898066977809152.a, A077249.P14730453798808408170.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A077249

/-! ## A077249.P14730453798808408170

`10*a(n-1)-a(n-2)` with `a(0)=2, a(1)=21`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077249

/-- `10*a(n-1)-a(n-2)` -/
def P14730453798808408170.Spec : Prop :=
  ∀ n, P14730453798808408170.a n = A077249 n

theorem P14730453798808408170.correct : P14730453798808408170.Spec := by
  intro n
  simp only [A077249]

end A077249

/-! ## A077249.P3051538868990631668

`A077410(Δ[n²])`
-/

namespace A077249.P3051538868990631668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077410 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A077249.P3051538868990631668

namespace A077249

/-- `A077410(Δ[n²])` -/
def P3051538868990631668.Spec : Prop :=
  ∀ n, P3051538868990631668.a n = A077249 n

end A077249

/-! ## A077249.P3453707356517538546

`A106331(3*(n+1))`
-/

namespace A077249.P3453707356517538546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106331 (3 * (n + 1))

end

end A077249.P3453707356517538546

namespace A077249

/-- `A106331(3*(n+1))` -/
def P3453707356517538546.Spec : Prop :=
  ∀ n, P3453707356517538546.a n = A077249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3453707356517538546.correct : P3453707356517538546.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077249] [A077249.P3453707356517538546.a, A077249.P14730453798808408170.a] [A106331, A106331.P11358673231058897121.a]

end A077249

/-! ## A077249.P13240658396458734555

`record[A077410((n+1)/2^val(n+1, 2))]`
-/

namespace A077249.P13240658396458734555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077410 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077249.P13240658396458734555

namespace A077249

/-- `record[A077410((n+1)/2^val(n+1, 2))]` -/
def P13240658396458734555.Spec : Prop :=
  ∀ n, P13240658396458734555.a n = A077249 n

end A077249

/-! ## A077249.P16837386308211667811

`A138288(n)+A077251(n)`
-/

namespace A077249.P16837386308211667811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138288 n + A077251 n

end

end A077249.P16837386308211667811

namespace A077249

/-- `A138288(n)+A077251(n)` -/
def P16837386308211667811.Spec : Prop :=
  ∀ n, P16837386308211667811.a n = A077249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16837386308211667811.correct : P16837386308211667811.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077249] [A077249.P16837386308211667811.a, A077249.P14730453798808408170.a] [A077251, A077251.P9523289927858477133.a, A138288, A138288.P14569179554426450410.a, A001078, A001078.P5768478573712416427.a, A054320, A054320.P13654860824355659797.a]

end A077249

/-! ## A077249.P13528409469470642246

`record[A077410(A014681(n)+1)]`
-/

namespace A077249.P13528409469470642246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077410 (A014681 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077249.P13528409469470642246

namespace A077249

/-- `record[A077410(A014681(n)+1)]` -/
def P13528409469470642246.Spec : Prop :=
  ∀ n, P13528409469470642246.a n = A077249 n

end A077249

/-! ## A077249.P17211648517736491496

`record[A077410(A131452(n)+1)]`
-/

namespace A077249.P17211648517736491496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077410 (A131452 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077249.P17211648517736491496

namespace A077249

/-- `record[A077410(A131452(n)+1)]` -/
def P17211648517736491496.Spec : Prop :=
  ∀ n, P17211648517736491496.a n = A077249 n

end A077249

/-! ## A077249.P14223085465515653396

`A077251(n)+Δ[A004189(n)]`
-/

namespace A077249.P14223085465515653396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004189 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077251 n + (f1 (n + 1) - f1 n)

end

end A077249.P14223085465515653396

namespace A077249

/-- `A077251(n)+Δ[A004189(n)]` -/
def P14223085465515653396.Spec : Prop :=
  ∀ n, P14223085465515653396.a n = A077249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14223085465515653396.correct : P14223085465515653396.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077249] [A077249.P14223085465515653396.f1, A077249.P14223085465515653396.a, A077249.P14730453798808408170.a] [A004189, A004189.P15540389601031025057.a, A077251, A077251.P9523289927858477133.a]

end A077249

/-! ## A077249.P12497865844723337806

`Δ[A132596(n)]-A004189(n)`
-/

namespace A077249.P12497865844723337806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132596 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A004189 n

end

end A077249.P12497865844723337806

namespace A077249

/-- `Δ[A132596(n)]-A004189(n)` -/
def P12497865844723337806.Spec : Prop :=
  ∀ n, P12497865844723337806.a n = A077249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12497865844723337806.correct : P12497865844723337806.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077249] [A077249.P12497865844723337806.f1, A077249.P12497865844723337806.a, A077249.P14730453798808408170.a] [A004189, A004189.P15540389601031025057.a, A132596, A132596.P16382786537045356623.a]

end A077249

/-! ## A077249.P10861282420566902057

`A004189(n)+A001078(n+1)`
-/

namespace A077249.P10861282420566902057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004189 n + A001078 (n + 1)

end

end A077249.P10861282420566902057

namespace A077249

/-- `A004189(n)+A001078(n+1)` -/
def P10861282420566902057.Spec : Prop :=
  ∀ n, P10861282420566902057.a n = A077249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10861282420566902057.correct : P10861282420566902057.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077249] [A077249.P10861282420566902057.a, A077249.P14730453798808408170.a] [A001078, A001078.P5768478573712416427.a, A004189, A004189.P15540389601031025057.a]

end A077249

/-! ## A077249.P7659379854542135341

`A054320(n)+A004189(n+1)`
-/

namespace A077249.P7659379854542135341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054320 n + A004189 (n + 1)

end

end A077249.P7659379854542135341

namespace A077249

/-- `A054320(n)+A004189(n+1)` -/
def P7659379854542135341.Spec : Prop :=
  ∀ n, P7659379854542135341.a n = A077249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7659379854542135341.correct : P7659379854542135341.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077249] [A077249.P7659379854542135341.a, A077249.P14730453798808408170.a] [A004189, A004189.P15540389601031025057.a, A054320, A054320.P13654860824355659797.a]

end A077249

/-! ## A077249.P11645024471909629348

`A140781(n+1)+A001078(n)`
-/

namespace A077249.P11645024471909629348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140781 (n + 1) + A001078 n

end

end A077249.P11645024471909629348

namespace A077249

/-- `A140781(n+1)+A001078(n)` -/
def P11645024471909629348.Spec : Prop :=
  ∀ n, P11645024471909629348.a n = A077249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11645024471909629348.correct : P11645024471909629348.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077249] [A077249.P11645024471909629348.a, A077249.P14730453798808408170.a] [A001078, A001078.P5768478573712416427.a, A140781, A140781.P14503323869913898562.a]

end A077249

/-! ## A077249.P7538236846149003242

`A041006(2*n)-A004189(n)`
-/

namespace A077249.P7538236846149003242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041006 (2 * n) - A004189 n

end

end A077249.P7538236846149003242

namespace A077249

/-- `A041006(2*n)-A004189(n)` -/
def P7538236846149003242.Spec : Prop :=
  ∀ n, P7538236846149003242.a n = A077249 n

end A077249

/-! ## A077249.P17387428660131617763

`2*A054320(n)-A004189(n)`
-/

namespace A077249.P17387428660131617763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A054320 n - A004189 n

end

end A077249.P17387428660131617763

namespace A077249

/-- `2*A054320(n)-A004189(n)` -/
def P17387428660131617763.Spec : Prop :=
  ∀ n, P17387428660131617763.a n = A077249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17387428660131617763.correct : P17387428660131617763.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077249] [A077249.P17387428660131617763.a, A077249.P14730453798808408170.a] [A004189, A004189.P15540389601031025057.a, A054320, A054320.P13654860824355659797.a]

end A077249

/-! ## A077249.P1526809287103198073

`2*A097784(n)-A098297(n)`
-/

namespace A077249.P1526809287103198073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A097784 n - A098297 n

end

end A077249.P1526809287103198073

namespace A077249

/-- `2*A097784(n)-A098297(n)` -/
def P1526809287103198073.Spec : Prop :=
  ∀ n, P1526809287103198073.a n = A077249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1526809287103198073.correct : P1526809287103198073.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077249] [A077249.P1526809287103198073.a, A077249.P14730453798808408170.a] [A097784, A097784.P16042574278890088814.a, A098297, A098297.P14684059027801318015.a]

end A077249

/-! ## A077249.P16574732969175812552

`∑[A001078(n+1)]-A098297(n)`
-/

namespace A077249.P16574732969175812552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001078 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A098297 n

end

end A077249.P16574732969175812552

namespace A077249

/-- `∑[A001078(n+1)]-A098297(n)` -/
def P16574732969175812552.Spec : Prop :=
  ∀ n, P16574732969175812552.a n = A077249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16574732969175812552.correct : P16574732969175812552.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077249] [A077249.P16574732969175812552.f1, A077249.P16574732969175812552.a, A077249.P14730453798808408170.a] [A001078, A001078.P5768478573712416427.a, A098297, A098297.P14684059027801318015.a]

end A077249

/-! ## A077249.P9190707528971519162

`A004189(n+1)+Δ[A098297(n)]`
-/

namespace A077249.P9190707528971519162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098297 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004189 (n + 1) + (f1 (n + 1) - f1 n)

end

end A077249.P9190707528971519162

namespace A077249

/-- `A004189(n+1)+Δ[A098297(n)]` -/
def P9190707528971519162.Spec : Prop :=
  ∀ n, P9190707528971519162.a n = A077249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9190707528971519162.correct : P9190707528971519162.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077249] [A077249.P9190707528971519162.f1, A077249.P9190707528971519162.a, A077249.P14730453798808408170.a] [A004189, A004189.P15540389601031025057.a, A098297, A098297.P14684059027801318015.a]

end A077249

/-! ## A077249.P6933638458167503072

`Δ[A080874(n+1)*A080874(n)]`
-/

namespace A077249.P6933638458167503072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080874 (n + 1) * A080874 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A077249.P6933638458167503072

namespace A077249

/-- `Δ[A080874(n+1)*A080874(n)]` -/
def P6933638458167503072.Spec : Prop :=
  ∀ n, P6933638458167503072.a n = A077249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6933638458167503072.correct : P6933638458167503072.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077249] [A077249.P6933638458167503072.f1, A077249.P6933638458167503072.a, A077249.P14730453798808408170.a] [A080874, A080874.P2681462505490945935.a]

end A077249

/-! ## A077249.P16578018474675187692

`Δ[2*A098297(n)]-A004189(n)`
-/

namespace A077249.P16578018474675187692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A098297 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A004189 n

end

end A077249.P16578018474675187692

namespace A077249

/-- `Δ[2*A098297(n)]-A004189(n)` -/
def P16578018474675187692.Spec : Prop :=
  ∀ n, P16578018474675187692.a n = A077249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16578018474675187692.correct : P16578018474675187692.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077249] [A077249.P16578018474675187692.f1, A077249.P16578018474675187692.a, A077249.P14730453798808408170.a] [A004189, A004189.P15540389601031025057.a, A098297, A098297.P14684059027801318015.a]

end A077249

/-!
# A077250: Bisection (odd part) of Chebyshev sequence with Diophantine property.

The programs for A077250, the canonical program `A077250.P5999661037349471145` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077250 has offset 0).

The definition of A077250 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077250.P9997478886407111123

`ogf((11-7x)/(1-10x+x^2))`
-/

namespace A077250.P9997478886407111123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [11, -7] [1, -10, 1] n

end

end A077250.P9997478886407111123

namespace A077250

/-- `ogf((11-7x)/(1-10x+x^2))` -/
def P9997478886407111123.Spec : Prop :=
  ∀ n, P9997478886407111123.a n = A077250 n

/-- Found by the tactic `generating_function`. -/
theorem P9997478886407111123.correct : P9997478886407111123.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077250, Nat.add_sub_cancel, A077250.P9997478886407111123.a, A077250.P5999661037349471145.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A077250

/-! ## A077250.P5999661037349471145

`10*a(n-1)-a(n-2)` with `a(0)=11, a(1)=103`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077250

/-- `10*a(n-1)-a(n-2)` -/
def P5999661037349471145.Spec : Prop :=
  ∀ n, P5999661037349471145.a n = A077250 n

theorem P5999661037349471145.correct : P5999661037349471145.Spec := by
  intro n
  simp only [A077250]

end A077250

/-! ## A077250.P11594088821800870876

`sqrt(25+24*A077249(n)²)`
-/

namespace A077250.P11594088821800870876
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (25 + 24 * A077249 n ^ 2 : ℝ)

end

end A077250.P11594088821800870876

namespace A077250

/-- `sqrt(25+24*A077249(n)²)` -/
def P11594088821800870876.Spec : Prop :=
  ∀ n, P11594088821800870876.a n = (A077250 n : ℝ)

end A077250

/-! ## A077250.P16720265062407150344

`A077411(Δ[n²])`
-/

namespace A077250.P16720265062407150344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077411 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A077250.P16720265062407150344

namespace A077250

/-- `A077411(Δ[n²])` -/
def P16720265062407150344.Spec : Prop :=
  ∀ n, P16720265062407150344.a n = A077250 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16720265062407150344.correct : P16720265062407150344.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077250] [A077250.P16720265062407150344.f1, A077250.P16720265062407150344.a, A077250.P5999661037349471145.a] [A077411, A077411.P8814048664610005587.a]

end A077250

/-! ## A077250.P2833846293374174213

`A106330(3*(n+1))`
-/

namespace A077250.P2833846293374174213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106330 (3 * (n + 1))

end

end A077250.P2833846293374174213

namespace A077250

/-- `A106330(3*(n+1))` -/
def P2833846293374174213.Spec : Prop :=
  ∀ n, P2833846293374174213.a n = A077250 n

end A077250

/-! ## A077250.P11939552401683078754

`A001079(n)+Δ[A157084(n)]`
-/

namespace A077250.P11939552401683078754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157084 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001079 n + (f1 (n + 1) - f1 n)

end

end A077250.P11939552401683078754

namespace A077250

/-- `A001079(n)+Δ[A157084(n)]` -/
def P11939552401683078754.Spec : Prop :=
  ∀ n, P11939552401683078754.a n = A077250 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11939552401683078754.correct : P11939552401683078754.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077250] [A077250.P11939552401683078754.f1, A077250.P11939552401683078754.a, A077250.P5999661037349471145.a] [A001079, A001079.P5709941662240548588.a, A157084, A157084.P1974733518547052363.a]

end A077250

/-! ## A077250.P17247604461683253284

`A087799(n+1)+A001079(n)`
-/

namespace A077250.P17247604461683253284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087799 (n + 1) + A001079 n

end

end A077250.P17247604461683253284

namespace A077250

/-- `A087799(n+1)+A001079(n)` -/
def P17247604461683253284.Spec : Prop :=
  ∀ n, P17247604461683253284.a n = A077250 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17247604461683253284.correct : P17247604461683253284.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077250] [A077250.P17247604461683253284.a, A077250.P5999661037349471145.a] [A001079, A001079.P5709941662240548588.a, A087799, A087799.P5309062738963451992.a]

end A077250

/-! ## A077250.P12648723764277944549

`A054320(n+1)-A122653(n)`
-/

namespace A077250.P12648723764277944549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054320 (n + 1) - A122653 n

end

end A077250.P12648723764277944549

namespace A077250

/-- `A054320(n+1)-A122653(n)` -/
def P12648723764277944549.Spec : Prop :=
  ∀ n, P12648723764277944549.a n = A077250 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12648723764277944549.correct : P12648723764277944549.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077250] [A077250.P12648723764277944549.a, A077250.P5999661037349471145.a] [A054320, A054320.P13654860824355659797.a, A122653, A122653.P2879239991648145167.a]

end A077250

/-! ## A077250.P17376727486858694554

`A001079(n)+Δ[Δ[A098297(n)]]`
-/

namespace A077250.P17376727486858694554
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098297 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001079 n + (f1 (n + 1) - f1 n)

end

end A077250.P17376727486858694554

namespace A077250

/-- `A001079(n)+Δ[Δ[A098297(n)]]` -/
def P17376727486858694554.Spec : Prop :=
  ∀ n, P17376727486858694554.a n = A077250 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17376727486858694554.correct : P17376727486858694554.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077250] [A077250.P17376727486858694554.f2, A077250.P17376727486858694554.f1, A077250.P17376727486858694554.a, A077250.P5999661037349471145.a] [A001079, A001079.P5709941662240548588.a, A098297, A098297.P14684059027801318015.a]

end A077250

/-! ## A077250.P4806608202779674192

`A001079(n+1)+Δ[A122653(n)]`
-/

namespace A077250.P4806608202779674192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122653 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001079 (n + 1) + (f1 (n + 1) - f1 n)

end

end A077250.P4806608202779674192

namespace A077250

/-- `A001079(n+1)+Δ[A122653(n)]` -/
def P4806608202779674192.Spec : Prop :=
  ∀ n, P4806608202779674192.a n = A077250 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4806608202779674192.correct : P4806608202779674192.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077250] [A077250.P4806608202779674192.f1, A077250.P4806608202779674192.a, A077250.P5999661037349471145.a] [A001079, A001079.P5709941662240548588.a, A122653, A122653.P2879239991648145167.a]

end A077250

/-! ## A077250.P14058425008198937638

`Δ[2*A122653(n)]-A001079(n)`
-/

namespace A077250.P14058425008198937638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A122653 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A001079 n

end

end A077250.P14058425008198937638

namespace A077250

/-- `Δ[2*A122653(n)]-A001079(n)` -/
def P14058425008198937638.Spec : Prop :=
  ∀ n, P14058425008198937638.a n = A077250 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14058425008198937638.correct : P14058425008198937638.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077250] [A077250.P14058425008198937638.f1, A077250.P14058425008198937638.a, A077250.P5999661037349471145.a] [A001079, A001079.P5709941662240548588.a, A122653, A122653.P2879239991648145167.a]

end A077250

/-! ## A077250.P9444942877311013301

`record[A106330(n+3)%A106331(n+5)]`
-/

namespace A077250.P9444942877311013301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A106330 (n + 3)) (A106331 (n + 5))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077250.P9444942877311013301

namespace A077250

/-- `record[A106330(n+3)%A106331(n+5)]` -/
def P9444942877311013301.Spec : Prop :=
  ∀ n, P9444942877311013301.a n = A077250 n

end A077250

/-! ## A077250.P4440996466473320114

`A080872(2*n)+2*A001079(n+1)`
-/

namespace A077250.P4440996466473320114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080872 (2 * n) + 2 * A001079 (n + 1)

end

end A077250.P4440996466473320114

namespace A077250

/-- `A080872(2*n)+2*A001079(n+1)` -/
def P4440996466473320114.Spec : Prop :=
  ∀ n, P4440996466473320114.a n = A077250 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4440996466473320114.correct : P4440996466473320114.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077250] [A077250.P4440996466473320114.a, A077250.P5999661037349471145.a] [A001079, A001079.P5709941662240548588.a, A080872, A080872.P4709834132088589509.a]

end A077250

/-! ## A077250.P15007375094181366833

`A138288(n+1)+2*A080806(2*n+1)`
-/

namespace A077250.P15007375094181366833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138288 (n + 1) + 2 * A080806 (2 * n + 1)

end

end A077250.P15007375094181366833

namespace A077250

/-- `A138288(n+1)+2*A080806(2*n+1)` -/
def P15007375094181366833.Spec : Prop :=
  ∀ n, P15007375094181366833.a n = A077250 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15007375094181366833.correct : P15007375094181366833.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077250] [A077250.P15007375094181366833.a, A077250.P5999661037349471145.a] [A080806, A080806.P3674201817425840537.a, A138288, A138288.P14569179554426450410.a, A001078, A001078.P5768478573712416427.a, A054320, A054320.P13654860824355659797.a]

end A077250

/-! ## A077250.P8597393936031114980

`Δ[A216073(2*n+1)]-A041006(2*n+1)`
-/

namespace A077250.P8597393936031114980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216073 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A041006 (2 * n + 1)

end

end A077250.P8597393936031114980

namespace A077250

/-- `Δ[A216073(2*n+1)]-A041006(2*n+1)` -/
def P8597393936031114980.Spec : Prop :=
  ∀ n, P8597393936031114980.a n = A077250 n

end A077250

/-! ## A077250.P3809650836791053847

`A138288(n+1)+A138288(n)+A001079(n)`
-/

namespace A077250.P3809650836791053847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138288 (n + 1) + (A138288 n + A001079 n)

end

end A077250.P3809650836791053847

namespace A077250

/-- `A138288(n+1)+A138288(n)+A001079(n)` -/
def P3809650836791053847.Spec : Prop :=
  ∀ n, P3809650836791053847.a n = A077250 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3809650836791053847.correct : P3809650836791053847.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077250] [A077250.P3809650836791053847.a, A077250.P5999661037349471145.a] [A001079, A001079.P5709941662240548588.a, A138288, A138288.P14569179554426450410.a, A001078, A001078.P5768478573712416427.a, A054320, A054320.P13654860824355659797.a]

end A077250

/-! ## A077250.P3326193430697975649

`A001079(n+1)+A077409(n)-A001079(n)`
-/

namespace A077250.P3326193430697975649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001079 (n + 1) + (A077409 n - A001079 n)

end

end A077250.P3326193430697975649

namespace A077250

/-- `A001079(n+1)+A077409(n)-A001079(n)` -/
def P3326193430697975649.Spec : Prop :=
  ∀ n, P3326193430697975649.a n = A077250 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3326193430697975649.correct : P3326193430697975649.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077250] [A077250.P3326193430697975649.a, A077250.P5999661037349471145.a] [A001079, A001079.P5709941662240548588.a, A077409, A077409.P14000900255688225066.a]

end A077250

/-! ## A077250.P14963770368218443391

`A054320(n+1)+A001079(n)-A054320(n)`
-/

namespace A077250.P14963770368218443391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054320 (n + 1) + (A001079 n - A054320 n)

end

end A077250.P14963770368218443391

namespace A077250

/-- `A054320(n+1)+A001079(n)-A054320(n)` -/
def P14963770368218443391.Spec : Prop :=
  ∀ n, P14963770368218443391.a n = A077250 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14963770368218443391.correct : P14963770368218443391.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077250] [A077250.P14963770368218443391.a, A077250.P5999661037349471145.a] [A001079, A001079.P5709941662240548588.a, A054320, A054320.P13654860824355659797.a]

end A077250

/-! ## A077250.P9613474639770454784

`A077251(n+1)-(A122653(n)+A004189(n+1))`
-/

namespace A077250.P9613474639770454784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077251 (n + 1) - (A122653 n + A004189 (n + 1))

end

end A077250.P9613474639770454784

namespace A077250

/-- `A077251(n+1)-(A122653(n)+A004189(n+1))` -/
def P9613474639770454784.Spec : Prop :=
  ∀ n, P9613474639770454784.a n = A077250 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9613474639770454784.correct : P9613474639770454784.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077250] [A077250.P9613474639770454784.a, A077250.P5999661037349471145.a] [A004189, A004189.P15540389601031025057.a, A077251, A077251.P9523289927858477133.a, A122653, A122653.P2879239991648145167.a]

end A077250

/-!
# A077251: Bisection (even part) of Chebyshev sequence with Diophantine property.

The programs for A077251, the canonical program `A077251.P9523289927858477133` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077251 has offset 0).

The definition of A077251 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077251.P16325245407028724863

`ogf((1+2x)/(1-10x+x^2))`
-/

namespace A077251.P16325245407028724863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, -10, 1] n

end

end A077251.P16325245407028724863

namespace A077251

/-- `ogf((1+2x)/(1-10x+x^2))` -/
def P16325245407028724863.Spec : Prop :=
  ∀ n, P16325245407028724863.a n = A077251 n

/-- Found by the tactic `generating_function`. -/
theorem P16325245407028724863.correct : P16325245407028724863.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077251, Nat.add_sub_cancel, A077251.P16325245407028724863.a, A077251.P9523289927858477133.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A077251

/-! ## A077251.P9523289927858477133

`10*a(n-1)-a(n-2)` with `a(0)=1, a(1)=12`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077251

/-- `10*a(n-1)-a(n-2)` -/
def P9523289927858477133.Spec : Prop :=
  ∀ n, P9523289927858477133.a n = A077251 n

theorem P9523289927858477133.correct : P9523289927858477133.Spec := by
  intro n
  simp only [A077251]

end A077251

/-! ## A077251.P17615164608588153714

`sqrt((A077409(n)²-25)/24)`
-/

namespace A077251.P17615164608588153714
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((A077409 n ^ 2 - 25 : ℚ) / 24 : ℝ)

end

end A077251.P17615164608588153714

namespace A077251

/-- `sqrt((A077409(n)²-25)/24)` -/
def P17615164608588153714.Spec : Prop :=
  ∀ n, P17615164608588153714.a n = (A077251 n : ℝ)

end A077251

/-! ## A077251.P9077101649125947609

`A077410(2*n)`
-/

namespace A077251.P9077101649125947609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077410 (2 * n)

end

end A077251.P9077101649125947609

namespace A077251

/-- `A077410(2*n)` -/
def P9077101649125947609.Spec : Prop :=
  ∀ n, P9077101649125947609.a n = A077251 n

end A077251

/-! ## A077251.P15915063559504169685

`A106331(3*n+2)`
-/

namespace A077251.P15915063559504169685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106331 (3 * n + 2)

end

end A077251.P15915063559504169685

namespace A077251

/-- `A106331(3*n+2)` -/
def P15915063559504169685.Spec : Prop :=
  ∀ n, P15915063559504169685.a n = A077251 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15915063559504169685.correct : P15915063559504169685.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077251] [A077251.P15915063559504169685.a, A077251.P9523289927858477133.a] [A106331, A106331.P11358673231058897121.a]

end A077251

/-! ## A077251.P4151511492899332180

`record[A077410(A014681(n))]`
-/

namespace A077251.P4151511492899332180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077410 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077251.P4151511492899332180

namespace A077251

/-- `record[A077410(A014681(n))]` -/
def P4151511492899332180.Spec : Prop :=
  ∀ n, P4151511492899332180.a n = A077251 n

end A077251

/-! ## A077251.P2064142255353744337

`record[A077410(A131452(n))]`
-/

namespace A077251.P2064142255353744337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077410 (A131452 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077251.P2064142255353744337

namespace A077251

/-- `record[A077410(A131452(n))]` -/
def P2064142255353744337.Spec : Prop :=
  ∀ n, P2064142255353744337.a n = A077251 n

end A077251

/-! ## A077251.P192279994875903785

`A054320(n)+A004189(n)`
-/

namespace A077251.P192279994875903785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054320 n + A004189 n

end

end A077251.P192279994875903785

namespace A077251

/-- `A054320(n)+A004189(n)` -/
def P192279994875903785.Spec : Prop :=
  ∀ n, P192279994875903785.a n = A077251 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P192279994875903785.correct : P192279994875903785.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077251] [A077251.P192279994875903785.a, A077251.P9523289927858477133.a] [A004189, A004189.P15540389601031025057.a, A054320, A054320.P13654860824355659797.a]

end A077251

/-! ## A077251.P6350042762000301677

`A001078(n)+∑[A138288(n)]`
-/

namespace A077251.P6350042762000301677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138288 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001078 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077251.P6350042762000301677

namespace A077251

/-- `A001078(n)+∑[A138288(n)]` -/
def P6350042762000301677.Spec : Prop :=
  ∀ n, P6350042762000301677.a n = A077251 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6350042762000301677.correct : P6350042762000301677.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077251] [A077251.P6350042762000301677.f1, A077251.P6350042762000301677.a, A077251.P9523289927858477133.a] [A001078, A001078.P5768478573712416427.a, A138288, A138288.P14569179554426450410.a, A054320, A054320.P13654860824355659797.a]

end A077251

/-! ## A077251.P5667929664278100236

`A004189(n)+Δ[A098297(n)]`
-/

namespace A077251.P5667929664278100236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098297 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004189 n + (f1 (n + 1) - f1 n)

end

end A077251.P5667929664278100236

namespace A077251

/-- `A004189(n)+Δ[A098297(n)]` -/
def P5667929664278100236.Spec : Prop :=
  ∀ n, P5667929664278100236.a n = A077251 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5667929664278100236.correct : P5667929664278100236.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077251] [A077251.P5667929664278100236.f1, A077251.P5667929664278100236.a, A077251.P9523289927858477133.a] [A004189, A004189.P15540389601031025057.a, A098297, A098297.P14684059027801318015.a]

end A077251

/-! ## A077251.P5493399063223703147

`A004189(n+1)+A001078(n)`
-/

namespace A077251.P5493399063223703147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004189 (n + 1) + A001078 n

end

end A077251.P5493399063223703147

namespace A077251

/-- `A004189(n+1)+A001078(n)` -/
def P5493399063223703147.Spec : Prop :=
  ∀ n, P5493399063223703147.a n = A077251 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5493399063223703147.correct : P5493399063223703147.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077251] [A077251.P5493399063223703147.a, A077251.P9523289927858477133.a] [A001078, A001078.P5768478573712416427.a, A004189, A004189.P15540389601031025057.a]

end A077251

/-! ## A077251.P206531614873293443

`A259594(2*n)+A004189(n)`
-/

namespace A077251.P206531614873293443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259594 (2 * n) + A004189 n

end

end A077251.P206531614873293443

namespace A077251

/-- `A259594(2*n)+A004189(n)` -/
def P206531614873293443.Spec : Prop :=
  ∀ n, P206531614873293443.a n = A077251 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P206531614873293443.correct : P206531614873293443.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077251] [A077251.P206531614873293443.a, A077251.P9523289927858477133.a] [A004189, A004189.P15540389601031025057.a, A259594, A259594.P8555540854247109066.a]

end A077251

/-! ## A077251.P4038456552112866797

`A152448(2*n)+A122653(n)`
-/

namespace A077251.P4038456552112866797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152448 (2 * n) + A122653 n

end

end A077251.P4038456552112866797

namespace A077251

/-- `A152448(2*n)+A122653(n)` -/
def P4038456552112866797.Spec : Prop :=
  ∀ n, P4038456552112866797.a n = A077251 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4038456552112866797.correct : P4038456552112866797.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077251] [A077251.P4038456552112866797.a, A077251.P9523289927858477133.a] [A122653, A122653.P2879239991648145167.a, A152448, A152448.P3201688445814503299.a]

end A077251

/-! ## A077251.P8393233024120944331

`A054320(n)+A001078(n)/2`
-/

namespace A077251.P8393233024120944331
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054320 n : ℚ) + (A001078 n : ℚ) / 2

end

end A077251.P8393233024120944331

namespace A077251

/-- `A054320(n)+A001078(n)/2` -/
def P8393233024120944331.Spec : Prop :=
  ∀ n, P8393233024120944331.a n = (A077251 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8393233024120944331.correct : P8393233024120944331.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077251] [A077251.P8393233024120944331.a, A077251.P9523289927858477133.a] [A001078, A001078.P5768478573712416427.a, A054320, A054320.P13654860824355659797.a]

end A077251

/-! ## A077251.P12259309056706239206

`A001079(n)+7*A004189(n)`
-/

namespace A077251.P12259309056706239206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001079 n + 7 * A004189 n

end

end A077251.P12259309056706239206

namespace A077251

/-- `A001079(n)+7*A004189(n)` -/
def P12259309056706239206.Spec : Prop :=
  ∀ n, P12259309056706239206.a n = A077251 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12259309056706239206.correct : P12259309056706239206.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077251] [A077251.P12259309056706239206.a, A077251.P9523289927858477133.a] [A001079, A001079.P5709941662240548588.a, A004189, A004189.P15540389601031025057.a]

end A077251

/-! ## A077251.P2415507781357333209

`A138288(n)+floor(A004291(n)/4)`
-/

namespace A077251.P2415507781357333209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138288 n + ⌊(A004291 n : ℚ) / 4⌋

end

end A077251.P2415507781357333209

namespace A077251

/-- `A138288(n)+floor(A004291(n)/4)` -/
def P2415507781357333209.Spec : Prop :=
  ∀ n, P2415507781357333209.a n = A077251 n

end A077251

/-! ## A077251.P16749723874538571773

`Δ[A132596(n)]-A004189(n+1)`
-/

namespace A077251.P16749723874538571773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132596 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A004189 (n + 1)

end

end A077251.P16749723874538571773

namespace A077251

/-- `Δ[A132596(n)]-A004189(n+1)` -/
def P16749723874538571773.Spec : Prop :=
  ∀ n, P16749723874538571773.a n = A077251 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16749723874538571773.correct : P16749723874538571773.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077251] [A077251.P16749723874538571773.f1, A077251.P16749723874538571773.a, A077251.P9523289927858477133.a] [A004189, A004189.P15540389601031025057.a, A132596, A132596.P16382786537045356623.a]

end A077251

/-! ## A077251.P18021618909255573930

`Δ[A080873(n+1)*A080873(n)]`
-/

namespace A077251.P18021618909255573930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080873 (n + 1) * A080873 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A077251.P18021618909255573930

namespace A077251

/-- `Δ[A080873(n+1)*A080873(n)]` -/
def P18021618909255573930.Spec : Prop :=
  ∀ n, P18021618909255573930.a n = A077251 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18021618909255573930.correct : P18021618909255573930.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077251] [A077251.P18021618909255573930.f1, A077251.P18021618909255573930.a, A077251.P9523289927858477133.a] [A080873, A080873.P4260100937000409475.a]

end A077251

/-! ## A077251.P3680141908182515566

`∑[A138288(n)]+A122652(n)/2`
-/

namespace A077251.P3680141908182515566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138288 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) + (A122652 n : ℚ) / 2

end

end A077251.P3680141908182515566

namespace A077251

/-- `∑[A138288(n)]+A122652(n)/2` -/
def P3680141908182515566.Spec : Prop :=
  ∀ n, P3680141908182515566.a n = (A077251 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3680141908182515566.correct : P3680141908182515566.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077251] [A077251.P3680141908182515566.f1, A077251.P3680141908182515566.a, A077251.P9523289927858477133.a] [A122652, A122652.P586422497315091442.a, A138288, A138288.P14569179554426450410.a, A001078, A001078.P5768478573712416427.a, A054320, A054320.P13654860824355659797.a]

end A077251

/-! ## A077251.P15817950643062224709

`A004189(n)+Δ[A132596(n)/2]`
-/

namespace A077251.P15817950643062224709
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A132596 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004189 n : ℚ) + (f1 (n + 1) - f1 n)

end

end A077251.P15817950643062224709

namespace A077251

/-- `A004189(n)+Δ[A132596(n)/2]` -/
def P15817950643062224709.Spec : Prop :=
  ∀ n, P15817950643062224709.a n = (A077251 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15817950643062224709.correct : P15817950643062224709.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077251] [A077251.P15817950643062224709.f1, A077251.P15817950643062224709.a, A077251.P9523289927858477133.a] [A004189, A004189.P15540389601031025057.a, A132596, A132596.P16382786537045356623.a]

end A077251

/-!
# A077252: Sum of digits squared minus sum of digits of n.

The programs for A077252, the canonical program `A077252.P17104279724811155396` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077252 has offset 1).

The definition of A077252 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A077252.P17104279724811155396

`∑{digits}[1+n, #²-#]`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077252

/-- `∑{digits}[1+n, #²-#]` -/
def P17104279724811155396.Spec : Prop :=
  ∀ n, P17104279724811155396.a n = A077252 (n + 1)

theorem P17104279724811155396.correct : P17104279724811155396.Spec := by
  intro n
  simp only [A077252, Nat.add_sub_cancel]

end A077252

/-! ## A077252.P5092473988043453002

`2*∑{digits}[1+n, C(#, 2)]`
-/

namespace A077252.P5092473988043453002
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => Nat.choose x 2).sum

end

end A077252.P5092473988043453002

namespace A077252

/-- `2*∑{digits}[1+n, C(#, 2)]` -/
def P5092473988043453002.Spec : Prop :=
  ∀ n, (P5092473988043453002.a n : ℤ) = A077252 (n + 1)

end A077252

/-! ## A077252.P16479777321531957261

`abs(∑{digits}[n+1, #*(1-#)])`
-/

namespace A077252.P16479777321531957261
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => (x : ℤ) * (1 - (x : ℤ))).sum|

end

end A077252.P16479777321531957261

namespace A077252

/-- `abs(∑{digits}[n+1, #*(1-#)])` -/
def P16479777321531957261.Spec : Prop :=
  ∀ n, P16479777321531957261.a n = A077252 (n + 1)

end A077252

/-! ## A077252.P12521142290922603629

`-∑{digits}[n+1, #*(1-#)]`
-/

namespace A077252.P12521142290922603629
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => (x : ℤ) * (1 - (x : ℤ))).sum

end

end A077252.P12521142290922603629

namespace A077252

/-- `-∑{digits}[n+1, #*(1-#)]` -/
def P12521142290922603629.Spec : Prop :=
  ∀ n, P12521142290922603629.a n = A077252 (n + 1)

end A077252

/-! ## A077252.P16664960211746243421

`A003132(n+1)-A007953(n+1)`
-/

namespace A077252.P16664960211746243421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003132 (n + 1) - A007953 (n + 1)

end

end A077252.P16664960211746243421

namespace A077252

/-- `A003132(n+1)-A007953(n+1)` -/
def P16664960211746243421.Spec : Prop :=
  ∀ n, P16664960211746243421.a n = A077252 (n + 1)

end A077252

/-! ## A077252.P74506412623135404

`A003132(n+1)-log2(A329562(n+1))`
-/

namespace A077252.P74506412623135404
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A003132 (n + 1) : ℝ) - Real.logb 2 (A329562 (n + 1) : ℝ)

end

end A077252.P74506412623135404

namespace A077252

/-- `A003132(n+1)-log2(A329562(n+1))` -/
def P74506412623135404.Spec : Prop :=
  ∀ n, P74506412623135404.a n = (A077252 (n + 1) : ℝ)

end A077252

/-! ## A077252.P229699806161808281

`A003132(n+1)-(A085563(n+1)+A085562(n+1))`
-/

namespace A077252.P229699806161808281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003132 (n + 1) - (A085563 (n + 1) + A085562 (n + 1))

end

end A077252.P229699806161808281

namespace A077252

/-- `A003132(n+1)-(A085563(n+1)+A085562(n+1))` -/
def P229699806161808281.Spec : Prop :=
  ∀ n, P229699806161808281.a n = A077252 (n + 1)

end A077252

/-! ## A077252.P17933382344104265144

`A003132(n+1)-(A180019(n+1)+A053735(n+1))`
-/

namespace A077252.P17933382344104265144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003132 (n + 1) - (A180019 (n + 1) + A053735 (n + 1))

end

end A077252.P17933382344104265144

namespace A077252

/-- `A003132(n+1)-(A180019(n+1)+A053735(n+1))` -/
def P17933382344104265144.Spec : Prop :=
  ∀ n, P17933382344104265144.a n = A077252 (n + 1)

end A077252

/-! ## A077252.P3549881785236158091

`A003132(n+1)-A062331(n+1)/A051801(n+1)`
-/

namespace A077252.P3549881785236158091
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003132 (n + 1) : ℚ) - (A062331 (n + 1) : ℚ) / (A051801 (n + 1) : ℚ)

end

end A077252.P3549881785236158091

namespace A077252

/-- `A003132(n+1)-A062331(n+1)/A051801(n+1)` -/
def P3549881785236158091.Spec : Prop :=
  ∀ n, P3549881785236158091.a n = (A077252 (n + 1) : ℚ)

end A077252

/-! ## A077252.P3295390425611284

`A003132(n+1)-A110805(n+1)/A055642(n+1)`
-/

namespace A077252.P3295390425611284
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003132 (n + 1) : ℚ) - (A110805 (n + 1) : ℚ) / (A055642 (n + 1) : ℚ)

end

end A077252.P3295390425611284

namespace A077252

/-- `A003132(n+1)-A110805(n+1)/A055642(n+1)` -/
def P3295390425611284.Spec : Prop :=
  ∀ n, P3295390425611284.a n = (A077252 (n + 1) : ℚ)

end A077252

/-! ## A077252.P14939485670759520858

`A003132(n+1)-A276716(n+1)/A047726(n+1)`
-/

namespace A077252.P14939485670759520858
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003132 (n + 1) : ℚ) - (A276716 (n + 1) : ℚ) / (A047726 (n + 1) : ℚ)

end

end A077252.P14939485670759520858

namespace A077252

/-- `A003132(n+1)-A276716(n+1)/A047726(n+1)` -/
def P14939485670759520858.Spec : Prop :=
  ∀ n, P14939485670759520858.a n = (A077252 (n + 1) : ℚ)

end A077252

/-! ## A077252.P6034794514560331473

`A003132(n+1)+A007954(n+1)-A061762(n+1)`
-/

namespace A077252.P6034794514560331473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003132 (n + 1) + (A007954 (n + 1) - A061762 (n + 1))

end

end A077252.P6034794514560331473

namespace A077252

/-- `A003132(n+1)+A007954(n+1)-A061762(n+1)` -/
def P6034794514560331473.Spec : Prop :=
  ∀ n, P6034794514560331473.a n = A077252 (n + 1)

end A077252

/-! ## A077252.P17047154133663690059

`A003132(n+1)+A055012(n+1)-A065137(n+1)`
-/

namespace A077252.P17047154133663690059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003132 (n + 1) + (A055012 (n + 1) - A065137 (n + 1))

end

end A077252.P17047154133663690059

namespace A077252

/-- `A003132(n+1)+A055012(n+1)-A065137(n+1)` -/
def P17047154133663690059.Spec : Prop :=
  ∀ n, P17047154133663690059.a n = A077252 (n + 1)

end A077252

/-! ## A077252.P9965814945384666664

`A118881(n+1)-(A069816(n+1)+A007953(n+1))`
-/

namespace A077252.P9965814945384666664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118881 (n + 1) - (A069816 (n + 1) + A007953 (n + 1))

end

end A077252.P9965814945384666664

namespace A077252

/-- `A118881(n+1)-(A069816(n+1)+A007953(n+1))` -/
def P9965814945384666664.Spec : Prop :=
  ∀ n, P9965814945384666664.a n = A077252 (n + 1)

end A077252

/-!
# A077253: Sum of digits squared plus sum of digits of n.

The programs for A077253, the canonical program `A077253.P4185082246454392425` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077253 has offset 1).

The definition of A077253 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A077253.P4185082246454392425

`∑{digits}[1+n, #²+#]`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077253

/-- `∑{digits}[1+n, #²+#]` -/
def P4185082246454392425.Spec : Prop :=
  ∀ n, (P4185082246454392425.a n : ℤ) = A077253 (n + 1)

theorem P4185082246454392425.correct : P4185082246454392425.Spec := by
  intro n
  simp only [A077253, Nat.add_sub_cancel]

end A077253

/-! ## A077253.P2115052998315231180

`2*∑{digits}[n+1, C(#+1, 2)]`
-/

namespace A077253.P2115052998315231180
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => Nat.choose (x + 1) 2).sum

end

end A077253.P2115052998315231180

namespace A077253

/-- `2*∑{digits}[n+1, C(#+1, 2)]` -/
def P2115052998315231180.Spec : Prop :=
  ∀ n, (P2115052998315231180.a n : ℤ) = A077253 (n + 1)

end A077253

/-! ## A077253.P16652352560146004239

`∑{digits}[n+1, C(#+1, 2)]+∑{digits}[n+1, C(#+1, 2)]`
-/

namespace A077253.P16652352560146004239
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => Nat.choose (x + 1) 2).sum + ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => Nat.choose (x + 1) 2).sum

end

end A077253.P16652352560146004239

namespace A077253

/-- `∑{digits}[n+1, C(#+1, 2)]+∑{digits}[n+1, C(#+1, 2)]` -/
def P16652352560146004239.Spec : Prop :=
  ∀ n, (P16652352560146004239.a n : ℤ) = A077253 (n + 1)

end A077253

/-! ## A077253.P9337819399365389250

`2*∑{digits}[n+1, A000217(#)]`
-/

namespace A077253.P9337819399365389250
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A000217 x).sum

end

end A077253.P9337819399365389250

namespace A077253

/-- `2*∑{digits}[n+1, A000217(#)]` -/
def P9337819399365389250.Spec : Prop :=
  ∀ n, P9337819399365389250.a n = A077253 (n + 1)

end A077253

/-! ## A077253.P8318965275032693204

`A007953(n+1)+A003132(n+1)`
-/

namespace A077253.P8318965275032693204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (n + 1) + A003132 (n + 1)

end

end A077253.P8318965275032693204

namespace A077253

/-- `A007953(n+1)+A003132(n+1)` -/
def P8318965275032693204.Spec : Prop :=
  ∀ n, P8318965275032693204.a n = A077253 (n + 1)

end A077253

/-! ## A077253.P6587472141072949601

`A003132(n+1)+log2(A329562(n+1))`
-/

namespace A077253.P6587472141072949601
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A003132 (n + 1) : ℝ) + Real.logb 2 (A329562 (n + 1) : ℝ)

end

end A077253.P6587472141072949601

namespace A077253

/-- `A003132(n+1)+log2(A329562(n+1))` -/
def P6587472141072949601.Spec : Prop :=
  ∀ n, P6587472141072949601.a n = (A077253 (n + 1) : ℝ)

end A077253

/-! ## A077253.P3109359061978220164

`A003132(n+1)+A085563(n+1)+A085562(n+1)`
-/

namespace A077253.P3109359061978220164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003132 (n + 1) + (A085563 (n + 1) + A085562 (n + 1))

end

end A077253.P3109359061978220164

namespace A077253

/-- `A003132(n+1)+A085563(n+1)+A085562(n+1)` -/
def P3109359061978220164.Spec : Prop :=
  ∀ n, P3109359061978220164.a n = A077253 (n + 1)

end A077253

/-! ## A077253.P17216747727211694392

`A003132(n+1)+A180019(n+1)+A053735(n+1)`
-/

namespace A077253.P17216747727211694392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003132 (n + 1) + (A180019 (n + 1) + A053735 (n + 1))

end

end A077253.P17216747727211694392

namespace A077253

/-- `A003132(n+1)+A180019(n+1)+A053735(n+1)` -/
def P17216747727211694392.Spec : Prop :=
  ∀ n, P17216747727211694392.a n = A077253 (n + 1)

end A077253

/-! ## A077253.P2388372623698983783

`A003132(n+1)+A062331(n+1)/A051801(n+1)`
-/

namespace A077253.P2388372623698983783
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003132 (n + 1) : ℚ) + (A062331 (n + 1) : ℚ) / (A051801 (n + 1) : ℚ)

end

end A077253.P2388372623698983783

namespace A077253

/-- `A003132(n+1)+A062331(n+1)/A051801(n+1)` -/
def P2388372623698983783.Spec : Prop :=
  ∀ n, P2388372623698983783.a n = (A077253 (n + 1) : ℚ)

end A077253

/-! ## A077253.P12100049232394226808

`A003132(n+1)+A110805(n+1)/A055642(n+1)`
-/

namespace A077253.P12100049232394226808
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003132 (n + 1) : ℚ) + (A110805 (n + 1) : ℚ) / (A055642 (n + 1) : ℚ)

end

end A077253.P12100049232394226808

namespace A077253

/-- `A003132(n+1)+A110805(n+1)/A055642(n+1)` -/
def P12100049232394226808.Spec : Prop :=
  ∀ n, P12100049232394226808.a n = (A077253 (n + 1) : ℚ)

end A077253

/-! ## A077253.P6379515580039830882

`A003132(n+1)+A276716(n+1)/A047726(n+1)`
-/

namespace A077253.P6379515580039830882
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003132 (n + 1) : ℚ) + (A276716 (n + 1) : ℚ) / (A047726 (n + 1) : ℚ)

end

end A077253.P6379515580039830882

namespace A077253

/-- `A003132(n+1)+A276716(n+1)/A047726(n+1)` -/
def P6379515580039830882.Spec : Prop :=
  ∀ n, P6379515580039830882.a n = (A077253 (n + 1) : ℚ)

end A077253

/-! ## A077253.P10561751793166733588

`A003132(n+1)+A061762(n+1)-A007954(n+1)`
-/

namespace A077253.P10561751793166733588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003132 (n + 1) + (A061762 (n + 1) - A007954 (n + 1))

end

end A077253.P10561751793166733588

namespace A077253

/-- `A003132(n+1)+A061762(n+1)-A007954(n+1)` -/
def P10561751793166733588.Spec : Prop :=
  ∀ n, P10561751793166733588.a n = A077253 (n + 1)

end A077253

/-! ## A077253.P10199812426732146709

`A003132(n+1)+A065137(n+1)-A055012(n+1)`
-/

namespace A077253.P10199812426732146709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003132 (n + 1) + (A065137 (n + 1) - A055012 (n + 1))

end

end A077253.P10199812426732146709

namespace A077253

/-- `A003132(n+1)+A065137(n+1)-A055012(n+1)` -/
def P10199812426732146709.Spec : Prop :=
  ∀ n, P10199812426732146709.a n = A077253 (n + 1)

end A077253

/-! ## A077253.P9033764852891515865

`A007953(n+1)+A118881(n+1)-A069816(n+1)`
-/

namespace A077253.P9033764852891515865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (n + 1) + (A118881 (n + 1) - A069816 (n + 1))

end

end A077253.P9033764852891515865

namespace A077253

/-- `A007953(n+1)+A118881(n+1)-A069816(n+1)` -/
def P9033764852891515865.Spec : Prop :=
  ∀ n, P9033764852891515865.a n = A077253 (n + 1)

end A077253

/-!
# A077254: a(n) = prime(n)^n mod n.

The programs for A077254, there is no canonical definition to state claims against.
-/

/-! ## A077254.P10534073964296290010

`((A000040(n+1)%(n+1))^(n+1))%(n+1)`
-/

namespace A077254.P10534073964296290010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (A000040 (n + 1)) (n + 1 : ℤ) ^ (n + 1)) (n + 1 : ℤ)

end

end A077254.P10534073964296290010

/-! ## A077254.P18381336130840231181

`((A216885(n+1)%(n+1))^(n+1))%(n+1)`
-/

namespace A077254.P18381336130840231181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (A216885 (n + 1)) (n + 1 : ℤ) ^ (n + 1)) (n + 1 : ℤ)

end

end A077254.P18381336130840231181

/-! ## A077254.P9025298761660827447

`A262207(n+1)%(n+1)`
-/

namespace A077254.P9025298761660827447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A262207 (n + 1)) (n + 1 : ℤ)

end

end A077254.P9025298761660827447

/-! ## A077254.P17152307120445639373

`(A000040(n+1)^(n+1))%(n+1)`
-/

namespace A077254.P17152307120445639373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1) ^ (n + 1)) (n + 1 : ℤ)

end

end A077254.P17152307120445639373

/-! ## A077254.P4470656388865727469

`(record[A006530(n+2)]^(n+1))%(n+1)`
-/

namespace A077254.P4470656388865727469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ (n + 1)) (n + 1 : ℤ)

end

end A077254.P4470656388865727469

/-!
# A077255: Numbers k such that prime(k)^k == 1 (mod k).

The programs for A077255, there is no canonical definition to state claims against.
-/

/-! ## A077255.P8839733604094642167

`eq[1, A077254(n+1)]+1`
-/

namespace A077255.P8839733604094642167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077254 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A077255.P8839733604094642167

/-! ## A077255.P6932007017751480

`record[(n+2)/A077254(n+2)]`
-/

namespace A077255.P6932007017751480
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (A077254 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077255.P6932007017751480

/-! ## A077255.P8214450460708351775

`A000720(A077256(1+n))`
-/

namespace A077255.P8214450460708351775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A077256 (1 + n)).toNat

end

end A077255.P8214450460708351775

/-! ## A077255.P12246361309613225615

`A061395(or(1, A077256(n+1)))`
-/

namespace A077255.P12246361309613225615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (Int.lor 1 (A077256 (n + 1))).toNat

end

end A077255.P12246361309613225615

/-! ## A077255.P5903129827245695681

`A061395(2*A077256(n+1))`
-/

namespace A077255.P5903129827245695681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (2 * A077256 (n + 1)).toNat

end

end A077255.P5903129827245695681

/-! ## A077255.P10039259800789089577

`A036234(A077256(n+1)-1)`
-/

namespace A077255.P10039259800789089577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (A077256 (n + 1) - 1).toNat

end

end A077255.P10039259800789089577

/-! ## A077255.P7353627679130915582

`A049084(or(1, A077256(n+1)))`
-/

namespace A077255.P7353627679130915582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049084 (Int.lor 1 (A077256 (n + 1))).toNat

end

end A077255.P7353627679130915582

/-!
# A077256: Primes p such that p^k == 1 modulo k, where p=prime(k).

The programs for A077256, there is no canonical definition to state claims against.
-/

/-! ## A077256.P17944097620051391167

`A000040(A077255(n+1))`
-/

namespace A077256.P17944097620051391167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A077255 (n + 1)).toNat

end

end A077256.P17944097620051391167

/-! ## A077256.P11739812788341941656

`A065091(A077255(1+n)-1)`
-/

namespace A077256.P11739812788341941656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A077255 (1 + n) - 1).toNat

end

end A077256.P11739812788341941656

/-! ## A077256.P10397511005592335295

`A006005(A077255(n+1)%A006567(n+1))`
-/

namespace A077256.P10397511005592335295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (Int.tmod (A077255 (n + 1)) (A006567 (n + 1))).toNat

end

end A077256.P10397511005592335295

/-! ## A077256.P9013041490716853356

`A008578(A077255(n+1)+1)`
-/

namespace A077256.P9013041490716853356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A077255 (n + 1) + 1).toNat

end

end A077256.P9013041490716853356

/-! ## A077256.P2800195872808134826

`A075643(A077255(n+1)+1)`
-/

namespace A077256.P2800195872808134826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075643 (A077255 (n + 1) + 1).toNat

end

end A077256.P2800195872808134826

/-! ## A077256.P10544535004573093614

`p?[A000040(n+1)*A077254(n+1)]`
-/

namespace A077256.P10544535004573093614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A077254 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A077256.P10544535004573093614

/-! ## A077256.P4708068039839964866

`p?[record[A014963(n+2)]*A077254(n+1)]`
-/

namespace A077256.P4708068039839964866
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) * A077254 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A077256.P4708068039839964866

/-!
# A077259: First member of the Diophantine pair (m,k) that satisfies 5*(m^2 + m) = k^2 + k; a(n) = m.

The programs for A077259, the canonical program `A077259.P8574207951338613798` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077259 has offset 0).

The definition of A077259 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077259.P11626970463876174415

`ogf((2x+4x^2+2x^3)/(1-x-18x^2+18x^3+x^4-x^5))`
-/

namespace A077259.P11626970463876174415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 4, 2] [1, -1, -18, 18, 1, -1] n

end

end A077259.P11626970463876174415

namespace A077259

/-- `ogf((2x+4x^2+2x^3)/(1-x-18x^2+18x^3+x^4-x^5))` -/
def P11626970463876174415.Spec : Prop :=
  ∀ n, P11626970463876174415.a n = A077259 n

/-- Found by the tactic `generating_function`. -/
theorem P11626970463876174415.correct : P11626970463876174415.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077259, Nat.add_sub_cancel, A077259.P11626970463876174415.a, A077259.P8574207951338613798.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A077259

/-! ## A077259.P8574207951338613798

`18*a(n-2)-a(n-4)+8` with `a(0)=0, a(1)=2, a(2)=6, a(3)=44`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077259

/-- `18*a(n-2)-a(n-4)+8` -/
def P8574207951338613798.Spec : Prop :=
  ∀ n, P8574207951338613798.a n = A077259 n

theorem P8574207951338613798.correct : P8574207951338613798.Spec := by
  intro n
  simp only [A077259]

end A077259

/-! ## A077259.P1865150395673053047

`(A000045(A007310(n+1))-1)/2`
-/

namespace A077259.P1865150395673053047
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (A007310 (n + 1)).toNat - 1 : ℚ) / 2

end

end A077259.P1865150395673053047

namespace A077259

/-- `(A000045(A007310(n+1))-1)/2` -/
def P1865150395673053047.Spec : Prop :=
  ∀ n, P1865150395673053047.a n = (A077259 n : ℚ)

end A077259

/-! ## A077259.P15106564518042070271

`A351354(n+1)-1`
-/

namespace A077259.P15106564518042070271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351354 (n + 1) - 1

end

end A077259.P15106564518042070271

namespace A077259

/-- `A351354(n+1)-1` -/
def P15106564518042070271.Spec : Prop :=
  ∀ n, P15106564518042070271.a n = A077259 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15106564518042070271.correct : P15106564518042070271.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077259] [A077259.P15106564518042070271.a, A077259.P8574207951338613798.a] [A351354, A351354.P2002835541238274344.a]

end A077259

/-! ## A077259.P9150646603402740021

`A004695(record[6+T(n-1,k-1)])` with `a(0)=1, a(1)=5`
-/

namespace A077259.P9150646603402740021
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  6 + SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004695 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A077259.P9150646603402740021

namespace A077259

/-- `A004695(record[6+T(n-1,k-1)])` -/
def P9150646603402740021.Spec : Prop :=
  ∀ n, P9150646603402740021.a n = A077259 n

end A077259

/-! ## A077259.P4787601045609394412

`A173673(comp[∪[2*n, 3*n]]+record[(n+1)²%6+n])`
-/

namespace A077259.P4787601045609394412
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = x) n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2 % 6 + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173673 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + f4 (SequenceMachineLib.nth (fun j => ∀ l < j, f4 l < f4 j) n))

end

end A077259.P4787601045609394412

namespace A077259

/-- `A173673(comp[∪[2*n, 3*n]]+record[(n+1)²%6+n])` -/
def P4787601045609394412.Spec : Prop :=
  ∀ n, P4787601045609394412.a n = A077259 n

end A077259

/-! ## A077259.P13413861529037418324

`∑[A059973(A014601(n))]`
-/

namespace A077259.P13413861529037418324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059973 (A014601 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077259.P13413861529037418324

namespace A077259

/-- `∑[A059973(A014601(n))]` -/
def P13413861529037418324.Spec : Prop :=
  ∀ n, P13413861529037418324.a n = A077259 n

end A077259

/-! ## A077259.P16338387457361423675

`record[A004695(A051724(n))]`
-/

namespace A077259.P16338387457361423675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004695 (A051724 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077259.P16338387457361423675

namespace A077259

/-- `record[A004695(A051724(n))]` -/
def P16338387457361423675.Spec : Prop :=
  ∀ n, P16338387457361423675.a n = A077259 n

end A077259

/-! ## A077259.P14525988120200994763

`A105073(A267528(n+1))`
-/

namespace A077259.P14525988120200994763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105073 (A267528 (n + 1)).toNat

end

end A077259.P14525988120200994763

namespace A077259

/-- `A105073(A267528(n+1))` -/
def P14525988120200994763.Spec : Prop :=
  ∀ n, P14525988120200994763.a n = A077259 n

end A077259

/-! ## A077259.P845149674210324682

`A087953(A007494(n))-1`
-/

namespace A077259.P845149674210324682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087953 (A007494 n).toNat - 1

end

end A077259.P845149674210324682

namespace A077259

/-- `A087953(A007494(n))-1` -/
def P845149674210324682.Spec : Prop :=
  ∀ n, P845149674210324682.a n = A077259 n

end A077259

/-! ## A077259.P8981621954884749638

`A173434(A038179(n+2))`
-/

namespace A077259.P8981621954884749638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173434 (A038179 (n + 2)).toNat

end

end A077259.P8981621954884749638

namespace A077259

/-- `A173434(A038179(n+2))` -/
def P8981621954884749638.Spec : Prop :=
  ∀ n, P8981621954884749638.a n = A077259 n

end A077259

/-! ## A077259.P3982660118244588594

`A293014(A047241(n+2))`
-/

namespace A077259.P3982660118244588594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293014 (A047241 (n + 2)).toNat

end

end A077259.P3982660118244588594

namespace A077259

/-- `A293014(A047241(n+2))` -/
def P3982660118244588594.Spec : Prop :=
  ∀ n, P3982660118244588594.a n = A077259 n

end A077259

/-! ## A077259.P15878792273420943520

`A201864(or(1, A016777(n)))`
-/

namespace A077259.P15878792273420943520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201864 (Int.lor 1 (A016777 n)).toNat

end

end A077259.P15878792273420943520

namespace A077259

/-- `A201864(or(1, A016777(n)))` -/
def P15878792273420943520.Spec : Prop :=
  ∀ n, P15878792273420943520.a n = A077259 n

end A077259

/-! ## A077259.P6614660118782137782

`A107857(A042948(n+1))-1`
-/

namespace A077259.P6614660118782137782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107857 (A042948 (n + 1)).toNat - 1

end

end A077259.P6614660118782137782

namespace A077259

/-- `A107857(A042948(n+1))-1` -/
def P6614660118782137782.Spec : Prop :=
  ∀ n, P6614660118782137782.a n = A077259 n

end A077259

/-! ## A077259.P17905178195576856412

`(A190949(n+1)-1)/2`
-/

namespace A077259.P17905178195576856412
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A190949 (n + 1) - 1 : ℚ) / 2

end

end A077259.P17905178195576856412

namespace A077259

/-- `(A190949(n+1)-1)/2` -/
def P17905178195576856412.Spec : Prop :=
  ∀ n, P17905178195576856412.a n = (A077259 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17905178195576856412.correct : P17905178195576856412.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077259] [A077259.P17905178195576856412.a, A077259.P8574207951338613798.a] [A190949, A190949.P12045969265448107205.a]

end A077259

/-! ## A077259.P15154548606058622595

`A001076(n+1)-A254627(n+1)`
-/

namespace A077259.P15154548606058622595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001076 (n + 1) - A254627 (n + 1)

end

end A077259.P15154548606058622595

namespace A077259

/-- `A001076(n+1)-A254627(n+1)` -/
def P15154548606058622595.Spec : Prop :=
  ∀ n, P15154548606058622595.a n = A077259 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15154548606058622595.correct : P15154548606058622595.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077259] [A077259.P15154548606058622595.a, A077259.P8574207951338613798.a] [A001076, A001076.P17701824972558233071.a, A254627, A254627.P5724307862739867690.a]

end A077259

/-! ## A077259.P11489218696413310053

`A190949(n+1)%A351354(n+1)`
-/

namespace A077259.P11489218696413310053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A190949 (n + 1)) (A351354 (n + 1))

end

end A077259.P11489218696413310053

namespace A077259

/-- `A190949(n+1)%A351354(n+1)` -/
def P11489218696413310053.Spec : Prop :=
  ∀ n, P11489218696413310053.a n = A077259 n

end A077259

/-! ## A077259.P7569964314579151026

`A110526(n+1)+A110526(n)-A254627(n+1)`
-/

namespace A077259.P7569964314579151026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110526 (n + 1) + A110526 n - A254627 (n + 1)

end

end A077259.P7569964314579151026

namespace A077259

/-- `A110526(n+1)+A110526(n)-A254627(n+1)` -/
def P7569964314579151026.Spec : Prop :=
  ∀ n, P7569964314579151026.a n = A077259 n

end A077259

/-! ## A077259.P17825996867252166638

`A110679(n+1)-(A294262(n+1)+A254627(n+1))`
-/

namespace A077259.P17825996867252166638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110679 (n + 1) - (A294262 (n + 1) + A254627 (n + 1))

end

end A077259.P17825996867252166638

namespace A077259

/-- `A110679(n+1)-(A294262(n+1)+A254627(n+1))` -/
def P17825996867252166638.Spec : Prop :=
  ∀ n, P17825996867252166638.a n = A077259 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P17825996867252166638.correct : P17825996867252166638.Spec := by
  sequence_tactic Tactics.window7_closers_references [A077259] [A077259.P17825996867252166638.a, A077259.P8574207951338613798.a] [A110679, A110679.P9204336717483909715.a, A254627, A254627.P5724307862739867690.a, A294262, A294262.P14315579496599862431.a]

end A077259

/-!
# A077260: Triangular numbers that are 1/5 of a triangular number.

The programs for A077260, the canonical program `A077260.P3093648028681539307` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077260 has offset 0).

The definition of A077260 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077260.P4613822564678847593

`ogf((3x+18x^2+3x^3)/(1-x-322x^2+322x^3+x^4-x^5))`
-/

namespace A077260.P4613822564678847593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 18, 3] [1, -1, -322, 322, 1, -1] n

end

end A077260.P4613822564678847593

namespace A077260

/-- `ogf((3x+18x^2+3x^3)/(1-x-322x^2+322x^3+x^4-x^5))` -/
def P4613822564678847593.Spec : Prop :=
  ∀ n, P4613822564678847593.a n = A077260 n

/-- Found by the tactic `generating_function`. -/
theorem P4613822564678847593.correct : P4613822564678847593.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077260, Nat.add_sub_cancel, A077260.P4613822564678847593.a, A077260.P3093648028681539307.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A077260

/-! ## A077260.P3093648028681539307

`322*a(n-2)-a(n-4)+24` with `a(0)=0, a(1)=3, a(2)=21, a(3)=990`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077260

/-- `322*a(n-2)-a(n-4)+24` -/
def P3093648028681539307.Spec : Prop :=
  ∀ n, P3093648028681539307.a n = A077260 n

theorem P3093648028681539307.correct : P3093648028681539307.Spec := by
  intro n
  simp only [A077260]

end A077260

/-! ## A077260.P8137736703855245386

`A077261(n)/5`
-/

namespace A077260.P8137736703855245386
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077261 n : ℚ) / 5

end

end A077260.P8137736703855245386

namespace A077260

/-- `A077261(n)/5` -/
def P8137736703855245386.Spec : Prop :=
  ∀ n, P8137736703855245386.a n = (A077260 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8137736703855245386.correct : P8137736703855245386.Spec := by
  intro n
  simp only [A077260, Nat.add_sub_cancel, A077260.P8137736703855245386.a, A077260.P3093648028681539307.a, A077261, A077261.P5826533451288904176.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A077260

/-! ## A077260.P3159987355299169212

`(A000045(A007310(n+1))²-1)/8`
-/

namespace A077260.P3159987355299169212
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (A007310 (n + 1)).toNat ^ 2 - 1 : ℚ) / 8

end

end A077260.P3159987355299169212

namespace A077260

/-- `(A000045(A007310(n+1))²-1)/8` -/
def P3159987355299169212.Spec : Prop :=
  ∀ n, P3159987355299169212.a n = (A077260 n : ℚ)

end A077260

/-! ## A077260.P7864991934790984286

`∑[lcm(3, A049660(n))]`
-/

namespace A077260.P7864991934790984286
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 3 (A049660 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077260.P7864991934790984286

namespace A077260

/-- `∑[lcm(3, A049660(n))]` -/
def P7864991934790984286.Spec : Prop :=
  ∀ n, (P7864991934790984286.a n : ℤ) = A077260 n

end A077260

/-! ## A077260.P4911418915058830347

`A225785(n+1)/4`
-/

namespace A077260.P4911418915058830347
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A225785 (n + 1) : ℚ) / 4

end

end A077260.P4911418915058830347

namespace A077260

/-- `A225785(n+1)/4` -/
def P4911418915058830347.Spec : Prop :=
  ∀ n, P4911418915058830347.a n = (A077260 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4911418915058830347.correct : P4911418915058830347.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077260] [A077260.P4911418915058830347.a, A077260.P3093648028681539307.a] [A225785, A225785.P7873682458069275316.a]

end A077260

/-! ## A077260.P6097296481374038952

`C(A077259(n)+1, 2)`
-/

namespace A077260.P6097296481374038952
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A077259 n + 1).toNat 2

end

end A077260.P6097296481374038952

namespace A077260

/-- `C(A077259(n)+1, 2)` -/
def P6097296481374038952.Spec : Prop :=
  ∀ n, (P6097296481374038952.a n : ℤ) = A077260 n

end A077260

/-! ## A077260.P2224477843676642754

`C(A351354(n+1), 2)`
-/

namespace A077260.P2224477843676642754
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A351354 (n + 1)).toNat 2

end

end A077260.P2224477843676642754

namespace A077260

/-- `C(A351354(n+1), 2)` -/
def P2224477843676642754.Spec : Prop :=
  ∀ n, (P2224477843676642754.a n : ℤ) = A077260 n

end A077260

/-! ## A077260.P4555574425605451564

`C(floor(A094967(3*n+1)/2)+1, 2)`
-/

namespace A077260.P4555574425605451564
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (⌊(A094967 (3 * n + 1) : ℚ) / 2⌋ + 1).toNat 2

end

end A077260.P4555574425605451564

namespace A077260

/-- `C(floor(A094967(3*n+1)/2)+1, 2)` -/
def P4555574425605451564.Spec : Prop :=
  ∀ n, (P4555574425605451564.a n : ℤ) = A077260 n

end A077260

/-! ## A077260.P7981252432381562921

`A077261(n)-A225785(n+1)`
-/

namespace A077260.P7981252432381562921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077261 n - A225785 (n + 1)

end

end A077260.P7981252432381562921

namespace A077260

/-- `A077261(n)-A225785(n+1)` -/
def P7981252432381562921.Spec : Prop :=
  ∀ n, P7981252432381562921.a n = A077260 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7981252432381562921.correct : P7981252432381562921.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077260] [A077260.P7981252432381562921.a, A077260.P3093648028681539307.a] [A077261, A077261.P5826533451288904176.a, A225785, A225785.P7873682458069275316.a]

end A077260

/-!
# A077261: Triangular numbers that are 5 times another triangular number.

The programs for A077261, the canonical program `A077261.P5826533451288904176` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077261 has offset 0).

The definition of A077261 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077261.P7654180834333455374

`ogf((15x+90x^2+15x^3)/(1-x-322x^2+322x^3+x^4-x^5))`
-/

namespace A077261.P7654180834333455374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 15, 90, 15] [1, -1, -322, 322, 1, -1] n

end

end A077261.P7654180834333455374

namespace A077261

/-- `ogf((15x+90x^2+15x^3)/(1-x-322x^2+322x^3+x^4-x^5))` -/
def P7654180834333455374.Spec : Prop :=
  ∀ n, P7654180834333455374.a n = A077261 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7654180834333455374.correct : P7654180834333455374.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077261] [A077261.P7654180834333455374.a, A077261.P5826533451288904176.a] [A077260, A077260.P3093648028681539307.a]

end A077261

/-! ## A077261.P5826533451288904176

`5*A077260(n)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A077261

/-- `5*A077260(n)` -/
def P5826533451288904176.Spec : Prop :=
  ∀ n, P5826533451288904176.a n = A077261 n

theorem P5826533451288904176.correct : P5826533451288904176.Spec := by
  intro n
  simp only [A077261]

end A077261

/-! ## A077261.P12979213160439845963

`∑[lcm(3, 5*A049660(n))]`
-/

namespace A077261.P12979213160439845963
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 3 (5 * A049660 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077261.P12979213160439845963

namespace A077261

/-- `∑[lcm(3, 5*A049660(n))]` -/
def P12979213160439845963.Spec : Prop :=
  ∀ n, (P12979213160439845963.a n : ℤ) = A077261 n

end A077261

/-! ## A077261.P16225052629702640899

`5/4*A225785(n+1)`
-/

namespace A077261.P16225052629702640899
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 : ℚ) / 4 * (A225785 (n + 1) : ℚ)

end

end A077261.P16225052629702640899

namespace A077261

/-- `5/4*A225785(n+1)` -/
def P16225052629702640899.Spec : Prop :=
  ∀ n, P16225052629702640899.a n = (A077261 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16225052629702640899.correct : P16225052629702640899.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077261] [A077261.P16225052629702640899.a, A077261.P5826533451288904176.a] [A077260, A077260.P3093648028681539307.a, A225785, A225785.P7873682458069275316.a]

end A077261

/-! ## A077261.P6175340100396605357

`A225785(n+1)+A077260(n)`
-/

namespace A077261.P6175340100396605357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225785 (n + 1) + A077260 n

end

end A077261.P6175340100396605357

namespace A077261

/-- `A225785(n+1)+A077260(n)` -/
def P6175340100396605357.Spec : Prop :=
  ∀ n, P6175340100396605357.a n = A077261 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6175340100396605357.correct : P6175340100396605357.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077261] [A077261.P6175340100396605357.a, A077261.P5826533451288904176.a] [A077260, A077260.P3093648028681539307.a, A225785, A225785.P7873682458069275316.a]

end A077261

/-! ## A077261.P16528268157174400858

`C(1+A077262(n), 2)`
-/

namespace A077261.P16528268157174400858
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + A077262 n).toNat 2

end

end A077261.P16528268157174400858

namespace A077261

/-- `C(1+A077262(n), 2)` -/
def P16528268157174400858.Spec : Prop :=
  ∀ n, (P16528268157174400858.a n : ℤ) = A077261 n

end A077261

/-!
# A077262: Second member of the Diophantine pair (m,k) that satisfies 5*(m^2 + m) = k^2 + k; a(n) = k.

The programs for A077262, the canonical program `A077262.P10910696547349677381` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077262 has offset 0).

The definition of A077262 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077262.P12618081350056251466

`ogf((5x+9x^2-5x^3-x^4)/(1-x-18x^2+18x^3+x^4-x^5))`
-/

namespace A077262.P12618081350056251466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5, 9, -5, -1] [1, -1, -18, 18, 1, -1] n

end

end A077262.P12618081350056251466

namespace A077262

/-- `ogf((5x+9x^2-5x^3-x^4)/(1-x-18x^2+18x^3+x^4-x^5))` -/
def P12618081350056251466.Spec : Prop :=
  ∀ n, P12618081350056251466.a n = A077262 n

/-- Found by the tactic `generating_function`. -/
theorem P12618081350056251466.correct : P12618081350056251466.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077262, Nat.add_sub_cancel, A077262.P12618081350056251466.a, A077262.P10910696547349677381.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A077262

/-! ## A077262.P10910696547349677381

`18*a(n-2)-a(n-4)+8` with `a(0)=0, a(1)=5, a(2)=14, a(3)=99`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077262

/-- `18*a(n-2)-a(n-4)+8` -/
def P10910696547349677381.Spec : Prop :=
  ∀ n, P10910696547349677381.a n = A077262 n

theorem P10910696547349677381.correct : P10910696547349677381.Spec := by
  intro n
  simp only [A077262]

end A077262

/-! ## A077262.P5417472705043021761

`(sqrt(5*A000045(A007310(n+1))²-4)-1)/2`
-/

namespace A077262.P5417472705043021761
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Real.sqrt (5 * A000045 (A007310 (n + 1)).toNat ^ 2 - 4 : ℝ) - 1) / 2

end

end A077262.P5417472705043021761

namespace A077262

/-- `(sqrt(5*A000045(A007310(n+1))²-4)-1)/2` -/
def P5417472705043021761.Spec : Prop :=
  ∀ n, P5417472705043021761.a n = (A077262 n : ℝ)

end A077262

/-! ## A077262.P3911062711852265472

`A072130(∑[n%2+1])`
-/

namespace A077262.P3911062711852265472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072130 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A077262.P3911062711852265472

namespace A077262

/-- `A072130(∑[n%2+1])` -/
def P3911062711852265472.Spec : Prop :=
  ∀ n, P3911062711852265472.a n = A077262 n

end A077262

/-! ## A077262.P15890188301142225949

`A245968(or(1, 3*n+1))`
-/

namespace A077262.P15890188301142225949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245968 (Nat.lor 1 (3 * n + 1))

end

end A077262.P15890188301142225949

namespace A077262

/-- `A245968(or(1, 3*n+1))` -/
def P15890188301142225949.Spec : Prop :=
  ∀ n, P15890188301142225949.a n = A077262 n

end A077262

/-! ## A077262.P6118162071941302615

`A100886(A047233(n+1))`
-/

namespace A077262.P6118162071941302615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100886 (A047233 (n + 1)).toNat

end

end A077262.P6118162071941302615

namespace A077262

/-- `A100886(A047233(n+1))` -/
def P6118162071941302615.Spec : Prop :=
  ∀ n, P6118162071941302615.a n = A077262 n

end A077262

/-! ## A077262.P11546213590239950131

`A199935(A038179(n+2))`
-/

namespace A077262.P11546213590239950131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199935 (A038179 (n + 2)).toNat

end

end A077262.P11546213590239950131

namespace A077262

/-- `A199935(A038179(n+2))` -/
def P11546213590239950131.Spec : Prop :=
  ∀ n, P11546213590239950131.a n = A077262 n

end A077262

/-! ## A077262.P12669614859772422259

`∩[A072130(n+1), A108014(n)]`
-/

namespace A077262.P12669614859772422259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072130 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108014 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A077262.P12669614859772422259

namespace A077262

/-- `∩[A072130(n+1), A108014(n)]` -/
def P12669614859772422259.Spec : Prop :=
  ∀ n, (P12669614859772422259.a n : ℤ) = A077262 n

end A077262

/-! ## A077262.P15740246355974608829

`A082651(n+1)-A254627(n+1)`
-/

namespace A077262.P15740246355974608829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082651 (n + 1) - A254627 (n + 1)

end

end A077262.P15740246355974608829

namespace A077262

/-- `A082651(n+1)-A254627(n+1)` -/
def P15740246355974608829.Spec : Prop :=
  ∀ n, P15740246355974608829.a n = A077262 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15740246355974608829.correct : P15740246355974608829.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077262] [A077262.P15740246355974608829.a, A077262.P10910696547349677381.a] [A082651, A082651.P16882479976358102235.a, A254627, A254627.P5724307862739867690.a]

end A077262

/-! ## A077262.P3482746136773160723

`record[A087204(2*n+1)*A100886(2*n)]`
-/

namespace A077262.P3482746136773160723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087204 (2 * n + 1) * A100886 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077262.P3482746136773160723

namespace A077262

/-- `record[A087204(2*n+1)*A100886(2*n)]` -/
def P3482746136773160723.Spec : Prop :=
  ∀ n, P3482746136773160723.a n = A077262 n

end A077262

/-! ## A077262.P17581210451860777647

`(A351353(n+1)-1)/2`
-/

namespace A077262.P17581210451860777647
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A351353 (n + 1) - 1 : ℚ) / 2

end

end A077262.P17581210451860777647

namespace A077262

/-- `(A351353(n+1)-1)/2` -/
def P17581210451860777647.Spec : Prop :=
  ∀ n, P17581210451860777647.a n = (A077262 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17581210451860777647.correct : P17581210451860777647.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077262] [A077262.P17581210451860777647.a, A077262.P10910696547349677381.a] [A351353, A351353.P13445924526858251388.a]

end A077262

/-! ## A077262.P10610622353339872604

`floor(A000032(and(1, n)+3*n+1)/2)`
-/

namespace A077262.P10610622353339872604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000032 (Nat.land 1 n + 3 * n + 1) : ℚ) / 2⌋

end

end A077262.P10610622353339872604

namespace A077262

/-- `floor(A000032(and(1, n)+3*n+1)/2)` -/
def P10610622353339872604.Spec : Prop :=
  ∀ n, P10610622353339872604.a n = A077262 n

end A077262

/-!
# A077263: Number of (undirected) cycles in the n-th order antiprism graph.

The programs for A077263, the canonical program `A077263.P10774156248912093146` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077263 has offset 3).

The definition of A077263 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077263.P10774156248912093146

`ogf((63-199x+142x^2-54x^3+35x^4-19x^5)/(1-6x+11x^2-8x^3+3x^4-2x^5+x^6))`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077263

/-- `ogf((63-199x+142x^2-54x^3+35x^4-19x^5)/(1-6x+11x^2-8x^3+3x^4-2x^5+x^6))` -/
def P10774156248912093146.Spec : Prop :=
  ∀ n, P10774156248912093146.a n = A077263 (n + 3)

theorem P10774156248912093146.correct : P10774156248912093146.Spec := by
  intro n
  simp only [A077263, Nat.add_sub_cancel]

end A077263

/-!
# A077264: Table of arithmetic sequences, by antidiagonals.

The programs for A077264, the canonical program `A077264.P6236070585917362571` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077264 has offset 0).

The definition of A077264 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A077264.P13041618710340623341

`A125585(1+n)-1`
-/

namespace A077264.P13041618710340623341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125585 (1 + n) - 1

end

end A077264.P13041618710340623341

namespace A077264

/-- `A125585(1+n)-1` -/
def P13041618710340623341.Spec : Prop :=
  ∀ n, P13041618710340623341.a n = A077264 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13041618710340623341.correct : P13041618710340623341.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077264] [A077264.P13041618710340623341.a, A077264.P6236070585917362571.a] [A002024, A002024.P11700297927830783882.a, A002262, A002262.P17823619022233514403.a, A125585, A125585.P572809714441068377.a]

end A077264

/-! ## A077264.P5041205837854158129

`A279119(2*A125585(1+n))`
-/

namespace A077264.P5041205837854158129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279119 (2 * A125585 (1 + n)).toNat

end

end A077264.P5041205837854158129

namespace A077264

/-- `A279119(2*A125585(1+n))` -/
def P5041205837854158129.Spec : Prop :=
  ∀ n, P5041205837854158129.a n = A077264 n

end A077264

/-! ## A077264.P205945580227317399

`(A125585(n+1)+n)%A000027(n+1)`
-/

namespace A077264.P205945580227317399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A125585 (n + 1) + (n : ℤ)) (A000027 (n + 1))

end

end A077264.P205945580227317399

namespace A077264

/-- `(A125585(n+1)+n)%A000027(n+1)` -/
def P205945580227317399.Spec : Prop :=
  ∀ n, P205945580227317399.a n = A077264 n

end A077264

/-! ## A077264.P6236070585917362571

`A002024(row(n)-col(n)+1)*col(n)+A002262(row(n)-col(n))`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A077264

/-- `A002024(row(n)-col(n)+1)*col(n)+A002262(row(n)-col(n))` -/
def P6236070585917362571.Spec : Prop :=
  ∀ n, P6236070585917362571.a n = A077264 n

theorem P6236070585917362571.correct : P6236070585917362571.Spec := by
  intro n
  simp only [A077264]

end A077264

/-! ## A077264.P2606459593440380167

`(A125585(n+1)+A026231(n+1))%A026232(n+1)`
-/

namespace A077264.P2606459593440380167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A125585 (n + 1) + A026231 (n + 1)) (A026232 (n + 1))

end

end A077264.P2606459593440380167

namespace A077264

/-- `(A125585(n+1)+A026231(n+1))%A026232(n+1)` -/
def P2606459593440380167.Spec : Prop :=
  ∀ n, P2606459593440380167.a n = A077264 n

end A077264

/-! ## A077264.P14842745267277728681

`A182630(row(n)*(row(n)+3)/2-col(n))`
-/

namespace A077264.P14842745267277728681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182630 (SequenceMachineLib.roundAway ((SequenceMachineLib.triRow n * (SequenceMachineLib.triRow n + 3) : ℚ) / 2 - (SequenceMachineLib.triCol n : ℚ))).toNat

end

end A077264.P14842745267277728681

namespace A077264

/-- `A182630(row(n)*(row(n)+3)/2-col(n))` -/
def P14842745267277728681.Spec : Prop :=
  ∀ n, P14842745267277728681.a n = A077264 n

end A077264

/-!
# A077265: Number of cycles in the n-th order prism graph.

The programs for A077265, the canonical program `A077265.P7835826173415066412` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077265 has offset 3).

The definition of A077265 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077265.P7835826173415066412

`2^(n+3)+(n+3)*(n+2)`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077265

/-- `2^(n+3)+(n+3)*(n+2)` -/
def P7835826173415066412.Spec : Prop :=
  ∀ n, (P7835826173415066412.a n : ℤ) = A077265 (n + 3)

theorem P7835826173415066412.correct : P7835826173415066412.Spec := by
  intro n
  simp only [A077265, Nat.add_sub_cancel]

end A077265

/-! ## A077265.P17240054061733934774

`2*A132109(n+2)`
-/

namespace A077265.P17240054061733934774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A132109 (n + 2)

end

end A077265.P17240054061733934774

namespace A077265

/-- `2*A132109(n+2)` -/
def P17240054061733934774.Spec : Prop :=
  ∀ n, P17240054061733934774.a n = A077265 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17240054061733934774.correct : P17240054061733934774.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077265] [A077265.P17240054061733934774.a, A077265.P7835826173415066412.a] [A132109, A132109.P4054364315135370130.a]

end A077265

/-! ## A077265.P7208543194806789247

`ogf((14-42x+38x^2-12x^3)/(1-5x+9x^2-7x^3+2x^4))`
-/

namespace A077265.P7208543194806789247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [14, -42, 38, -12] [1, -5, 9, -7, 2] n

end

end A077265.P7208543194806789247

namespace A077265

/-- `ogf((14-42x+38x^2-12x^3)/(1-5x+9x^2-7x^3+2x^4))` -/
def P7208543194806789247.Spec : Prop :=
  ∀ n, P7208543194806789247.a n = A077265 (n + 3)

/-- Found by the tactic `generating_function`. -/
theorem P7208543194806789247.correct : P7208543194806789247.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077265, Nat.add_sub_cancel, A077265.P7208543194806789247.a, A077265.P7835826173415066412.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A077265

/-! ## A077265.P637881808135468475

`5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` with `a(0)=14, a(1)=28, a(2)=52, a(3)=94`
-/

namespace A077265.P637881808135468475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [14, 28, 52, 94] fun n a =>
  5 * a (n - 1) - 9 * a (n - 2) + 7 * a (n - 3) - 2 * a (n - 4)

end

end A077265.P637881808135468475

namespace A077265

/-- `5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` -/
def P637881808135468475.Spec : Prop :=
  ∀ n, P637881808135468475.a n = A077265 (n + 3)

/-- Found by the tactic `recursion_induction`. -/
theorem P637881808135468475.correct : P637881808135468475.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A077265, Nat.add_sub_cancel, A077265.P637881808135468475.a, A077265.P7835826173415066412.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A077265, Nat.add_sub_cancel, A077265.P637881808135468475.a, A077265.P7835826173415066412.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A077265

/-! ## A077265.P8676867925296241567

`∑[2*(a(n-1)-n)]+6` with `a(0)=8`
-/

namespace A077265.P8676867925296241567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [8] fun n f1 =>
  2 * (f1 (n - 1) - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 6

end

end A077265.P8676867925296241567

namespace A077265

/-- `∑[2*(a(n-1)-n)]+6` -/
def P8676867925296241567.Spec : Prop :=
  ∀ n, P8676867925296241567.a n = A077265 (n + 3)

/-- Found by the tactic `keepers_merged`. -/
theorem P8676867925296241567.correct : P8676867925296241567.Spec := by
  sequence_tactic Tactics.keepers_merged [A077265] [A077265.P8676867925296241567.f1, A077265.P8676867925296241567.a, A077265.P7835826173415066412.a] []

end A077265

/-! ## A077265.P11413836394900553586

`2*(a(n-1)-(∑[n]-1))` with `a(0)=14`
-/

namespace A077265.P11413836394900553586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [14] fun n a =>
  2 * (a (n - 1) - (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1))

end

end A077265.P11413836394900553586

namespace A077265

/-- `2*(a(n-1)-(∑[n]-1))` -/
def P11413836394900553586.Spec : Prop :=
  ∀ n, P11413836394900553586.a n = A077265 (n + 3)

/-- Found by the tactic `keepers_merged`. -/
theorem P11413836394900553586.correct : P11413836394900553586.Spec := by
  sequence_tactic Tactics.keepers_merged [A077265] [A077265.P11413836394900553586.f1, A077265.P11413836394900553586.a, A077265.P7835826173415066412.a] []

end A077265

/-! ## A077265.P7615803871716393426

`or(2^(n+3), lcm(n+2, n+3))`
-/

namespace A077265.P7615803871716393426
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (2 ^ (n + 3)) (Nat.lcm (n + 2) (n + 3))

end

end A077265.P7615803871716393426

namespace A077265

/-- `or(2^(n+3), lcm(n+2, n+3))` -/
def P7615803871716393426.Spec : Prop :=
  ∀ n, (P7615803871716393426.a n : ℤ) = A077265 (n + 3)

end A077265

/-! ## A077265.P5019184827161422293

`or((n+2)²+n+2, 2^(n+3))`
-/

namespace A077265.P5019184827161422293
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor ((n + 2) ^ 2 + (n + 2)) (2 ^ (n + 3))

end

end A077265.P5019184827161422293

namespace A077265

/-- `or((n+2)²+n+2, 2^(n+3))` -/
def P5019184827161422293.Spec : Prop :=
  ∀ n, (P5019184827161422293.a n : ℤ) = A077265 (n + 3)

end A077265

/-! ## A077265.P5189452604294836691

`xor((n+2)²+n+2, 2^(n+3))`
-/

namespace A077265.P5189452604294836691
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor ((n + 2) ^ 2 + (n + 2)) (2 ^ (n + 3))

end

end A077265.P5189452604294836691

namespace A077265

/-- `xor((n+2)²+n+2, 2^(n+3))` -/
def P5189452604294836691.Spec : Prop :=
  ∀ n, (P5189452604294836691.a n : ℤ) = A077265 (n + 3)

end A077265

/-! ## A077265.P5421521798979518497

`A290699(n+3)`
-/

namespace A077265.P5421521798979518497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290699 (n + 3)

end

end A077265.P5421521798979518497

namespace A077265

/-- `A290699(n+3)` -/
def P5421521798979518497.Spec : Prop :=
  ∀ n, P5421521798979518497.a n = A077265 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5421521798979518497.correct : P5421521798979518497.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077265] [A077265.P5421521798979518497.a, A077265.P7835826173415066412.a] [A290699, A290699.P1205811742058359656.a]

end A077265

/-! ## A077265.P14497546658189491227

`record[A290699(abs(3-n))]`
-/

namespace A077265.P14497546658189491227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290699 |3 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077265.P14497546658189491227

namespace A077265

/-- `record[A290699(abs(3-n))]` -/
def P14497546658189491227.Spec : Prop :=
  ∀ n, P14497546658189491227.a n = A077265 (n + 3)

end A077265

/-! ## A077265.P5747159600695497684

`2*Δ[A116725(n+3)]`
-/

namespace A077265.P5747159600695497684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116725 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n)

end

end A077265.P5747159600695497684

namespace A077265

/-- `2*Δ[A116725(n+3)]` -/
def P5747159600695497684.Spec : Prop :=
  ∀ n, P5747159600695497684.a n = A077265 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5747159600695497684.correct : P5747159600695497684.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077265] [A077265.P5747159600695497684.f1, A077265.P5747159600695497684.a, A077265.P7835826173415066412.a] [A116725, A116725.P1884352736565672256.a]

end A077265

/-! ## A077265.P3952327501994169815

`2*(A335439(n+3)+1)`
-/

namespace A077265.P3952327501994169815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A335439 (n + 3) + 1)

end

end A077265.P3952327501994169815

namespace A077265

/-- `2*(A335439(n+3)+1)` -/
def P3952327501994169815.Spec : Prop :=
  ∀ n, P3952327501994169815.a n = A077265 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3952327501994169815.correct : P3952327501994169815.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077265] [A077265.P3952327501994169815.a, A077265.P7835826173415066412.a] [A335439, A335439.P4908253676086851328.a]

end A077265

/-! ## A077265.P11362532365869198030

`2*(A116713(n+3)+2)`
-/

namespace A077265.P11362532365869198030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A116713 (n + 3) + 2)

end

end A077265.P11362532365869198030

namespace A077265

/-- `2*(A116713(n+3)+2)` -/
def P11362532365869198030.Spec : Prop :=
  ∀ n, P11362532365869198030.a n = A077265 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11362532365869198030.correct : P11362532365869198030.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077265] [A077265.P11362532365869198030.a, A077265.P7835826173415066412.a] [A116713, A116713.P1068126215312003903.a]

end A077265

/-! ## A077265.P11192915374293726215

`2*(A132925(n+2)+n+3)`
-/

namespace A077265.P11192915374293726215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A132925 (n + 2) + (n + 3 : ℤ))

end

end A077265.P11192915374293726215

namespace A077265

/-- `2*(A132925(n+2)+n+3)` -/
def P11192915374293726215.Spec : Prop :=
  ∀ n, P11192915374293726215.a n = A077265 (n + 3)

/-- Found by the tactic `unfold_references`. -/
theorem P11192915374293726215.correct : P11192915374293726215.Spec := by
  intro n
  simp only [A077265, Nat.add_sub_cancel, A077265.P11192915374293726215.a, A077265.P7835826173415066412.a, A132925, A132925.P9107122607479651301.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A077265

/-!
# A077266: Triangle of number of zeros when n is written in base k (2 <= k <= n).

The programs for A077266, there is no canonical definition to state claims against.
-/

/-! ## A077266.P16944620087831048544

`∑{digits}[A004053(2+n), A000007(#)]`
-/

namespace A077266.P16944620087831048544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004053 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000007 x).sum

end

end A077266.P16944620087831048544

/-! ## A077266.P9239142649434184447

`∑{digits}[A004053(2+n), A010894(#)]`
-/

namespace A077266.P9239142649434184447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004053 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A010894 (x + 21)).sum

end

end A077266.P9239142649434184447

/-! ## A077266.P11590904819695239348

`∑{digits}[A004053(n+2), A015161(#)]`
-/

namespace A077266.P11590904819695239348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004053 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A015161 x).sum

end

end A077266.P11590904819695239348

/-! ## A077266.P9180835954121959328

`∑{digits}[A004053(n+2), A015868(#)]`
-/

namespace A077266.P9180835954121959328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004053 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A015868 x).sum

end

end A077266.P9180835954121959328

/-! ## A077266.P4048292631864111925

`∑{digits}[A004053(n+2), A018895(#)]`
-/

namespace A077266.P4048292631864111925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004053 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A018895 x).sum

end

end A077266.P4048292631864111925

/-! ## A077266.P1755410498642943128

`∑{digits}[A004053(n+2), A112316(#)]`
-/

namespace A077266.P1755410498642943128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004053 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A112316 x).sum

end

end A077266.P1755410498642943128

/-! ## A077266.P15485389639639748326

`∑{digits}[A004053(n+2), A000038(#)/2]`
-/

namespace A077266.P15485389639639748326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004053 (n + 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => (A000038 x : ℚ) / 2).sum

end

end A077266.P15485389639639748326

/-! ## A077266.P79886999386258615

`A060143(∑{digits}[A004053(n+2), A000038(#)])`
-/

namespace A077266.P79886999386258615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004053 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060143 ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000038 x).sum.toNat

end

end A077266.P79886999386258615

/-! ## A077266.P7087828006963849936

`A055641(A004053(n+2))`
-/

namespace A077266.P7087828006963849936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 (A004053 (n + 2)).toNat

end

end A077266.P7087828006963849936

/-!
# A077267: Number of zeros in base-3 expansion of n.

The programs for A077267, the canonical program `A077267.P10656974449840595018` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077267 has offset 0).

The definition of A077267 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077267.P10656974449840595018

`A079978(n)+a(floor(n/3))` with `a(0)=1, a(1)=0, a(2)=0`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A077267

/-- `A079978(n)+a(floor(n/3))` -/
def P10656974449840595018.Spec : Prop :=
  ∀ n, P10656974449840595018.a n = A077267 n

theorem P10656974449840595018.correct : P10656974449840595018.Spec := by
  intro n
  simp only [A077267]

end A077267

/-! ## A077267.P1974019256733612612

`∑{digits}[A007089(n), floor(3/(#+3))]`
-/

namespace A077267.P1974019256733612612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007089 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => ⌊3 / (x + 3 : ℚ)⌋).sum

end

end A077267.P1974019256733612612

namespace A077267

/-- `∑{digits}[A007089(n), floor(3/(#+3))]` -/
def P1974019256733612612.Spec : Prop :=
  ∀ n, P1974019256733612612.a n = A077267 n

end A077267

/-! ## A077267.P7506844305663962353

`A023416(A289831(n))`
-/

namespace A077267.P7506844305663962353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 (A289831 n).toNat

end

end A077267.P7506844305663962353

namespace A077267

/-- `A023416(A289831(n))` -/
def P7506844305663962353.Spec : Prop :=
  ∀ n, P7506844305663962353.a n = A077267 n

end A077267

/-! ## A077267.P3596458783782756023

`A134023(abs(A117966(n)))`
-/

namespace A077267.P3596458783782756023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134023 |A117966 n|.toNat

end

end A077267.P3596458783782756023

namespace A077267

/-- `A134023(abs(A117966(n)))` -/
def P3596458783782756023.Spec : Prop :=
  ∀ n, P3596458783782756023.a n = A077267 n

end A077267

/-! ## A077267.P8547779258470028770

`A081604(n)-A160384(n)`
-/

namespace A077267.P8547779258470028770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081604 n - A160384 n

end

end A077267.P8547779258470028770

namespace A077267

/-- `A081604(n)-A160384(n)` -/
def P8547779258470028770.Spec : Prop :=
  ∀ n, P8547779258470028770.a n = A077267 n

end A077267

/-! ## A077267.P14933478128827493753

`A081604(n)+A081603(n)-A053735(n)`
-/

namespace A077267.P14933478128827493753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081604 n + A081603 n - A053735 n

end

end A077267.P14933478128827493753

namespace A077267

/-- `A081604(n)+A081603(n)-A053735(n)` -/
def P14933478128827493753.Spec : Prop :=
  ∀ n, P14933478128827493753.a n = A077267 n

end A077267

/-! ## A077267.P7186002576977959068

`A081604(n)-(A081603(n)+A062756(n))`
-/

namespace A077267.P7186002576977959068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081604 n - (A081603 n + A062756 n)

end

end A077267.P7186002576977959068

namespace A077267

/-- `A081604(n)-(A081603(n)+A062756(n))` -/
def P7186002576977959068.Spec : Prop :=
  ∀ n, P7186002576977959068.a n = A077267 n

end A077267

/-! ## A077267.P8341571960802454397

`A081603(A171960(n))`
-/

namespace A077267.P8341571960802454397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081603 (A171960 n).toNat

end

end A077267.P8341571960802454397

namespace A077267

/-- `A081603(A171960(n))` -/
def P8341571960802454397.Spec : Prop :=
  ∀ n, P8341571960802454397.a n = A077267 n

end A077267

/-! ## A077267.P477439602519393890

`A062756(A256293(n))`
-/

namespace A077267.P477439602519393890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062756 (A256293 n).toNat

end

end A077267.P477439602519393890

namespace A077267

/-- `A062756(A256293(n))` -/
def P477439602519393890.Spec : Prop :=
  ∀ n, P477439602519393890.a n = A077267 n

end A077267

/-! ## A077267.P4714721220546728177

`A134023(A374363(n))`
-/

namespace A077267.P4714721220546728177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134023 (A374363 n).toNat

end

end A077267.P4714721220546728177

namespace A077267

/-- `A134023(A374363(n))` -/
def P4714721220546728177.Spec : Prop :=
  ∀ n, P4714721220546728177.a n = A077267 n

end A077267

/-! ## A077267.P8375330211756097541

`A064532(A344892(n))`
-/

namespace A077267.P8375330211756097541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064532 (A344892 n).toNat

end

end A077267.P8375330211756097541

namespace A077267

/-- `A064532(A344892(n))` -/
def P8375330211756097541.Spec : Prop :=
  ∀ n, P8375330211756097541.a n = A077267 n

end A077267

/-!
# A077268: Number of bases in which n requires at least one zero to be written.

The programs for A077268, there is no canonical definition to state claims against.
-/

/-! ## A077268.P18156964748311943515

`∑{e}[lcm(A070879(n), A126646(n)), #]`
-/

namespace A077268.P18156964748311943515
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A070879 n) (A126646 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A077268.P18156964748311943515

/-! ## A077268.P15618600174374223372

`∑{e}[lcm(A286521(n), A288003(n+1)), #]`
-/

namespace A077268.P15618600174374223372
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A286521 n) (A288003 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A077268.P15618600174374223372

/-! ## A077268.P18147610824873654008

`A001222(A070879(n)*A286521(n))`
-/

namespace A077268.P18147610824873654008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A070879 n * A286521 n).toNat

end

end A077268.P18147610824873654008

/-! ## A077268.P14739427198639242603

`A001221(A078008(n+3)-A130196(n))`
-/

namespace A077268.P14739427198639242603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A078008 (n + 3) - A130196 n).toNat

end

end A077268.P14739427198639242603

/-! ## A077268.P17410897690012558091

`A087175(A287509(n))`
-/

namespace A077268.P17410897690012558091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087175 (A287509 n).toNat

end

end A077268.P17410897690012558091

/-!
# A077269: Number of connected squarefree graphs on n nodes.

The programs for A077269, there is no canonical definition to state claims against.
-/

/-! ## A077269.P10146906366246188716

`A300756(∑[1+n]+1)`
-/

namespace A077269.P10146906366246188716
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300756 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A077269.P10146906366246188716

/-! ## A077269.P14226185460760146084

`record[A300756(n+1)]^floor(atan(n))`
-/

namespace A077269.P14226185460760146084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300756 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) ^ (⌊Real.arctan (n : ℝ)⌋ : ℤ)

end

end A077269.P14226185460760146084

/-! ## A077269.P2337154844231571765

`A000007(n)+record[A300756(n+1)]`
-/

namespace A077269.P2337154844231571765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300756 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077269.P2337154844231571765

/-! ## A077269.P6065751238611559557

`A058348(n)+record[A300756(n+1)]`
-/

namespace A077269.P6065751238611559557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300756 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058348 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077269.P6065751238611559557

/-! ## A077269.P10959118264274305158

`A001349(n+1)-A243243(n+1)`
-/

namespace A077269.P10959118264274305158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001349 (n + 1) - A243243 (n + 1)

end

end A077269.P10959118264274305158

/-!
# A077272: a(n) = Sum_{d|n} d^2*2^(d-1)*(n/d-1) for n > 0.

The programs for A077272, the canonical program `A077272.P14312882124461953282` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077272 has offset 0).

The definition of A077272 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077272.P14312882124461953282

`∑{d}[n, #²*2^(#-1)*(n/#-1)]`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077272

/-- `∑{d}[n, #²*2^(#-1)*(n/#-1)]` -/
def P14312882124461953282.Spec : Prop :=
  ∀ n, P14312882124461953282.a n = (A077272 n : ℚ)

end A077272

/-!
# A077273: Ordered differences without repetitions between two successive powers of a prime but not a prime (A025475).

The programs for A077273, there is no canonical definition to state claims against.
-/

/-! ## A077273.P16034822325621457008

`lt[0, char[A053707(n+1)]]`
-/

namespace A077273.P16034822325621457008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053707 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A077273.P16034822325621457008

/-! ## A077273.P4740037693800747543

`eq[1, char[Δ[A025475(n+1)]]]`
-/

namespace A077273.P4740037693800747543
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025475 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f4 (n + 1) - f4 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A077273.P4740037693800747543

/-! ## A077273.P16225166303558653139

`eq[1, char[Δ[A246547(n+1)]]]`
-/

namespace A077273.P16225166303558653139
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246547 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f4 (n + 1) - f4 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A077273.P16225166303558653139

/-! ## A077273.P17673271949502234256

`eq[1, char[Δ[A249435(n+1)]]]`
-/

namespace A077273.P17673271949502234256
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249435 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f4 (n + 1) - f4 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A077273.P17673271949502234256

/-! ## A077273.P15932899125368111987

`eq[1, char[A246547(n+1)-A025475(n+1)]]`
-/

namespace A077273.P15932899125368111987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246547 (n + 1) - A025475 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A077273.P15932899125368111987

/-! ## A077273.P18339022127094172480

`eq[1, char[A025475(n+2)-A025475(n+1)]]`
-/

namespace A077273.P18339022127094172480
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025475 (n + 2) - A025475 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A077273.P18339022127094172480

/-!
# A077279: Last prime of n-th group of successive primes in A073684.

The programs for A077279, there is no canonical definition to state claims against.
-/

/-! ## A077279.P8390436821431177573

`A000040(∑[A073684(1+n)])`
-/

namespace A077279.P8390436821431177573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073684 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A077279.P8390436821431177573

/-! ## A077279.P6888293646594472914

`A006005(∑[A073684(1+n)])`
-/

namespace A077279.P6888293646594472914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073684 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A077279.P6888293646594472914

/-! ## A077279.P10078637342439588577

`A006093(∑[A073684(n+1)])+1`
-/

namespace A077279.P10078637342439588577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073684 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + 1

end

end A077279.P10078637342439588577

/-! ## A077279.P11792871369341332987

`A008578(1+∑[A073684(n+1)])`
-/

namespace A077279.P11792871369341332987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073684 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (1 + ∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A077279.P11792871369341332987

/-! ## A077279.P12877490199701389480

`A079068(A073683(2+n))`
-/

namespace A077279.P12877490199701389480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079068 (A073683 (2 + n)).toNat

end

end A077279.P12877490199701389480

/-! ## A077279.P228547591095979071

`A064989(A073683(n+2))`
-/

namespace A077279.P228547591095979071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (A073683 (n + 2)).toNat

end

end A077279.P228547591095979071

/-!
# A077280: Sum of next a(n) successive primes is a square.

The programs for A077280, there is no canonical definition to state claims against.
-/

/-! ## A077280.P11495072165293228691

`Δ[A000720(A077282(n+1))]`
-/

namespace A077280.P11495072165293228691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A077282 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A077280.P11495072165293228691

/-!
# A077283: Last prime in n-th group in A077280.

The programs for A077283, there is no canonical definition to state claims against.
-/

/-! ## A077283.P14609840893581321692

`A000040(∑[A077280(n+1)])`
-/

namespace A077283.P14609840893581321692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077280 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A077283.P14609840893581321692

/-! ## A077283.P17862871645122944476

`A006005(∑[A077280(n+1)])`
-/

namespace A077283.P17862871645122944476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077280 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A077283.P17862871645122944476

/-! ## A077283.P15134257324822398573

`A006093(∑[A077280(n+1)])+1`
-/

namespace A077283.P15134257324822398573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077280 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + 1

end

end A077283.P15134257324822398573

/-!
# A077285: Number of partitions of n with designated summands.

The programs for A077285, there is no canonical definition to state claims against.
-/

/-! ## A077285.P12536945078459570019

`A386998(A028310(n))/A028310(n)`
-/

namespace A077285.P12536945078459570019
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A386998 (A028310 n).toNat : ℚ) / (A028310 n : ℚ)

end

end A077285.P12536945078459570019

/-! ## A077285.P6937014832328728854

`A290216(2*n²)+n`
-/

namespace A077285.P6937014832328728854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290216 (2 * n ^ 2) + (n : ℤ)

end

end A077285.P6937014832328728854

/-! ## A077285.P6539164353495143359

`abs(A001489(n)-A290216(2*n²))`
-/

namespace A077285.P6539164353495143359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A001489 n - A290216 (2 * n ^ 2)|

end

end A077285.P6539164353495143359

/-! ## A077285.P16451869674337487063

`∑[A010673(n)]-(n%2-A290216(2*n²))`
-/

namespace A077285.P16451869674337487063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010673 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (((n % 2 : ℕ) : ℤ) - A290216 (2 * n ^ 2))

end

end A077285.P16451869674337487063

/-! ## A077285.P5139698936936345596

`A290216(∑[4*n])`
-/

namespace A077285.P5139698936936345596
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290216 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A077285.P5139698936936345596

/-!
# A077286: Primes which are not the difference between two successive perfect powers (A001597).

The programs for A077286, there is no canonical definition to state claims against.
-/

/-! ## A077286.P11465879483538691606

`p?[A023057(A233583(n+1))]`
-/

namespace A077286.P11465879483538691606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023057 (A233583 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A077286.P11465879483538691606

/-! ## A077286.P14040271660288938360

`∩[A023057(n+1), A087685(n+1)]`
-/

namespace A077286.P14040271660288938360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023057 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087685 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A077286.P14040271660288938360

/-! ## A077286.P18359403364536444347

`∩[A023057(n+1), A095737(n+1)]`
-/

namespace A077286.P18359403364536444347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023057 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095737 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A077286.P18359403364536444347

/-! ## A077286.P2261313164899328973

`∩[A023057(n+1), A125771(n+1)]`
-/

namespace A077286.P2261313164899328973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023057 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125771 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A077286.P2261313164899328973

/-!
# A077288: First member of the Diophantine pair (m,k) that satisfies 6(m^2 + m) = k^2 + k: a(n) = m.

The programs for A077288, the canonical program `A077288.P17818442123973628716` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077288 has offset 0).

The definition of A077288 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077288.P11140129452698714201

`ogf((x+2x^2+x^3)/(1-x-10x^2+10x^3+x^4-x^5))`
-/

namespace A077288.P11140129452698714201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 2, 1] [1, -1, -10, 10, 1, -1] n

end

end A077288.P11140129452698714201

namespace A077288

/-- `ogf((x+2x^2+x^3)/(1-x-10x^2+10x^3+x^4-x^5))` -/
def P11140129452698714201.Spec : Prop :=
  ∀ n, P11140129452698714201.a n = A077288 n

/-- Found by the tactic `generating_function`. -/
theorem P11140129452698714201.correct : P11140129452698714201.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077288, Nat.add_sub_cancel, A077288.P11140129452698714201.a, A077288.P17818442123973628716.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A077288

/-! ## A077288.P17818442123973628716

`10*a(n-2)-a(n-4)+4` with `a(0)=0, a(1)=1, a(2)=3, a(3)=14`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077288

/-- `10*a(n-2)-a(n-4)+4` -/
def P17818442123973628716.Spec : Prop :=
  ∀ n, P17818442123973628716.a n = A077288 n

theorem P17818442123973628716.correct : P17818442123973628716.Spec := by
  intro n
  simp only [A077288]

end A077288

/-! ## A077288.P1818756337193246941

`A181442(n)-1`
-/

namespace A077288.P1818756337193246941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181442 n - 1

end

end A077288.P1818756337193246941

namespace A077288

/-- `A181442(n)-1` -/
def P1818756337193246941.Spec : Prop :=
  ∀ n, P1818756337193246941.a n = A077288 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1818756337193246941.correct : P1818756337193246941.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077288] [A077288.P1818756337193246941.a, A077288.P17818442123973628716.a] [A181442, A181442.P7107322903478687717.a]

end A077288

/-! ## A077288.P681531887610972886

`floor(A080806(n+1)/2)`
-/

namespace A077288.P681531887610972886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A080806 (n + 1) : ℚ) / 2⌋

end

end A077288.P681531887610972886

namespace A077288

/-- `floor(A080806(n+1)/2)` -/
def P681531887610972886.Spec : Prop :=
  ∀ n, P681531887610972886.a n = A077288 n

end A077288

/-! ## A077288.P9278249884870597498

`(A080806(1+n)-1)/2`
-/

namespace A077288.P9278249884870597498
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080806 (1 + n) - 1 : ℚ) / 2

end

end A077288.P9278249884870597498

namespace A077288

/-- `(A080806(1+n)-1)/2` -/
def P9278249884870597498.Spec : Prop :=
  ∀ n, P9278249884870597498.a n = (A077288 n : ℚ)

end A077288

/-! ## A077288.P13781775758528898235

`A080806(n+1)%A181442(n)`
-/

namespace A077288.P13781775758528898235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A080806 (n + 1)) (A181442 n)

end

end A077288.P13781775758528898235

namespace A077288

/-- `A080806(n+1)%A181442(n)` -/
def P13781775758528898235.Spec : Prop :=
  ∀ n, P13781775758528898235.a n = A077288 n

end A077288

/-! ## A077288.P15025939543570121681

`(A131093(A032766(n+1))-1)/2`
-/

namespace A077288.P15025939543570121681
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131093 (A032766 (n + 1)).toNat - 1 : ℚ) / 2

end

end A077288.P15025939543570121681

namespace A077288

/-- `(A131093(A032766(n+1))-1)/2` -/
def P15025939543570121681.Spec : Prop :=
  ∀ n, P15025939543570121681.a n = (A077288 n : ℚ)

end A077288

/-! ## A077288.P4996939620781520561

`A129445(n+2)-A129444(n+3)`
-/

namespace A077288.P4996939620781520561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129445 (n + 2) - A129444 (n + 3)

end

end A077288.P4996939620781520561

namespace A077288

/-- `A129445(n+2)-A129444(n+3)` -/
def P4996939620781520561.Spec : Prop :=
  ∀ n, P4996939620781520561.a n = A077288 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4996939620781520561.correct : P4996939620781520561.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077288] [A077288.P4996939620781520561.a, A077288.P17818442123973628716.a] [A129444, A129444.P9566826332152955817.a, A129445, A129445.P7630243299878493607.a]

end A077288

/-! ## A077288.P4640895627221168734

`(A165517(n+1)-A077291(n))/2`
-/

namespace A077288.P4640895627221168734
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165517 (n + 1) - A077291 n : ℚ) / 2

end

end A077288.P4640895627221168734

namespace A077288

/-- `(A165517(n+1)-A077291(n))/2` -/
def P4640895627221168734.Spec : Prop :=
  ∀ n, P4640895627221168734.a n = (A077288 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4640895627221168734.correct : P4640895627221168734.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077288] [A077288.P4640895627221168734.a, A077288.P17818442123973628716.a] [A077291, A077291.P18405443492975437405.a, A165517, A165517.P10357588564748643786.a]

end A077288

/-! ## A077288.P13619922060941081134

`A233450(n+2)-Δ[A080873(n+1)]`
-/

namespace A077288.P13619922060941081134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080873 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233450 (n + 2) - (f1 (n + 1) - f1 n)

end

end A077288.P13619922060941081134

namespace A077288

/-- `A233450(n+2)-Δ[A080873(n+1)]` -/
def P13619922060941081134.Spec : Prop :=
  ∀ n, P13619922060941081134.a n = A077288 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P13619922060941081134.correct : P13619922060941081134.Spec := by
  sequence_tactic Tactics.window7_closers_references [A077288] [A077288.P13619922060941081134.f1, A077288.P13619922060941081134.a, A077288.P17818442123973628716.a] [A080873, A080873.P4260100937000409475.a, A233450, A233450.P5186238525161446861.a]

end A077288

/-! ## A077288.P12506212807283811029

`A129445(n+2)-(A233450(n+2)+1)`
-/

namespace A077288.P12506212807283811029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129445 (n + 2) - (A233450 (n + 2) + 1)

end

end A077288.P12506212807283811029

namespace A077288

/-- `A129445(n+2)-(A233450(n+2)+1)` -/
def P12506212807283811029.Spec : Prop :=
  ∀ n, P12506212807283811029.a n = A077288 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12506212807283811029.correct : P12506212807283811029.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077288] [A077288.P12506212807283811029.a, A077288.P17818442123973628716.a] [A129445, A129445.P7630243299878493607.a, A233450, A233450.P5186238525161446861.a]

end A077288

/-! ## A077288.P1564611741198907404

`∑[gcd(A004189(n), A098297(n))]`
-/

namespace A077288.P1564611741198907404
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A004189 n) (A098297 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077288.P1564611741198907404

namespace A077288

/-- `∑[gcd(A004189(n), A098297(n))]` -/
def P1564611741198907404.Spec : Prop :=
  ∀ n, (P1564611741198907404.a n : ℤ) = A077288 n

end A077288

/-!
# A077289: Triangular numbers that are 1/6 of another triangular number.

The programs for A077289, the canonical program `A077289.P767826026892551394` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077289 has offset 0).

The definition of A077289 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077289.P2176737781803880198

`ogf((x+5x^2+x^3)/(1-x-98x^2+98x^3+x^4-x^5))`
-/

namespace A077289.P2176737781803880198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 5, 1] [1, -1, -98, 98, 1, -1] n

end

end A077289.P2176737781803880198

namespace A077289

/-- `ogf((x+5x^2+x^3)/(1-x-98x^2+98x^3+x^4-x^5))` -/
def P2176737781803880198.Spec : Prop :=
  ∀ n, P2176737781803880198.a n = A077289 n

/-- Found by the tactic `generating_function`. -/
theorem P2176737781803880198.correct : P2176737781803880198.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077289, Nat.add_sub_cancel, A077289.P2176737781803880198.a, A077289.P767826026892551394.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A077289

/-! ## A077289.P767826026892551394

`98*a(n-2)-a(n-4)+7` with `a(0)=0, a(1)=1, a(2)=6, a(3)=105`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077289

/-- `98*a(n-2)-a(n-4)+7` -/
def P767826026892551394.Spec : Prop :=
  ∀ n, P767826026892551394.a n = A077289 n

theorem P767826026892551394.correct : P767826026892551394.Spec := by
  intro n
  simp only [A077289]

end A077289

/-! ## A077289.P4700941515695380163

`∑[A004189(n)/gcd(2, n)]`
-/

namespace A077289.P4700941515695380163
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004189 n : ℚ) / (Nat.gcd 2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077289.P4700941515695380163

namespace A077289

/-- `∑[A004189(n)/gcd(2, n)]` -/
def P4700941515695380163.Spec : Prop :=
  ∀ n, P4700941515695380163.a n = (A077289 n : ℚ)

end A077289

/-! ## A077289.P6708433788016124467

`∑[A004189(n)/A040001(n)]`
-/

namespace A077289.P6708433788016124467
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004189 n : ℚ) / (A040001 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077289.P6708433788016124467

namespace A077289

/-- `∑[A004189(n)/A040001(n)]` -/
def P6708433788016124467.Spec : Prop :=
  ∀ n, P6708433788016124467.a n = (A077289 n : ℚ)

end A077289

/-! ## A077289.P8695259927199755577

`A077288(n)/2*A181442(n)`
-/

namespace A077289.P8695259927199755577
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077288 n : ℚ) / 2 * (A181442 n : ℚ)

end

end A077289.P8695259927199755577

namespace A077289

/-- `A077288(n)/2*A181442(n)` -/
def P8695259927199755577.Spec : Prop :=
  ∀ n, P8695259927199755577.a n = (A077289 n : ℚ)

end A077289

/-! ## A077289.P11334618389487745317

`A077290(n)/6`
-/

namespace A077289.P11334618389487745317
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077290 n : ℚ) / 6

end

end A077289.P11334618389487745317

namespace A077289

/-- `A077290(n)/6` -/
def P11334618389487745317.Spec : Prop :=
  ∀ n, P11334618389487745317.a n = (A077289 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11334618389487745317.correct : P11334618389487745317.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077289] [A077289.P11334618389487745317.a, A077289.P767826026892551394.a] [A077290, A077290.P13693890056077159077.a]

end A077289

/-! ## A077289.P16722762756607134948

`C(A181442(n), 2)`
-/

namespace A077289.P16722762756607134948
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A181442 n).toNat 2

end

end A077289.P16722762756607134948

namespace A077289

/-- `C(A181442(n), 2)` -/
def P16722762756607134948.Spec : Prop :=
  ∀ n, (P16722762756607134948.a n : ℤ) = A077289 n

end A077289

/-! ## A077289.P13176070668178258205

`C(A077288(n)+1, 2)`
-/

namespace A077289.P13176070668178258205
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A077288 n + 1).toNat 2

end

end A077289.P13176070668178258205

namespace A077289

/-- `C(A077288(n)+1, 2)` -/
def P13176070668178258205.Spec : Prop :=
  ∀ n, (P13176070668178258205.a n : ℤ) = A077289 n

end A077289

/-! ## A077289.P9071681136165123996

`floor(A080806(n+1)²/8)`
-/

namespace A077289.P9071681136165123996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A080806 (n + 1) ^ 2 : ℚ) / 8⌋

end

end A077289.P9071681136165123996

namespace A077289

/-- `floor(A080806(n+1)²/8)` -/
def P9071681136165123996.Spec : Prop :=
  ∀ n, P9071681136165123996.a n = A077289 n

end A077289

/-! ## A077289.P3876555261804617473

`∑[∑[A041173(2*n)]-A041173(2*n)]`
-/

namespace A077289.P3876555261804617473
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041173 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A041173 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077289.P3876555261804617473

namespace A077289

/-- `∑[∑[A041173(2*n)]-A041173(2*n)]` -/
def P3876555261804617473.Spec : Prop :=
  ∀ n, P3876555261804617473.a n = A077289 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P3876555261804617473.correct : P3876555261804617473.Spec := by
  sequence_tactic Tactics.window7_closers_references [A077289] [A077289.P3876555261804617473.f2, A077289.P3876555261804617473.f1, A077289.P3876555261804617473.a, A077289.P767826026892551394.a] [A041173, A041173.P260030892562612781.a]

end A077289

/-!
# A077290: Triangular numbers that are 6 times other triangular numbers.

The programs for A077290, the canonical program `A077290.P13693890056077159077` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077290 has offset 0).

The definition of A077290 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077290.P16663141954324184195

`ogf((6x+30x^2+6x^3)/(1-x-98x^2+98x^3+x^4-x^5))`
-/

namespace A077290.P16663141954324184195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, 30, 6] [1, -1, -98, 98, 1, -1] n

end

end A077290.P16663141954324184195

namespace A077290

/-- `ogf((6x+30x^2+6x^3)/(1-x-98x^2+98x^3+x^4-x^5))` -/
def P16663141954324184195.Spec : Prop :=
  ∀ n, P16663141954324184195.a n = A077290 n

/-- Found by the tactic `generating_function`. -/
theorem P16663141954324184195.correct : P16663141954324184195.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077290, Nat.add_sub_cancel, A077290.P16663141954324184195.a, A077290.P13693890056077159077.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A077290

/-! ## A077290.P13693890056077159077

`98*a(n-2)-a(n-4)+42` with `a(0)=0, a(1)=6, a(2)=36, a(3)=630`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077290

/-- `98*a(n-2)-a(n-4)+42` -/
def P13693890056077159077.Spec : Prop :=
  ∀ n, P13693890056077159077.a n = A077290 n

theorem P13693890056077159077.correct : P13693890056077159077.Spec := by
  intro n
  simp only [A077290]

end A077290

/-! ## A077290.P3648148286462626300

`6*A077289(n)`
-/

namespace A077290.P3648148286462626300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A077289 n

end

end A077290.P3648148286462626300

namespace A077290

/-- `6*A077289(n)` -/
def P3648148286462626300.Spec : Prop :=
  ∀ n, P3648148286462626300.a n = A077290 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3648148286462626300.correct : P3648148286462626300.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077290] [A077290.P3648148286462626300.a, A077290.P13693890056077159077.a] [A077289, A077289.P767826026892551394.a]

end A077290

/-! ## A077290.P13868467437466051423

`C(A077291(n)+1, 2)`
-/

namespace A077290.P13868467437466051423
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A077291 n + 1).toNat 2

end

end A077290.P13868467437466051423

namespace A077290

/-- `C(A077291(n)+1, 2)` -/
def P13868467437466051423.Spec : Prop :=
  ∀ n, (P13868467437466051423.a n : ℤ) = A077290 n

end A077290

/-! ## A077290.P12342867036999323114

`C(A180483(n)-2, 2)`
-/

namespace A077290.P12342867036999323114
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A180483 n - 2).toNat 2

end

end A077290.P12342867036999323114

namespace A077290

/-- `C(A180483(n)-2, 2)` -/
def P12342867036999323114.Spec : Prop :=
  ∀ n, (P12342867036999323114.a n : ℤ) = A077290 n

end A077290

/-! ## A077290.P64948161220628551

`round((A216073(n+1)/2)²)/2`
-/

namespace A077290.P64948161220628551
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.roundAway (((A216073 (n + 1) : ℚ) / 2) ^ 2) : ℚ) / 2

end

end A077290.P64948161220628551

namespace A077290

/-- `round((A216073(n+1)/2)²)/2` -/
def P64948161220628551.Spec : Prop :=
  ∀ n, P64948161220628551.a n = (A077290 n : ℚ)

end A077290

/-! ## A077290.P14151643485235848655

`∑[A122653(n)/A040001(n)]`
-/

namespace A077290.P14151643485235848655
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122653 n : ℚ) / (A040001 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077290.P14151643485235848655

namespace A077290

/-- `∑[A122653(n)/A040001(n)]` -/
def P14151643485235848655.Spec : Prop :=
  ∀ n, P14151643485235848655.a n = (A077290 n : ℚ)

end A077290

/-! ## A077290.P13318806833773957908

`3*A077288(n)*A181442(n)`
-/

namespace A077290.P13318806833773957908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A077288 n * A181442 n)

end

end A077290.P13318806833773957908

namespace A077290

/-- `3*A077288(n)*A181442(n)` -/
def P13318806833773957908.Spec : Prop :=
  ∀ n, P13318806833773957908.a n = A077290 n

end A077290

/-! ## A077290.P8455018414899411854

`∑[A122653(n)/A000034(n+1)]`
-/

namespace A077290.P8455018414899411854
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122653 n : ℚ) / (A000034 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077290.P8455018414899411854

namespace A077290

/-- `∑[A122653(n)/A000034(n+1)]` -/
def P8455018414899411854.Spec : Prop :=
  ∀ n, P8455018414899411854.a n = (A077290 n : ℚ)

end A077290

/-! ## A077290.P1286896674941518416

`∑[A000034(n)/2*A122653(n)]`
-/

namespace A077290.P1286896674941518416
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000034 n : ℚ) / 2 * (A122653 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077290.P1286896674941518416

namespace A077290

/-- `∑[A000034(n)/2*A122653(n)]` -/
def P1286896674941518416.Spec : Prop :=
  ∀ n, P1286896674941518416.a n = (A077290 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1286896674941518416.correct : P1286896674941518416.Spec := by
  sequence_tactic Tactics.window7_closers_references [A077290] [A077290.P1286896674941518416.f1, A077290.P1286896674941518416.a, A077290.P13693890056077159077.a] [A000034, A000034.P10773112074177680709.a, A122653, A122653.P2879239991648145167.a]

end A077290

/-! ## A077290.P2777653790947819786

`floor(A216073(n+1)²/8)`
-/

namespace A077290.P2777653790947819786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A216073 (n + 1) ^ 2 : ℚ) / 8⌋

end

end A077290.P2777653790947819786

namespace A077290

/-- `floor(A216073(n+1)²/8)` -/
def P2777653790947819786.Spec : Prop :=
  ∀ n, P2777653790947819786.a n = A077290 n

end A077290

/-!
# A077291: Second member of Diophantine pair (m,k) that satisfies 6*(m^2 + m) = k^2 + k: a(n) = k.

The programs for A077291, the canonical program `A077291.P18405443492975437405` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A077291 has offset 0).

The definition of A077291 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A077291.P7172072381607518518

`ogf((3x+5x^2-3x^3-x^4)/(1-x-10x^2+10x^3+x^4-x^5))`
-/

namespace A077291.P7172072381607518518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 5, -3, -1] [1, -1, -10, 10, 1, -1] n

end

end A077291.P7172072381607518518

namespace A077291

/-- `ogf((3x+5x^2-3x^3-x^4)/(1-x-10x^2+10x^3+x^4-x^5))` -/
def P7172072381607518518.Spec : Prop :=
  ∀ n, P7172072381607518518.a n = A077291 n

/-- Found by the tactic `generating_function`. -/
theorem P7172072381607518518.correct : P7172072381607518518.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A077291, Nat.add_sub_cancel, A077291.P7172072381607518518.a, A077291.P18405443492975437405.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A077291

/-! ## A077291.P18405443492975437405

`10*a(n-2)-a(n-4)+4` with `a(0)=0, a(1)=3, a(2)=8, a(3)=35`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A077291

/-- `10*a(n-2)-a(n-4)+4` -/
def P18405443492975437405.Spec : Prop :=
  ∀ n, P18405443492975437405.a n = A077291 n

theorem P18405443492975437405.correct : P18405443492975437405.Spec := by
  intro n
  simp only [A077291]

end A077291

/-! ## A077291.P15641694693221807759

`∑[lcm(6, a(n-1))-a(n-2)]` with `a(0)=0, a(1)=3, a(2)=5`
-/

namespace A077291.P15641694693221807759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 5] fun n f1 =>
  (Int.lcm 6 (f1 (n - 1)) : ℤ) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077291.P15641694693221807759

namespace A077291

/-- `∑[lcm(6, a(n-1))-a(n-2)]` -/
def P15641694693221807759.Spec : Prop :=
  ∀ n, P15641694693221807759.a n = A077291 n

end A077291

/-! ## A077291.P6340308906986938815

`A180483(n)-3`
-/

namespace A077291.P6340308906986938815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180483 n - 3

end

end A077291.P6340308906986938815

namespace A077291

/-- `A180483(n)-3` -/
def P6340308906986938815.Spec : Prop :=
  ∀ n, P6340308906986938815.a n = A077291 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6340308906986938815.correct : P6340308906986938815.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077291] [A077291.P6340308906986938815.a, A077291.P18405443492975437405.a] [A180483, A180483.P10321671933802534572.a]

end A077291

/-! ## A077291.P18266465412270197482

`floor(A216073(n+1)/2)`
-/

namespace A077291.P18266465412270197482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A216073 (n + 1) : ℚ) / 2⌋

end

end A077291.P18266465412270197482

namespace A077291

/-- `floor(A216073(n+1)/2)` -/
def P18266465412270197482.Spec : Prop :=
  ∀ n, P18266465412270197482.a n = A077291 n

end A077291

/-! ## A077291.P18017206149786219013

`Δ[A080873(n+1)]-A181442(n)`
-/

namespace A077291.P18017206149786219013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080873 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A181442 n

end

end A077291.P18017206149786219013

namespace A077291

/-- `Δ[A080873(n+1)]-A181442(n)` -/
def P18017206149786219013.Spec : Prop :=
  ∀ n, P18017206149786219013.a n = A077291 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P18017206149786219013.correct : P18017206149786219013.Spec := by
  sequence_tactic Tactics.window7_closers_references [A077291] [A077291.P18017206149786219013.f1, A077291.P18017206149786219013.a, A077291.P18405443492975437405.a] [A080873, A080873.P4260100937000409475.a, A181442, A181442.P7107322903478687717.a]

end A077291

/-! ## A077291.P171641966018815051

`A233450(n+2)-A080806(n+1)`
-/

namespace A077291.P171641966018815051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233450 (n + 2) - A080806 (n + 1)

end

end A077291.P171641966018815051

namespace A077291

/-- `A233450(n+2)-A080806(n+1)` -/
def P171641966018815051.Spec : Prop :=
  ∀ n, P171641966018815051.a n = A077291 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P171641966018815051.correct : P171641966018815051.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077291] [A077291.P171641966018815051.a, A077291.P18405443492975437405.a] [A080806, A080806.P3674201817425840537.a, A233450, A233450.P5186238525161446861.a]

end A077291

/-! ## A077291.P11057679236520878114

`A165517(n+1)-2*A077288(n)`
-/

namespace A077291.P11057679236520878114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165517 (n + 1) - 2 * A077288 n

end

end A077291.P11057679236520878114

namespace A077291

/-- `A165517(n+1)-2*A077288(n)` -/
def P11057679236520878114.Spec : Prop :=
  ∀ n, P11057679236520878114.a n = A077291 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11057679236520878114.correct : P11057679236520878114.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077291] [A077291.P11057679236520878114.a, A077291.P18405443492975437405.a] [A077288, A077288.P17818442123973628716.a, A165517, A165517.P10357588564748643786.a]

end A077291

/-! ## A077291.P16833554154990687911

`∑[A080872(n+1)]-A080806(n+1)`
-/

namespace A077291.P16833554154990687911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080872 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A080806 (n + 1)

end

end A077291.P16833554154990687911

namespace A077291

/-- `∑[A080872(n+1)]-A080806(n+1)` -/
def P16833554154990687911.Spec : Prop :=
  ∀ n, P16833554154990687911.a n = A077291 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P16833554154990687911.correct : P16833554154990687911.Spec := by
  sequence_tactic Tactics.window7_closers_references [A077291] [A077291.P16833554154990687911.f1, A077291.P16833554154990687911.a, A077291.P18405443492975437405.a] [A080806, A080806.P3674201817425840537.a, A080872, A080872.P4709834132088589509.a]

end A077291

/-! ## A077291.P8126177409403971811

`A233450(n+1)+Δ[A080872(n)/2]`
-/

namespace A077291.P8126177409403971811
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080872 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A233450 (n + 1) : ℚ) + (f1 (n + 1) - f1 n)

end

end A077291.P8126177409403971811

namespace A077291

/-- `A233450(n+1)+Δ[A080872(n)/2]` -/
def P8126177409403971811.Spec : Prop :=
  ∀ n, P8126177409403971811.a n = (A077291 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8126177409403971811.correct : P8126177409403971811.Spec := by
  sequence_tactic Tactics.window7_closers_references [A077291] [A077291.P8126177409403971811.f1, A077291.P8126177409403971811.a, A077291.P18405443492975437405.a] [A080872, A080872.P4709834132088589509.a, A233450, A233450.P5186238525161446861.a]

end A077291

/-! ## A077291.P331172231791135001

`A080806(n+1)+A129444(n+1)-1`
-/

namespace A077291.P331172231791135001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080806 (n + 1) + (A129444 (n + 1) - 1)

end

end A077291.P331172231791135001

namespace A077291

/-- `A080806(n+1)+A129444(n+1)-1` -/
def P331172231791135001.Spec : Prop :=
  ∀ n, P331172231791135001.a n = A077291 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P331172231791135001.correct : P331172231791135001.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077291] [A077291.P331172231791135001.a, A077291.P18405443492975437405.a] [A080806, A080806.P3674201817425840537.a, A129444, A129444.P9566826332152955817.a]

end A077291

/-! ## A077291.P3315914931312822809

`A165517(n+1)+1-A080806(n+1)`
-/

namespace A077291.P3315914931312822809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165517 (n + 1) + (1 - A080806 (n + 1))

end

end A077291.P3315914931312822809

namespace A077291

/-- `A165517(n+1)+1-A080806(n+1)` -/
def P3315914931312822809.Spec : Prop :=
  ∀ n, P3315914931312822809.a n = A077291 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3315914931312822809.correct : P3315914931312822809.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A077291] [A077291.P3315914931312822809.a, A077291.P18405443492975437405.a] [A080806, A080806.P3674201817425840537.a, A165517, A165517.P10357588564748643786.a]

end A077291

/-! ## A077291.P5950763876466467834

`A142239(n)-A054318(A065033(n))`
-/

namespace A077291.P5950763876466467834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142239 n - A054318 (A065033 n).toNat

end

end A077291.P5950763876466467834

namespace A077291

/-- `A142239(n)-A054318(A065033(n))` -/
def P5950763876466467834.Spec : Prop :=
  ∀ n, P5950763876466467834.a n = A077291 n

end A077291

/-! ## A077291.P2757558711710111655

`A080873(n+2)-(A181442(n)+A080873(n+1))`
-/

namespace A077291.P2757558711710111655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080873 (n + 2) - (A181442 n + A080873 (n + 1))

end

end A077291.P2757558711710111655

namespace A077291

/-- `A080873(n+2)-(A181442(n)+A080873(n+1))` -/
def P2757558711710111655.Spec : Prop :=
  ∀ n, P2757558711710111655.a n = A077291 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2757558711710111655.correct : P2757558711710111655.Spec := by
  sequence_tactic Tactics.window7_closers_references [A077291] [A077291.P2757558711710111655.a, A077291.P18405443492975437405.a] [A080873, A080873.P4260100937000409475.a, A181442, A181442.P7107322903478687717.a]

end A077291

/-! ## A077291.P14883374805558922860

`∑[Δ[A041038(n)]%A142239(n)]`
-/

namespace A077291.P14883374805558922860
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041038 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (A142239 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A077291.P14883374805558922860

namespace A077291

/-- `∑[Δ[A041038(n)]%A142239(n)]` -/
def P14883374805558922860.Spec : Prop :=
  ∀ n, P14883374805558922860.a n = A077291 n

end A077291

/-!
# A077292: Numbers k with the property that k divides one of the concatenations (k-1)(k-2) or (k-2)(k-1).

The programs for A077292, there is no canonical definition to state claims against.
-/

/-! ## A077292.P15796323506851941880

`record[A271237(A287316(n))+1]`
-/

namespace A077292.P15796323506851941880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271237 (A287316 n).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A077292.P15796323506851941880

/-!
# A077293: Partition the concatenation 1234567...of natural numbers into successive strings nontrivially (a(n) is not equal to n) such that the n-th string is a multiple of n.

The programs for A077293, there is no canonical definition to state claims against.
-/

/-! ## A077293.P13421270460121338754

`A077294(n+1)*(n+1)`
-/

namespace A077293.P13421270460121338754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077294 (n + 1) * (n + 1 : ℤ)

end

end A077293.P13421270460121338754

/-!
# A077294: a(n) = A077293(n)/n.

The programs for A077294, there is no canonical definition to state claims against.
-/

/-! ## A077294.P14191741041032569550

`A077293(n+1)/(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A077294.P14191741041032569550
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077293 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A077294.P14191741041032569550

/-! ## A077294.P3488364725590066944

`(n+1)^(A000007(n)-1)*A077293(n+1)`
-/

namespace A077294.P3488364725590066944
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A000007 n - 1 : ℤ) * (A077293 (n + 1) : ℚ)

end

end A077294.P3488364725590066944

/-!
# A077295: Partition the concatenation 1234567...of natural numbers into successive strings which are even, all different and > 2. (0 never taken as the most significant digit.)

The programs for A077295, there is no canonical definition to state claims against.
-/

/-! ## A077295.P11447424395243499198

`A127421(2+∑{e}[4^n, #])`
-/

namespace A077295.P11447424395243499198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127421 (2 + ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)

end

end A077295.P11447424395243499198

/-! ## A077295.P6783957996257656473

`A001704(C((n+1)²-n², ∑{digits}[n, #]+n))`
-/

namespace A077295.P6783957996257656473
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001704 (Nat.choose (((n + 1) ^ 2 : ℤ) - (n ^ 2 : ℤ)).toNat (((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum + n))

end

end A077295.P6783957996257656473

/-! ## A077295.P13150803373471299561

`A030655(A062399(n+1))`
-/

namespace A077295.P13150803373471299561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030655 (A062399 (n + 1)).toNat

end

end A077295.P13150803373471299561

/-! ## A077295.P8300207744375304573

`A098080(A087051(n)+1)`
-/

namespace A077295.P8300207744375304573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098080 (A087051 n + 1).toNat

end

end A077295.P8300207744375304573

/-! ## A077295.P16137224412769165677

`A030655(A032555(n+1))`
-/

namespace A077295.P16137224412769165677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030655 (A032555 (n + 1)).toNat

end

end A077295.P16137224412769165677

