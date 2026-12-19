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
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C045
import Seq.B000.C048
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B004.C000
import Seq.B004.C001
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
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A097501: p^q + q^p for twin primes p and q.

The programs for A097501, there is no canonical definition to state claims against.
-/

/-! ## A097501.P9531798974909346405

`A086704(n+1)+A086649(n+1)`
-/

namespace A097501.P9531798974909346405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086704 (n + 1) + A086649 (n + 1)

end

end A097501.P9531798974909346405

/-!
# A097502: Least integer m such that there are at least n composite numbers between m and 2*m.

The programs for A097502, there is no canonical definition to state claims against.
-/

/-! ## A097502.P4679192103450191896

`fp[A075084(n+1)]+1`
-/

namespace A097502.P4679192103450191896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075084 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A097502.P4679192103450191896

/-!
# A097503: Numbers k such that A000203(k) = sigma(k) is not divisible by 6.

The programs for A097503, the canonical program `A097503.P14377738021754067775` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097503 has offset 1).

The definition of A097503 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097503.P14377738021754067775

`lt[0, A000203(n+1)%6]+1`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A097503

/-- `lt[0, A000203(n+1)%6]+1` -/
def P14377738021754067775.Spec : Prop :=
  ∀ n, (P14377738021754067775.a n : ℤ) = A097503 (n + 1)

theorem P14377738021754067775.correct : P14377738021754067775.Spec := by
  intro n
  simp only [A097503, Nat.add_sub_cancel]

end A097503

/-! ## A097503.P10548480950067319628

`∪[A028982(n+1), A329963(n+1)]`
-/

namespace A097503.P10548480950067319628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028982 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329963 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A097503.P10548480950067319628

namespace A097503

/-- `∪[A028982(n+1), A329963(n+1)]` -/
def P10548480950067319628.Spec : Prop :=
  ∀ n, (P10548480950067319628.a n : ℤ) = A097503 (n + 1)

end A097503

/-! ## A097503.P8390447834143799195

`∪[A067051(n+1), A329963(n+1)]`
-/

namespace A097503.P8390447834143799195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329963 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A097503.P8390447834143799195

namespace A097503

/-- `∪[A067051(n+1), A329963(n+1)]` -/
def P8390447834143799195.Spec : Prop :=
  ∀ n, (P8390447834143799195.a n : ℤ) = A097503 (n + 1)

end A097503

/-! ## A097503.P16541740170429508443

`record[(n+1)/A032852(val(A000203(n+1), 6)+1)]`
-/

namespace A097503.P16541740170429508443
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A032852 (SequenceMachineLib.valuation (A000203 (n + 1)).toNat 6 + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097503.P16541740170429508443

namespace A097503

/-- `record[(n+1)/A032852(val(A000203(n+1), 6)+1)]` -/
def P16541740170429508443.Spec : Prop :=
  ∀ n, P16541740170429508443.a n = (A097503 (n + 1) : ℚ)

end A097503

/-! ## A097503.P15009092802238123624

`lt[0, A084301(n+1)]+1`
-/

namespace A097503.P15009092802238123624
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084301 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A097503.P15009092802238123624

namespace A097503

/-- `lt[0, A084301(n+1)]+1` -/
def P15009092802238123624.Spec : Prop :=
  ∀ n, (P15009092802238123624.a n : ℤ) = A097503 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15009092802238123624.correct : P15009092802238123624.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097503] [A097503.P15009092802238123624.f1, A097503.P15009092802238123624.f2, A097503.P15009092802238123624.a, A097503.P14377738021754067775.f1, A097503.P14377738021754067775.f2, A097503.P14377738021754067775.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A084301, A084301.P6376384842934866913.a]

end A097503

/-! ## A097503.P13182571979943153580

`record[gcd(n+1, val(∑{d}[n+1, #], 6))]`
-/

namespace A097503.P13182571979943153580
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n + 1) (SequenceMachineLib.valuation (∑ d ∈ Nat.divisors (f2 n), d) 6)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097503.P13182571979943153580

namespace A097503

/-- `record[gcd(n+1, val(∑{d}[n+1, #], 6))]` -/
def P13182571979943153580.Spec : Prop :=
  ∀ n, (P13182571979943153580.a n : ℤ) = A097503 (n + 1)

end A097503

/-! ## A097503.P2280639073704902708

`lt[0, ∑{d}[n, #]%6]`
-/

namespace A097503.P2280639073704902708
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f3 n), d) % 6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A097503.P2280639073704902708

namespace A097503

/-- `lt[0, ∑{d}[n, #]%6]` -/
def P2280639073704902708.Spec : Prop :=
  ∀ n, (P2280639073704902708.a n : ℤ) = A097503 (n + 1)

end A097503

/-! ## A097503.P1323562532134942459

`lt[gcd(6, ∑{d}[n, #]), 4]`
-/

namespace A097503.P1323562532134942459
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 6 (∑ d ∈ Nat.divisors (f2 n), d)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A097503.P1323562532134942459

namespace A097503

/-- `lt[gcd(6, ∑{d}[n, #]), 4]` -/
def P1323562532134942459.Spec : Prop :=
  ∀ n, (P1323562532134942459.a n : ℤ) = A097503 (n + 1)

end A097503

/-! ## A097503.P6997753449879181972

`eq[A057427(n), A245477(A039653(n))]`
-/

namespace A097503.P6997753449879181972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245477 (A039653 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A097503.P6997753449879181972

namespace A097503

/-- `eq[A057427(n), A245477(A039653(n))]` -/
def P6997753449879181972.Spec : Prop :=
  ∀ n, (P6997753449879181972.a n : ℤ) = A097503 (n + 1)

end A097503

/-! ## A097503.P390838420343309427

`lt[A077959(∑{d}[n, #]), 1]`
-/

namespace A097503.P390838420343309427
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077959 (∑ d ∈ Nat.divisors (f2 n), d)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A097503.P390838420343309427

namespace A097503

/-- `lt[A077959(∑{d}[n, #]), 1]` -/
def P390838420343309427.Spec : Prop :=
  ∀ n, (P390838420343309427.a n : ℤ) = A097503 (n + 1)

end A097503

/-!
# A097504: Denominator of b(n), where Sum_{k>=1} b(k)/k^r = 1/(Sum_{k>=1} H(k)/k^r). H(k) = Sum_{j=1..k} 1/j, the k-th harmonic number.

The programs for A097504, there is no canonical definition to state claims against.
-/

/-! ## A097504.P15089244210101615660

`A066678(A002805(n+1)/∏{p}[n+1, #^val(n+1, #²)]²)`
-/

namespace A097504.P15089244210101615660
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066678 (SequenceMachineLib.roundAway ((A002805 (n + 1) : ℚ) / (((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2)) ^ 2 : ℕ) : ℚ))).toNat

end

end A097504.P15089244210101615660

/-! ## A097504.P6401714427467467138

`A162246(A366928(n+1))`
-/

namespace A097504.P6401714427467467138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162246 (A366928 (n + 1)).toNat

end

end A097504.P6401714427467467138

/-! ## A097504.P18409726065126215270

`A002805(n+1)/A356233(2^n+1)`
-/

namespace A097504.P18409726065126215270
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002805 (n + 1) : ℚ) / (A356233 (2 ^ n + 1) : ℚ)

end

end A097504.P18409726065126215270

/-!
# A097505: Triangle read by rows: T(n,k) = Sum_{j=1..k} Prime(n+j-1).

The programs for A097505, the canonical program `A097505.P8707610786003004089` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097505 has offset 1).

The definition of A097505 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097505.P8707610786003004089

`A007504(row(n)+1+col(n))-A007504(row(n))`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A097505

/-- `A007504(row(n)+1+col(n))-A007504(row(n))` -/
def P8707610786003004089.Spec : Prop :=
  ∀ n, P8707610786003004089.a n = A097505 (n + 1)

theorem P8707610786003004089.correct : P8707610786003004089.Spec := by
  intro n
  simp only [A097505, Nat.add_sub_cancel]

end A097505

/-! ## A097505.P1588586263477079278

`A007504(A094727(n+1))-A007504(A003056(n))`
-/

namespace A097505.P1588586263477079278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (A094727 (n + 1)).toNat - A007504 (A003056 n).toNat

end

end A097505.P1588586263477079278

namespace A097505

/-- `A007504(A094727(n+1))-A007504(A003056(n))` -/
def P1588586263477079278.Spec : Prop :=
  ∀ n, P1588586263477079278.a n = A097505 (n + 1)

end A097505

/-! ## A097505.P9196727838470922989

`A194939(A245300(n)+1)`
-/

namespace A097505.P9196727838470922989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194939 (A245300 n + 1).toNat

end

end A097505.P9196727838470922989

namespace A097505

/-- `A194939(A245300(n)+1)` -/
def P9196727838470922989.Spec : Prop :=
  ∀ n, P9196727838470922989.a n = A097505 (n + 1)

end A097505

/-! ## A097505.P17555051925383202991

`A331835(A043569(n+1)*A059268(n))`
-/

namespace A097505.P17555051925383202991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331835 (A043569 (n + 1) * A059268 n).toNat

end

end A097505.P17555051925383202991

namespace A097505

/-- `A331835(A043569(n+1)*A059268(n))` -/
def P17555051925383202991.Spec : Prop :=
  ∀ n, P17555051925383202991.a n = A097505 (n + 1)

end A097505

/-! ## A097505.P7612796389105038092

`A113580(A162711(n+1))`
-/

namespace A097505.P7612796389105038092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113580 (A162711 (n + 1)).toNat

end

end A097505.P7612796389105038092

namespace A097505

/-- `A113580(A162711(n+1))` -/
def P7612796389105038092.Spec : Prop :=
  ∀ n, P7612796389105038092.a n = A097505 (n + 1)

end A097505

/-!
# A097507: 24*a(n) counts the solid partitions of n that have no symmetry under any single or combined operations built from mirroring (F), rotation (T) or 4-D rotation (L).

The programs for A097507, there is no canonical definition to state claims against.
-/

/-! ## A097507.P6889730382293288471

`A307230(A054191(n))`
-/

namespace A097507.P6889730382293288471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307230 (A054191 n).toNat

end

end A097507.P6889730382293288471

/-! ## A097507.P8368549995245502022

`A320313(A107385(n+1))`
-/

namespace A097507.P8368549995245502022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320313 (A107385 (n + 1)).toNat

end

end A097507.P8368549995245502022

/-! ## A097507.P17074326234919409003

`A316468(A279785(n))-A279785(n)`
-/

namespace A097507.P17074326234919409003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316468 (A279785 n).toNat - A279785 n

end

end A097507.P17074326234919409003

/-! ## A097507.P3768890598859389626

`A325182(A247354(n)-A221114(n+1))`
-/

namespace A097507.P3768890598859389626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325182 (A247354 n - A221114 (n + 1)).toNat

end

end A097507.P3768890598859389626

/-! ## A097507.P13788197711610188914

`A010422(A068036(n))`
-/

namespace A097507.P13788197711610188914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010422 (A068036 n).toNat

end

end A097507.P13788197711610188914

/-!
# A097508: a(n) = floor(n*(sqrt(2)-1)).

The programs for A097508, the canonical program `A097508.P15482133836038292803` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097508 has offset 0).

The definition of A097508 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097508.P9674317466208008734

`floor((sqrt(2)-1)*n)`
-/

namespace A097508.P9674317466208008734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Real.sqrt (2 : ℝ) - 1) * (n : ℝ)⌋

end

end A097508.P9674317466208008734

namespace A097508

/-- `floor((sqrt(2)-1)*n)` -/
def P9674317466208008734.Spec : Prop :=
  ∀ n, P9674317466208008734.a n = A097508 n

end A097508

/-! ## A097508.P9117882759943325132

`floor(n*(sqrt(2)-1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A097508.P9117882759943325132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * (Real.sqrt (2 : ℝ) - 1)⌋

end

end A097508.P9117882759943325132

namespace A097508

/-- `floor(n*(sqrt(2)-1))` -/
def P9117882759943325132.Spec : Prop :=
  ∀ n, P9117882759943325132.a n = A097508 n

end A097508

/-! ## A097508.P15482133836038292803

`A001951(n)-n`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A097508

/-- `A001951(n)-n` -/
def P15482133836038292803.Spec : Prop :=
  ∀ n, P15482133836038292803.a n = A097508 n

theorem P15482133836038292803.correct : P15482133836038292803.Spec := by
  intro n
  simp only [A097508]

end A097508

/-! ## A097508.P12341835901145369752

`A000196(2*n²)-n`
-/

namespace A097508.P12341835901145369752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (2 * n ^ 2) - (n : ℤ)

end

end A097508.P12341835901145369752

namespace A097508

/-- `A000196(2*n²)-n` -/
def P12341835901145369752.Spec : Prop :=
  ∀ n, P12341835901145369752.a n = A097508 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P12341835901145369752.correct : P12341835901145369752.Spec := by
  sequence_tactic Tactics.offset_window_closers [A097508] [A097508.P12341835901145369752.a, A097508.P15482133836038292803.a] []

end A097508

/-! ## A097508.P11996831606869643637

`ceil(sqrt(2)*n)%(1+n)`
-/

namespace A097508.P11996831606869643637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈Real.sqrt (2 : ℝ) * (n : ℝ)⌉ (1 + n : ℤ)

end

end A097508.P11996831606869643637

namespace A097508

/-- `ceil(sqrt(2)*n)%(1+n)` -/
def P11996831606869643637.Spec : Prop :=
  ∀ n, P11996831606869643637.a n = A097508 n

end A097508

/-! ## A097508.P13472485803221686674

`floor(n/cos(π/4))-n`
-/

namespace A097508.P13472485803221686674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.cos (Real.pi / 4)⌋ - (n : ℤ)

end

end A097508.P13472485803221686674

namespace A097508

/-- `floor(n/cos(π/4))-n` -/
def P13472485803221686674.Spec : Prop :=
  ∀ n, P13472485803221686674.a n = A097508 n

end A097508

/-! ## A097508.P5751847562488872925

`fp[fp[n*sqrt(2)-(n+1)]]`
-/

namespace A097508.P5751847562488872925
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) * Real.sqrt (2 : ℝ) - (n + 1 : ℝ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A097508.P5751847562488872925

namespace A097508

/-- `fp[fp[n*sqrt(2)-(n+1)]]` -/
def P5751847562488872925.Spec : Prop :=
  ∀ n, (P5751847562488872925.a n : ℤ) = A097508 n

end A097508

/-! ## A097508.P14260661520888174518

`fp[(n+1)*sqrt(2)+n+1]`
-/

namespace A097508.P14260661520888174518
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) * Real.sqrt (2 : ℝ) + (n + 1 : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A097508.P14260661520888174518

namespace A097508

/-- `fp[(n+1)*sqrt(2)+n+1]` -/
def P14260661520888174518.Spec : Prop :=
  ∀ n, (P14260661520888174518.a n : ℤ) = A097508 n

end A097508

/-! ## A097508.P6577002603215698146

`floor(n/((a(n-1)+1)/n+2))` with `a(0)=0`
-/

namespace A097508.P6577002603215698146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(n : ℚ) / ((a (n - 1) + 1 : ℚ) / (n : ℚ) + 2)⌋

end

end A097508.P6577002603215698146

namespace A097508

/-- `floor(n/((a(n-1)+1)/n+2))` -/
def P6577002603215698146.Spec : Prop :=
  ∀ n, P6577002603215698146.a n = A097508 n

end A097508

/-! ## A097508.P1464599781384941046

`n-A195119(n)`
-/

namespace A097508.P1464599781384941046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A195119 n

end

end A097508.P1464599781384941046

namespace A097508

/-- `n-A195119(n)` -/
def P1464599781384941046.Spec : Prop :=
  ∀ n, P1464599781384941046.a n = A097508 n

end A097508

/-! ## A097508.P6961618302897459209

`∑[char[∑[A097509(n)]]]`
-/

namespace A097508.P6961618302897459209
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097509 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097508.P6961618302897459209

namespace A097508

/-- `∑[char[∑[A097509(n)]]]` -/
def P6961618302897459209.Spec : Prop :=
  ∀ n, (P6961618302897459209.a n : ℤ) = A097508 n

end A097508

/-! ## A097508.P4353303736058598708

`2*n-A195176(n)`
-/

namespace A097508.P4353303736058598708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A195176 n

end

end A097508.P4353303736058598708

namespace A097508

/-- `2*n-A195176(n)` -/
def P4353303736058598708.Spec : Prop :=
  ∀ n, P4353303736058598708.a n = A097508 n

end A097508

/-! ## A097508.P7329519232299323830

`∑[char[A080754(n+1)]]`
-/

namespace A097508.P7329519232299323830
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080754 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097508.P7329519232299323830

namespace A097508

/-- `∑[char[A080754(n+1)]]` -/
def P7329519232299323830.Spec : Prop :=
  ∀ n, (P7329519232299323830.a n : ℤ) = A097508 n

end A097508

/-! ## A097508.P7432406780086599923

`∑[A285076(n+1)]-1`
-/

namespace A097508.P7432406780086599923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285076 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A097508.P7432406780086599923

namespace A097508

/-- `∑[A285076(n+1)]-1` -/
def P7432406780086599923.Spec : Prop :=
  ∀ n, P7432406780086599923.a n = A097508 n

end A097508

/-! ## A097508.P1574533269889656705

`n-round(A195178(n)/2)`
-/

namespace A097508.P1574533269889656705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - SequenceMachineLib.roundAway ((A195178 n : ℚ) / 2)

end

end A097508.P1574533269889656705

namespace A097508

/-- `n-round(A195178(n)/2)` -/
def P1574533269889656705.Spec : Prop :=
  ∀ n, P1574533269889656705.a n = A097508 n

end A097508

/-! ## A097508.P9461891897618255110

`comp[A001952(n+1)]-n`
-/

namespace A097508.P9461891897618255110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001952 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

end

end A097508.P9461891897618255110

namespace A097508

/-- `comp[A001952(n+1)]-n` -/
def P9461891897618255110.Spec : Prop :=
  ∀ n, P9461891897618255110.a n = A097508 n

end A097508

/-! ## A097508.P11037798409432651027

`A188037(n)+a(n-1)` with `a(0)=0`
-/

namespace A097508.P11037798409432651027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A188037 n + a (n - 1)

end

end A097508.P11037798409432651027

namespace A097508

/-- `A188037(n)+a(n-1)` -/
def P11037798409432651027.Spec : Prop :=
  ∀ n, P11037798409432651027.a n = A097508 n

end A097508

/-!
# A097510: Leftmost terms of the triangle A097825.

The programs for A097510, there is no canonical definition to state claims against.
-/

/-! ## A097510.P4666500245690406739

`A097825(∑[n]+1)`
-/

namespace A097510.P4666500245690406739
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097825 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A097510.P4666500245690406739

/-!
# A097511: Rightmost terms of the triangle A097825.

The programs for A097511, there is no canonical definition to state claims against.
-/

/-! ## A097511.P15921014674590245428

`A097825(∑[1+n])`
-/

namespace A097511.P15921014674590245428
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097825 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A097511.P15921014674590245428

/-!
# A097512: a(n) = 6*Lucas(2n) - Fibonacci(2n+2).

The programs for A097512, the canonical program `A097512.P3318758205043255280` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097512 has offset 0).

The definition of A097512 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*A000032(2*n)-A000045(2*n+2)` (program `A097512.P3318758205043255280`, by `A097512.P3318758205043255280.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097512.P13677768834361921595

`ogf((11-18x)/(1-3x+x^2))`
-/

namespace A097512.P13677768834361921595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [11, -18] [1, -3, 1] n

end

end A097512.P13677768834361921595

namespace A097512

/-- `ogf((11-18x)/(1-3x+x^2))` -/
def P13677768834361921595.Spec : Prop :=
  ∀ n, P13677768834361921595.a n = A097512 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13677768834361921595.correct : P13677768834361921595.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097512] [A097512.P13677768834361921595.a, A097512.P3318758205043255280.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A097512

/-! ## A097512.P1554634005254621627

`3*a(n-1)-a(n-2)` with `a(0)=11, a(1)=15`
-/

namespace A097512.P1554634005254621627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [11, 15] fun n a =>
  3 * a (n - 1) - a (n - 2)

end

end A097512.P1554634005254621627

namespace A097512

/-- `3*a(n-1)-a(n-2)` -/
def P1554634005254621627.Spec : Prop :=
  ∀ n, P1554634005254621627.a n = A097512 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1554634005254621627.correct : P1554634005254621627.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097512] [A097512.P1554634005254621627.a, A097512.P3318758205043255280.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A097512

/-! ## A097512.P3318758205043255280

`6*A000032(2*n)-A000045(2*n+2)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A097512

/-- `6*A000032(2*n)-A000045(2*n+2)` -/
def P3318758205043255280.Spec : Prop :=
  ∀ n, P3318758205043255280.a n = A097512 n

theorem P3318758205043255280.correct : P3318758205043255280.Spec := by
  intro n
  simp only [A097512]

end A097512

/-! ## A097512.P4708810114870972344

`8*A005248(n)-A005248(n+1)-2*A001519(n)`
-/

namespace A097512.P4708810114870972344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A005248 n - A005248 (n + 1) - 2 * A001519 n

end

end A097512.P4708810114870972344

namespace A097512

/-- `8*A005248(n)-A005248(n+1)-2*A001519(n)` -/
def P4708810114870972344.Spec : Prop :=
  ∀ n, P4708810114870972344.a n = A097512 n

end A097512

/-! ## A097512.P16021081804974117206

`A396201(2*n)+A190996(2*n)`
-/

namespace A097512.P16021081804974117206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396201 (2 * n) + A190996 (2 * n)

end

end A097512.P16021081804974117206

namespace A097512

/-- `A396201(2*n)+A190996(2*n)` -/
def P16021081804974117206.Spec : Prop :=
  ∀ n, P16021081804974117206.a n = A097512 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P16021081804974117206.correct : P16021081804974117206.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A097512] [A097512.P16021081804974117206.a, A097512.P3318758205043255280.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A190996, A190996.P13109645690583072028.a, A396201, A396201.P2362147857527105902.a]

end A097512

/-! ## A097512.P18140122470576459509

`A206611(2*n+1)-A001519(n+2)`
-/

namespace A097512.P18140122470576459509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206611 (2 * n + 1) - A001519 (n + 2)

end

end A097512.P18140122470576459509

namespace A097512

/-- `A206611(2*n+1)-A001519(n+2)` -/
def P18140122470576459509.Spec : Prop :=
  ∀ n, P18140122470576459509.a n = A097512 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P18140122470576459509.correct : P18140122470576459509.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A097512] [A097512.P18140122470576459509.a, A097512.P3318758205043255280.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A001519, A001519.P3024448327137573148.a, A206611, A206611.P15323059358089091524.a]

end A097512

/-! ## A097512.P11627710225908836391

`A022101(2*n+1)-A022091(2*n)`
-/

namespace A097512.P11627710225908836391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022101 (2 * n + 1) - A022091 (2 * n)

end

end A097512.P11627710225908836391

namespace A097512

/-- `A022101(2*n+1)-A022091(2*n)` -/
def P11627710225908836391.Spec : Prop :=
  ∀ n, P11627710225908836391.a n = A097512 n

end A097512

/-! ## A097512.P11389130515595283984

`A022345(2*n+1)-A022090(2*n)`
-/

namespace A097512.P11389130515595283984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022345 (2 * n + 1) - A022090 (2 * n)

end

end A097512.P11389130515595283984

namespace A097512

/-- `A022345(2*n+1)-A022090(2*n)` -/
def P11389130515595283984.Spec : Prop :=
  ∀ n, P11389130515595283984.a n = A097512 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11389130515595283984.correct : P11389130515595283984.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097512] [A097512.P11389130515595283984.a, A097512.P3318758205043255280.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022090, A022090.P11598192138682998904.a, A022345, A022345.P11331629753888677578.a]

end A097512

/-! ## A097512.P1653115923869907106

`A022346(2*n+1)-A022098(2*n)`
-/

namespace A097512.P1653115923869907106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022346 (2 * n + 1) - A022098 (2 * n)

end

end A097512.P1653115923869907106

namespace A097512

/-- `A022346(2*n+1)-A022098(2*n)` -/
def P1653115923869907106.Spec : Prop :=
  ∀ n, P1653115923869907106.a n = A097512 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P1653115923869907106.correct : P1653115923869907106.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A097512] [A097512.P1653115923869907106.a, A097512.P3318758205043255280.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022098, A022098.P1510917254586767225.a, A022346, A022346.P3506680417996539901.a]

end A097512

/-! ## A097512.P12649732845203885318

`A206609(2*n+1)-A001060(2*n)`
-/

namespace A097512.P12649732845203885318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206609 (2 * n + 1) - A001060 (2 * n)

end

end A097512.P12649732845203885318

namespace A097512

/-- `A206609(2*n+1)-A001060(2*n)` -/
def P12649732845203885318.Spec : Prop :=
  ∀ n, P12649732845203885318.a n = A097512 n

end A097512

/-! ## A097512.P6558104452328069681

`A022346(2*n+1)-(A022312(2*n)+1)`
-/

namespace A097512.P6558104452328069681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022346 (2 * n + 1) - (A022312 (2 * n) + 1)

end

end A097512.P6558104452328069681

namespace A097512

/-- `A022346(2*n+1)-(A022312(2*n)+1)` -/
def P6558104452328069681.Spec : Prop :=
  ∀ n, P6558104452328069681.a n = A097512 n

end A097512

/-! ## A097512.P9404762287080317966

`A206423(2*n+1)-A000032(2*n+1)`
-/

namespace A097512.P9404762287080317966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206423 (2 * n + 1) - A000032 (2 * n + 1)

end

end A097512.P9404762287080317966

namespace A097512

/-- `A206423(2*n+1)-A000032(2*n+1)` -/
def P9404762287080317966.Spec : Prop :=
  ∀ n, P9404762287080317966.a n = A097512 n

end A097512

/-! ## A097512.P1155743678949869763

`A206423(2*n+1)-A000204(2*n+1)`
-/

namespace A097512.P1155743678949869763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206423 (2 * n + 1) - A000204 (2 * n + 1)

end

end A097512.P1155743678949869763

namespace A097512

/-- `A206423(2*n+1)-A000204(2*n+1)` -/
def P1155743678949869763.Spec : Prop :=
  ∀ n, P1155743678949869763.a n = A097512 n

end A097512

/-! ## A097512.P11254362165895191006

`A206609(2*n+1)-A013655(2*n+1)`
-/

namespace A097512.P11254362165895191006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206609 (2 * n + 1) - A013655 (2 * n + 1)

end

end A097512.P11254362165895191006

namespace A097512

/-- `A206609(2*n+1)-A013655(2*n+1)` -/
def P11254362165895191006.Spec : Prop :=
  ∀ n, P11254362165895191006.a n = A097512 n

end A097512

/-! ## A097512.P17968101984903712670

`A206610(2*n+1)-A133586(2*(n+1))`
-/

namespace A097512.P17968101984903712670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206610 (2 * n + 1) - A133586 (2 * (n + 1))

end

end A097512.P17968101984903712670

namespace A097512

/-- `A206610(2*n+1)-A133586(2*(n+1))` -/
def P17968101984903712670.Spec : Prop :=
  ∀ n, P17968101984903712670.a n = A097512 n

end A097512

/-! ## A097512.P11465540138397743646

`2*A022089(2*n+1)-A022098(2*n)`
-/

namespace A097512.P11465540138397743646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022089 (2 * n + 1) - A022098 (2 * n)

end

end A097512.P11465540138397743646

namespace A097512

/-- `2*A022089(2*n+1)-A022098(2*n)` -/
def P11465540138397743646.Spec : Prop :=
  ∀ n, P11465540138397743646.a n = A097512 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P11465540138397743646.correct : P11465540138397743646.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A097512] [A097512.P11465540138397743646.a, A097512.P3318758205043255280.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A022089, A022089.P2526634343507700002.a, A022098, A022098.P1510917254586767225.a]

end A097512

/-! ## A097512.P16353778866490524975

`A022101(2*n+1)-2*A022087(2*n)`
-/

namespace A097512.P16353778866490524975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022101 (2 * n + 1) - 2 * A022087 (2 * n)

end

end A097512.P16353778866490524975

namespace A097512

/-- `A022101(2*n+1)-2*A022087(2*n)` -/
def P16353778866490524975.Spec : Prop :=
  ∀ n, P16353778866490524975.a n = A097512 n

end A097512

/-! ## A097512.P16132681114495738038

`A022101(2*n+1)-A022350(2*n)/2`
-/

namespace A097512.P16132681114495738038
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022101 (2 * n + 1) : ℚ) - (A022350 (2 * n) : ℚ) / 2

end

end A097512.P16132681114495738038

namespace A097512

/-- `A022101(2*n+1)-A022350(2*n)/2` -/
def P16132681114495738038.Spec : Prop :=
  ∀ n, P16132681114495738038.a n = (A097512 n : ℚ)

end A097512

/-! ## A097512.P16920790204154292051

`A206423(2*n+1)-A022112(2*n)/2`
-/

namespace A097512.P16920790204154292051
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A206423 (2 * n + 1) : ℚ) - (A022112 (2 * n) : ℚ) / 2

end

end A097512.P16920790204154292051

namespace A097512

/-- `A206423(2*n+1)-A022112(2*n)/2` -/
def P16920790204154292051.Spec : Prop :=
  ∀ n, P16920790204154292051.a n = (A097512 n : ℚ)

end A097512

/-! ## A097512.P17680488217977104526

`A206608(2*n+1)-2*A000032(2*n+1)`
-/

namespace A097512.P17680488217977104526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206608 (2 * n + 1) - 2 * A000032 (2 * n + 1)

end

end A097512.P17680488217977104526

namespace A097512

/-- `A206608(2*n+1)-2*A000032(2*n+1)` -/
def P17680488217977104526.Spec : Prop :=
  ∀ n, P17680488217977104526.a n = A097512 n

end A097512

/-!
# A097513: Number of ways to label the vertices of the octahedron (or faces of the cube) with nonnegative integers summing to n, where labelings that differ only by rotation or reflection are considered the same.

The programs for A097513, the canonical program `A097513.P517344334834478891` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097513 has offset 0).

The definition of A097513 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1098 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097513.P517344334834478891

`A003082(n)-a(n-3)` with `a(0)=1, a(1)=1, a(2)=3`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A097513

/-- `A003082(n)-a(n-3)` -/
def P517344334834478891.Spec : Prop :=
  ∀ n, P517344334834478891.a n = A097513 n

theorem P517344334834478891.correct : P517344334834478891.Spec := by
  intro n
  simp only [A097513]

end A097513

/-! ## A097513.P893952565850143491

`A275416(∑[n+2]+4)`
-/

namespace A097513.P893952565850143491
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275416 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A097513.P893952565850143491

namespace A097513

/-- `A275416(∑[n+2]+4)` -/
def P893952565850143491.Spec : Prop :=
  ∀ n, P893952565850143491.a n = A097513 n

end A097513

/-! ## A097513.P8787837566372371470

`A089657(A319066(n))`
-/

namespace A097513.P8787837566372371470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089657 (A319066 n).toNat

end

end A097513.P8787837566372371470

namespace A097513

/-- `A089657(A319066(n))` -/
def P8787837566372371470.Spec : Prop :=
  ∀ n, P8787837566372371470.a n = A097513 n

end A097513

/-! ## A097513.P38813024466546809

`A338555(A090491(n))`
-/

namespace A097513.P38813024466546809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338555 (A090491 n).toNat

end

end A097513.P38813024466546809

namespace A097513

/-- `A338555(A090491(n))` -/
def P38813024466546809.Spec : Prop :=
  ∀ n, P38813024466546809.a n = A097513 n

end A097513

/-! ## A097513.P16615504596232063638

`A118065(A355108(n+2))`
-/

namespace A097513.P16615504596232063638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118065 (A355108 (n + 2)).toNat

end

end A097513.P16615504596232063638

namespace A097513

/-- `A118065(A355108(n+2))` -/
def P16615504596232063638.Spec : Prop :=
  ∀ n, P16615504596232063638.a n = A097513 n

end A097513

/-!
# A097514: Number of partitions of an n-set without blocks of size 2.

The programs for A097514, there is no canonical definition to state claims against.
-/

/-! ## A097514.P7259403595536976456

`A124498(∑[∑[n%2]])`
-/

namespace A097514.P7259403595536976456
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124498 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A097514.P7259403595536976456

/-! ## A097514.P1411550235781133750

`∑{#}[n, C(n, #)*A006505(#)]`
-/

namespace A097514.P1411550235781133750
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A006505 k

end

end A097514.P1411550235781133750

/-! ## A097514.P6083230755576959012

`A000110(n)-A327885(n)`
-/

namespace A097514.P6083230755576959012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 n - A327885 n

end

end A097514.P6083230755576959012

/-! ## A097514.P15601707027799077866

`Δ[A005001(n)]-A327885(n)`
-/

namespace A097514.P15601707027799077866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005001 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A327885 n

end

end A097514.P15601707027799077866

/-! ## A097514.P12603473632871054403

`A011971(A000217(n))-A327885(n)`
-/

namespace A097514.P12603473632871054403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011971 (A000217 n).toNat - A327885 n

end

end A097514.P12603473632871054403

/-! ## A097514.P2458969754148575224

`A000296(n+1)+A000296(n)-A327885(n)`
-/

namespace A097514.P2458969754148575224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000296 (n + 1) + A000296 n - A327885 n

end

end A097514.P2458969754148575224

/-!
# A097515: a(n) = (largest prime < 10^n) + (smallest prime > 10^n).

The programs for A097515, the canonical program `A097515.P6846238364351390918` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097515 has offset 1).

The definition of A097515 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003617, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A097515.P6846238364351390918

`A003618(n+1)+A003617(n+2)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A097515

/-- `A003618(n+1)+A003617(n+2)` -/
def P6846238364351390918.Spec : Prop :=
  ∀ n, P6846238364351390918.a n = A097515 (n + 1)

theorem P6846238364351390918.correct : P6846238364351390918.Spec := by
  intro n
  simp only [A097515, Nat.add_sub_cancel]

end A097515

/-! ## A097515.P1809366786438545898

`A069588(n+2)+A003618(n+1)`
-/

namespace A097515.P1809366786438545898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069588 (n + 2) + A003618 (n + 1)

end

end A097515.P1809366786438545898

namespace A097515

/-- `A069588(n+2)+A003618(n+1)` -/
def P1809366786438545898.Spec : Prop :=
  ∀ n, P1809366786438545898.a n = A097515 (n + 1)

end A097515

/-! ## A097515.P17577190961009152573

`A038804(n+1)+2*A003618(n+1)`
-/

namespace A097515.P17577190961009152573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038804 (n + 1) + 2 * A003618 (n + 1)

end

end A097515.P17577190961009152573

namespace A097515

/-- `A038804(n+1)+2*A003618(n+1)` -/
def P17577190961009152573.Spec : Prop :=
  ∀ n, P17577190961009152573.a n = A097515 (n + 1)

end A097515

/-! ## A097515.P9975674953497186275

`A101592(2*(n+1))+A003617(n+2)`
-/

namespace A097515.P9975674953497186275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101592 (2 * (n + 1)) + A003617 (n + 2)

end

end A097515.P9975674953497186275

namespace A097515

/-- `A101592(2*(n+1))+A003617(n+2)` -/
def P9975674953497186275.Spec : Prop :=
  ∀ n, P9975674953497186275.a n = A097515 (n + 1)

end A097515

/-! ## A097515.P15819818577139405124

`A132153(2*(n+1))+A003617(n+2)`
-/

namespace A097515.P15819818577139405124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132153 (2 * (n + 1)) + A003617 (n + 2)

end

end A097515.P15819818577139405124

namespace A097515

/-- `A132153(2*(n+1))+A003617(n+2)` -/
def P15819818577139405124.Spec : Prop :=
  ∀ n, P15819818577139405124.a n = A097515 (n + 1)

end A097515

/-!
# A097516: a(n) counts the solid partitions of n that are symmetric under all of the operations mirroring (F), rotation (T) and 4-D rotation (L).

The programs for A097516, there is no canonical definition to state claims against.
-/

/-! ## A097516.P10368681502397292502

`and(A030229(n+1), A043289(A325077(2*n+3)))`
-/

namespace A097516.P10368681502397292502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A030229 (n + 1)) (A043289 (A325077 (2 * n + 3)).toNat)

end

end A097516.P10368681502397292502

/-! ## A097516.P6562128345277152449

`val(A327924(or(12, A024642(n))), 2)`
-/

namespace A097516.P6562128345277152449
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A327924 (Int.lor 12 (A024642 n)).toNat).toNat 2

end

end A097516.P6562128345277152449

/-! ## A097516.P11210262956476419791

`A000720(A327924(or(12, A024642(n))))`
-/

namespace A097516.P11210262956476419791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A327924 (Int.lor 12 (A024642 n)).toNat).toNat

end

end A097516.P11210262956476419791

/-! ## A097516.P15475049565350462918

`and(A000125(A063866(n)), A325599(n+1))`
-/

namespace A097516.P15475049565350462918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000125 (A063866 n).toNat) (A325599 (n + 1))

end

end A097516.P15475049565350462918

/-! ## A097516.P2816242554103463966

`A069843(or(A000045(n), A001605(n+1)))`
-/

namespace A097516.P2816242554103463966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069843 (Int.lor (A000045 n) (A001605 (n + 1))).toNat

end

end A097516.P2816242554103463966

/-!
# A097517: Consider the difference (A033873(k)) between the smallest prime > 10^k and 10^k; sequence lists the successive values of A033873(k) which are primes.

The programs for A097517, there is no canonical definition to state claims against.
-/

/-! ## A097517.P4279546811953838041

`p?[A033873(n)]`
-/

namespace A097517.P4279546811953838041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033873 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097517.P4279546811953838041

/-! ## A097517.P17358296617349396883

`p?[A272006(n+1)+1]`
-/

namespace A097517.P17358296617349396883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272006 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097517.P17358296617349396883

/-! ## A097517.P17745024218642559913

`filter[A033873(n), A001222(#)]`
-/

namespace A097517.P17745024218642559913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033873 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001222 (f1 j).toNat = 1) n)

end

end A097517.P17745024218642559913

/-! ## A097517.P290710690062706862

`filter[A033873(n), A003415(#)]`
-/

namespace A097517.P290710690062706862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033873 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A003415 (f1 j).toNat = 1) n)

end

end A097517.P290710690062706862

/-! ## A097517.P11670283281516063419

`filter[A033873(n), A010051(#)]`
-/

namespace A097517.P11670283281516063419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033873 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A097517.P11670283281516063419

/-! ## A097517.P17519318781957966398

`filter[A033873(n), A257531(#)]`
-/

namespace A097517.P17519318781957966398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033873 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A257531 (f1 j).toNat = 1) n)

end

end A097517.P17519318781957966398

/-! ## A097517.P12017824910288618859

`filter[A033873(n), A323153(#)]`
-/

namespace A097517.P12017824910288618859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033873 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A097517.P12017824910288618859

/-! ## A097517.P2533170330598530984

`filter[A033873(n), A327861(#)]`
-/

namespace A097517.P2533170330598530984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033873 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A327861 (f1 j).toNat = 1) n)

end

end A097517.P2533170330598530984

/-! ## A097517.P4861274724539457894

`filter[A033873(n), A353670(#)]`
-/

namespace A097517.P4861274724539457894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033873 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353670 (f1 j).toNat = 1) n)

end

end A097517.P4861274724539457894

/-! ## A097517.P16788684835905219923

`filter[A033873(n), A354817(#)]`
-/

namespace A097517.P16788684835905219923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033873 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354817 (f1 j).toNat = 1) n)

end

end A097517.P16788684835905219923

/-!
# A097518: Zero-free Harshad left truncatable numbers.

The programs for A097518, there is no canonical definition to state claims against.
-/

/-! ## A097518.P7531174503548960283

`record[A097569(n+1)%A185869(n+1)]`
-/

namespace A097518.P7531174503548960283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A097569 (n + 1)) (A185869 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097518.P7531174503548960283

/-! ## A097518.P11840534933839568936

`A097569(n+1)-A185284(A332579(n))`
-/

namespace A097518.P11840534933839568936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097569 (n + 1) - A185284 (A332579 n).toNat

end

end A097518.P11840534933839568936

/-! ## A097518.P1356365768955665782

`record[A097569(n+1)%A006218(A020705(n))]`
-/

namespace A097518.P1356365768955665782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A097569 (n + 1)) (A006218 (A020705 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097518.P1356365768955665782

/-! ## A097518.P6683291015822712491

`A217973(n+1)+A102681(A199832(n+1))`
-/

namespace A097518.P6683291015822712491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217973 (n + 1) + A102681 (A199832 (n + 1)).toNat

end

end A097518.P6683291015822712491

/-! ## A097518.P4138716675717697157

`A288707(A196856(n+1))+A217973(n+1)`
-/

namespace A097518.P4138716675717697157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288707 (A196856 (n + 1)).toNat + A217973 (n + 1)

end

end A097518.P4138716675717697157

/-!
# A097519: Prime differences between nextprime(2^n) and 2^n.

The programs for A097519, the canonical program `A097519.P2332801550437158901` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097519 has offset 1).

The definition of A097519 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 170 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097519.P2332801550437158901

`p?[A013597(n)]`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A097519

/-- `p?[A013597(n)]` -/
def P2332801550437158901.Spec : Prop :=
  ∀ n, P2332801550437158901.a n = A097519 (n + 1)

theorem P2332801550437158901.correct : P2332801550437158901.Spec := by
  intro n
  simp only [A097519, Nat.add_sub_cancel]

end A097519

/-! ## A097519.P9945805890390526480

`p?[A037035(n)+1]`
-/

namespace A097519.P9945805890390526480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037035 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097519.P9945805890390526480

namespace A097519

/-- `p?[A037035(n)+1]` -/
def P9945805890390526480.Spec : Prop :=
  ∀ n, P9945805890390526480.a n = A097519 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9945805890390526480.correct : P9945805890390526480.Spec := by
  intro n
  simp only [A097519, Nat.add_sub_cancel, A097519.P9945805890390526480.f1, A097519.P9945805890390526480.a, A097519.P2332801550437158901.f1, A097519.P2332801550437158901.a, A013597, A013597.P2064454081418839404.a, A037035, A037035.P15953228204083907658.a, A013632, A013632.P6559946879985956067.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A230980, A230980.P7768329975809437652.f2, A230980.P7768329975809437652.f1, A230980.P7768329975809437652.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097519

/-! ## A097519.P16401497919694166375

`p?[A092131(n+1)]`
-/

namespace A097519.P16401497919694166375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092131 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097519.P16401497919694166375

namespace A097519

/-- `p?[A092131(n+1)]` -/
def P16401497919694166375.Spec : Prop :=
  ∀ n, P16401497919694166375.a n = A097519 (n + 1)

end A097519

/-! ## A097519.P7951994917946587014

`p?[A004442(A037035(n))]`
-/

namespace A097519.P7951994917946587014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A037035 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097519.P7951994917946587014

namespace A097519

/-- `p?[A004442(A037035(n))]` -/
def P7951994917946587014.Spec : Prop :=
  ∀ n, P7951994917946587014.a n = A097519 (n + 1)

end A097519

/-! ## A097519.P13777812314843066956

`filter[A013597(n), A001222(#)]`
-/

namespace A097519.P13777812314843066956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013597 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001222 (f1 j).toNat = 1) n)

end

end A097519.P13777812314843066956

namespace A097519

/-- `filter[A013597(n), A001222(#)]` -/
def P13777812314843066956.Spec : Prop :=
  ∀ n, P13777812314843066956.a n = A097519 (n + 1)

end A097519

/-! ## A097519.P1703043492339002516

`filter[A013597(n), A010051(#)]`
-/

namespace A097519.P1703043492339002516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013597 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A097519.P1703043492339002516

namespace A097519

/-- `filter[A013597(n), A010051(#)]` -/
def P1703043492339002516.Spec : Prop :=
  ∀ n, P1703043492339002516.a n = A097519 (n + 1)

end A097519

/-! ## A097519.P1291760774780629729

`filter[A013597(n), A323153(#)]`
-/

namespace A097519.P1291760774780629729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013597 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A097519.P1291760774780629729

namespace A097519

/-- `filter[A013597(n), A323153(#)]` -/
def P1291760774780629729.Spec : Prop :=
  ∀ n, P1291760774780629729.a n = A097519 (n + 1)

end A097519

/-! ## A097519.P14088880481001958068

`filter[A013597(n), A327861(#)]`
-/

namespace A097519.P14088880481001958068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013597 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A327861 (f1 j).toNat = 1) n)

end

end A097519.P14088880481001958068

namespace A097519

/-- `filter[A013597(n), A327861(#)]` -/
def P14088880481001958068.Spec : Prop :=
  ∀ n, P14088880481001958068.a n = A097519 (n + 1)

end A097519

/-! ## A097519.P4034735246513819285

`filter[A013597(n), A353670(#)]`
-/

namespace A097519.P4034735246513819285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013597 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353670 (f1 j).toNat = 1) n)

end

end A097519.P4034735246513819285

namespace A097519

/-- `filter[A013597(n), A353670(#)]` -/
def P4034735246513819285.Spec : Prop :=
  ∀ n, P4034735246513819285.a n = A097519 (n + 1)

end A097519

/-! ## A097519.P15349236868351941835

`filter[A013597(n), A379969(#)]`
-/

namespace A097519.P15349236868351941835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013597 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379969 (f1 j).toNat = 1) n)

end

end A097519.P15349236868351941835

namespace A097519

/-- `filter[A013597(n), A379969(#)]` -/
def P15349236868351941835.Spec : Prop :=
  ∀ n, P15349236868351941835.a n = A097519 (n + 1)

end A097519

/-! ## A097519.P800045050602466167

`p?[xor(A037035(n), A057427(n))]`
-/

namespace A097519.P800045050602466167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A037035 n) (A057427 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097519.P800045050602466167

namespace A097519

/-- `p?[xor(A037035(n), A057427(n))]` -/
def P800045050602466167.Spec : Prop :=
  ∀ n, P800045050602466167.a n = A097519 (n + 1)

end A097519

/-! ## A097519.P5354857142549298342

`filter[A092131(n+2), A010051(#)]`
-/

namespace A097519.P5354857142549298342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092131 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A097519.P5354857142549298342

namespace A097519

/-- `filter[A092131(n+2), A010051(#)]` -/
def P5354857142549298342.Spec : Prop :=
  ∀ n, P5354857142549298342.a n = A097519 (n + 1)

end A097519

/-! ## A097519.P16602738356906221359

`filter[A092131(n+2), A323153(#)]`
-/

namespace A097519.P16602738356906221359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092131 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A097519.P16602738356906221359

namespace A097519

/-- `filter[A092131(n+2), A323153(#)]` -/
def P16602738356906221359.Spec : Prop :=
  ∀ n, P16602738356906221359.a n = A097519 (n + 1)

end A097519

/-! ## A097519.P11380812603415068433

`filter[A092131(n+2), A327861(#)]`
-/

namespace A097519.P11380812603415068433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092131 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A327861 (f1 j).toNat = 1) n)

end

end A097519.P11380812603415068433

namespace A097519

/-- `filter[A092131(n+2), A327861(#)]` -/
def P11380812603415068433.Spec : Prop :=
  ∀ n, P11380812603415068433.a n = A097519 (n + 1)

end A097519

/-! ## A097519.P5032526738039366763

`filter[A092131(n+2), A353670(#)]`
-/

namespace A097519.P5032526738039366763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092131 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353670 (f1 j).toNat = 1) n)

end

end A097519.P5032526738039366763

namespace A097519

/-- `filter[A092131(n+2), A353670(#)]` -/
def P5032526738039366763.Spec : Prop :=
  ∀ n, P5032526738039366763.a n = A097519 (n + 1)

end A097519

/-! ## A097519.P16002928101550137342

`filter[A092131(n+2), A379969(#)]`
-/

namespace A097519.P16002928101550137342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092131 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379969 (f1 j).toNat = 1) n)

end

end A097519.P16002928101550137342

namespace A097519

/-- `filter[A092131(n+2), A379969(#)]` -/
def P16002928101550137342.Spec : Prop :=
  ∀ n, P16002928101550137342.a n = A097519 (n + 1)

end A097519

/-! ## A097519.P13997745910811795390

`p?[A058249(n+1)-A013603(n+1)]`
-/

namespace A097519.P13997745910811795390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058249 (n + 1) - A013603 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097519.P13997745910811795390

namespace A097519

/-- `p?[A058249(n+1)-A013603(n+1)]` -/
def P13997745910811795390.Spec : Prop :=
  ∀ n, P13997745910811795390.a n = A097519 (n + 1)

end A097519

/-! ## A097519.P13970937772573586412

`p?[A014210(n)-2^n]`
-/

namespace A097519.P13970937772573586412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014210 n - (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097519.P13970937772573586412

namespace A097519

/-- `p?[A014210(n)-2^n]` -/
def P13970937772573586412.Spec : Prop :=
  ∀ n, P13970937772573586412.a n = A097519 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13970937772573586412.correct : P13970937772573586412.Spec := by
  intro n
  simp only [A097519, Nat.add_sub_cancel, A097519.P13970937772573586412.f1, A097519.P13970937772573586412.a, A097519.P2332801550437158901.f1, A097519.P2332801550437158901.a, A013597, A013597.P2064454081418839404.a, A014210, A014210.P8900791388522812635.a, A013632, A013632.P6559946879985956067.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A230980, A230980.P7768329975809437652.f2, A230980.P7768329975809437652.f1, A230980.P7768329975809437652.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097519

/-!
# A097520: Numbers of the form p^11 + 11^p for p prime.

The programs for A097520, there is no canonical definition to state claims against.
-/

/-! ## A097520.P14526846526729132964

`A177069(p?[comp[n²]])`
-/

namespace A097520.P14526846526729132964
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177069 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A097520.P14526846526729132964

/-!
# A097521: Difference between F(n) = 2^(2^n)+1 and nextprime(F(n)) where F(n) is the n-th Fermat Number.

The programs for A097521, there is no canonical definition to state claims against.
-/

/-! ## A097521.P13380462562888082264

`A264050(2^n)-1`
-/

namespace A097521.P13380462562888082264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264050 (2 ^ n) - 1

end

end A097521.P13380462562888082264

/-! ## A097521.P12298963604676454005

`A233583(A264050(2^n))`
-/

namespace A097521.P12298963604676454005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (A264050 (2 ^ n)).toNat

end

end A097521.P12298963604676454005

/-! ## A097521.P11502755666585537389

`xor(1, A264050(A000079(n)))`
-/

namespace A097521.P11502755666585537389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A264050 (A000079 n).toNat)

end

end A097521.P11502755666585537389

/-! ## A097521.P1479305620525492873

`xor(1, A264050(A008863(n)))`
-/

namespace A097521.P1479305620525492873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A264050 (A008863 n).toNat)

end

end A097521.P1479305620525492873

/-! ## A097521.P4093645769014698629

`xor(1, A264050(A171559(n)))`
-/

namespace A097521.P4093645769014698629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A264050 (A171559 n).toNat)

end

end A097521.P4093645769014698629

/-!
# A097523: a(n) = least k such that k - prime(n) and k + prime(n) are both prime.

The programs for A097523, there is no canonical definition to state claims against.
-/

/-! ## A097523.P15097344878381809722

`A087711(A000040(n+1))`
-/

namespace A097523.P15097344878381809722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087711 (A000040 (n + 1)).toNat

end

end A097523.P15097344878381809722

/-! ## A097523.P15833870374301588038

`A073703(n+1)+Δ[A007504(n)]`
-/

namespace A097523.P15833870374301588038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073703 (n + 1) + (f1 (n + 1) - f1 n)

end

end A097523.P15833870374301588038

/-! ## A097523.P8343596139150088209

`A073703(n+1)+A000040(n+1)`
-/

namespace A097523.P8343596139150088209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073703 (n + 1) + A000040 (n + 1)

end

end A097523.P8343596139150088209

/-! ## A097523.P5973622818597822199

`A073704(n+1)-A000040(n+1)`
-/

namespace A097523.P5973622818597822199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073704 (n + 1) - A000040 (n + 1)

end

end A097523.P5973622818597822199

/-! ## A097523.P8322219154099822825

`A073703(n+1)+abs(Δ[A117128(n)])`
-/

namespace A097523.P8322219154099822825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117128 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073703 (n + 1) + |f1 (n + 1) - f1 n|

end

end A097523.P8322219154099822825

/-! ## A097523.P15213135816435064297

`A073703(n+1)+abs(A273960(n+1))`
-/

namespace A097523.P15213135816435064297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073703 (n + 1) + |A273960 (n + 1)|

end

end A097523.P15213135816435064297

/-! ## A097523.P10176761562025106733

`A073703(n+1)+∑[A054541(n+1)]`
-/

namespace A097523.P10176761562025106733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073703 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097523.P10176761562025106733

/-! ## A097523.P7177394518175242248

`A052147(n+1)+A073703(n+1)-2`
-/

namespace A097523.P7177394518175242248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052147 (n + 1) + (A073703 (n + 1) - 2)

end

end A097523.P7177394518175242248

/-! ## A097523.P14907410711193533879

`A073703(n+1)+A113935(n+1)-3`
-/

namespace A097523.P14907410711193533879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073703 (n + 1) + (A113935 (n + 1) - 3)

end

end A097523.P14907410711193533879

/-! ## A097523.P9196160182742733909

`(A073704(n+1)+A073703(n+1))/2`
-/

namespace A097523.P9196160182742733909
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A073704 (n + 1) + A073703 (n + 1) : ℚ) / 2

end

end A097523.P9196160182742733909

/-! ## A097523.P10194881734133440251

`A073703(n+1)+A100484(n+1)/2`
-/

namespace A097523.P10194881734133440251
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A073703 (n + 1) : ℚ) + (A100484 (n + 1) : ℚ) / 2

end

end A097523.P10194881734133440251

/-! ## A097523.P16576969720714260046

`A073704(n+1)-A100484(n+1)/2`
-/

namespace A097523.P16576969720714260046
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A073704 (n + 1) : ℚ) - (A100484 (n + 1) : ℚ) / 2

end

end A097523.P16576969720714260046

/-! ## A097523.P12160921750521201249

`A000040(n+1)+A190664(n+1)/A073704(n+1)`
-/

namespace A097523.P12160921750521201249
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (n + 1) : ℚ) + (A190664 (n + 1) : ℚ) / (A073704 (n + 1) : ℚ)

end

end A097523.P12160921750521201249

/-! ## A097523.P4988499057023075991

`A073703(n+1)+A008578(n+2)`
-/

namespace A097523.P4988499057023075991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073703 (n + 1) + A008578 (n + 2)

end

end A097523.P4988499057023075991

/-! ## A097523.P16812478076816385188

`A073704(n+1)-A008578(n+2)`
-/

namespace A097523.P16812478076816385188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073704 (n + 1) - A008578 (n + 2)

end

end A097523.P16812478076816385188

/-! ## A097523.P5878191708860019444

`A073703(n+1)+p?[A000961(n+1)]`
-/

namespace A097523.P5878191708860019444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073703 (n + 1) + f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097523.P5878191708860019444

/-! ## A097523.P8683587914963974767

`A073703(n+1)+record[A020482(n+2)]`
-/

namespace A097523.P8683587914963974767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020482 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073703 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097523.P8683587914963974767

/-! ## A097523.P6909575638595310938

`A087711(p?[comp[n²]])`
-/

namespace A097523.P6909575638595310938
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087711 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A097523.P6909575638595310938

/-!
# A097535: Dimensions of spaces of cusp forms.

The programs for A097535, the canonical program `A097535.P5399689886954939678` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097535 has offset 4).

The definition of A097535 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9997 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097535.P5399689886954939678

`A008620(n)+A004773(A132292(n+4))`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A097535

/-- `A008620(n)+A004773(A132292(n+4))` -/
def P5399689886954939678.Spec : Prop :=
  ∀ n, P5399689886954939678.a n = A097535 (n + 4)

theorem P5399689886954939678.correct : P5399689886954939678.Spec := by
  intro n
  simp only [A097535, Nat.add_sub_cancel]

end A097535

/-! ## A097535.P14102071413212868696

`∑[A179952(A081267(2*n+1))]`
-/

namespace A097535.P14102071413212868696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179952 (A081267 (2 * n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097535.P14102071413212868696

namespace A097535

/-- `∑[A179952(A081267(2*n+1))]` -/
def P14102071413212868696.Spec : Prop :=
  ∀ n, P14102071413212868696.a n = A097535 (n + 4)

end A097535

/-!
# A097537: -Sum_{k=1..2*q-1} J(k,q)*J(-4,k)*k/4 as q runs through primes == 3 (mod 4), where J(i,j) is the Jacobi symbol.

The programs for A097537, there is no canonical definition to state claims against.
-/

/-! ## A097537.P14635356867695554608

`A000061(p?[4*n-1])/2`
-/

namespace A097537.P14635356867695554608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000061 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat : ℚ) / 2

end

end A097537.P14635356867695554608

/-! ## A097537.P14885331057975697262

`A266575(p?[A004767(n)])/4`
-/

namespace A097537.P14885331057975697262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004767 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266575 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat : ℚ) / 4

end

end A097537.P14885331057975697262

/-! ## A097537.P3679383823473094579

`A000061(A002145(n+1))/2`
-/

namespace A097537.P3679383823473094579
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000061 (A002145 (n + 1)).toNat : ℚ) / 2

end

end A097537.P3679383823473094579

/-! ## A097537.P2303340909422567301

`A000061(record[A020639(4*n+3)])/2`
-/

namespace A097537.P2303340909422567301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (4 * n + 3)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000061 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat : ℚ) / 2

end

end A097537.P2303340909422567301

/-! ## A097537.P2680542595379258031

`A014682(A000061(p?[A004767(n)]))`
-/

namespace A097537.P2680542595379258031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004767 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A000061 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat).toNat

end

end A097537.P2680542595379258031

/-!
# A097538: Subtract 2 from primes == 3 (mod 4).

The programs for A097538, there is no canonical definition to state claims against.
-/

/-! ## A097538.P342455910045812156

`xor(2, p?[record[xor(3, n)]])`
-/

namespace A097538.P342455910045812156
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A097538.P342455910045812156

/-! ## A097538.P3301148736485469625

`p?[4*n-1]-2`
-/

namespace A097538.P3301148736485469625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 2

end

end A097538.P3301148736485469625

/-! ## A097538.P17454737948732067979

`xor(2, p?[4*n+3])`
-/

namespace A097538.P17454737948732067979
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A097538.P17454737948732067979

/-! ## A097538.P15134417129342532441

`and(p?[or(2*n, n%4)], -3)`
-/

namespace A097538.P15134417129342532441
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (2 * n) (n % 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) (-3)

end

end A097538.P15134417129342532441

/-! ## A097538.P327008482709634774

`or(1, p?[a(n-1)+4])-2` with `a(0)=3`
-/

namespace A097538.P327008482709634774
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)) : ℤ) - 2

end

end A097538.P327008482709634774

/-! ## A097538.P9226094100920118015

`abs(p?[a(n-1)+4]-1)-1` with `a(0)=3`
-/

namespace A097538.P9226094100920118015
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - 1| - 1

end

end A097538.P9226094100920118015

/-! ## A097538.P2174470045971229983

`record[A071182(or(2, n))]`
-/

namespace A097538.P2174470045971229983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071182 (Nat.lor 2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097538.P2174470045971229983

/-! ## A097538.P6905437565516430107

`record[A109606(or(3, n))]`
-/

namespace A097538.P6905437565516430107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109606 (Nat.lor 3 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097538.P6905437565516430107

/-! ## A097538.P3968109489321655705

`fp[A066490(n+2)]`
-/

namespace A097538.P3968109489321655705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066490 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A097538.P3968109489321655705

/-! ## A097538.P16527315818558851564

`fp[A292376(n+2)]`
-/

namespace A097538.P16527315818558851564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292376 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A097538.P16527315818558851564

/-!
# A097539: Subtract 4 from primes == 1 (mod 4).

The programs for A097539, the canonical program `A097539.P1835301190722499886` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097539 has offset 1).

The definition of A097539 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097539.P1835301190722499886

`p?[4*n+1]-4`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097539

/-- `p?[4*n+1]-4` -/
def P1835301190722499886.Spec : Prop :=
  ∀ n, P1835301190722499886.a n = A097539 (n + 1)

theorem P1835301190722499886.correct : P1835301190722499886.Spec := by
  intro n
  simp only [A097539, Nat.add_sub_cancel]

end A097539

/-! ## A097539.P15687579188521435595

`record[∏{p}[2*n+2*n+1, #-4]]`
-/

namespace A097539.P15687579188521435595
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097539.P15687579188521435595

namespace A097539

/-- `record[∏{p}[2*n+2*n+1, #-4]]` -/
def P15687579188521435595.Spec : Prop :=
  ∀ n, P15687579188521435595.a n = A097539 (n + 1)

end A097539

/-! ## A097539.P2175160458682916301

`A152680(1+n)-3`
-/

namespace A097539.P2175160458682916301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152680 (1 + n) - 3

end

end A097539.P2175160458682916301

namespace A097539

/-- `A152680(1+n)-3` -/
def P2175160458682916301.Spec : Prop :=
  ∀ n, P2175160458682916301.a n = A097539 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2175160458682916301.correct : P2175160458682916301.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097539] [A097539.P2175160458682916301.a, A097539.P1835301190722499886.f1, A097539.P1835301190722499886.a] [A152680, A152680.P7400182187401258968.a, A002144, A002144.P15538936588089724505.f1, A002144.P15538936588089724505.a]

end A097539

/-! ## A097539.P14882745472039709362

`A002144(1+n)-4`
-/

namespace A097539.P14882745472039709362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (1 + n) - 4

end

end A097539.P14882745472039709362

namespace A097539

/-- `A002144(1+n)-4` -/
def P14882745472039709362.Spec : Prop :=
  ∀ n, P14882745472039709362.a n = A097539 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14882745472039709362.correct : P14882745472039709362.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097539] [A097539.P14882745472039709362.a, A097539.P1835301190722499886.f1, A097539.P1835301190722499886.a] [A002144, A002144.P15538936588089724505.f1, A002144.P15538936588089724505.a]

end A097539

/-! ## A097539.P8327476651696760248

`A002313(2+n)-4`
-/

namespace A097539.P8327476651696760248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (2 + n) - 4

end

end A097539.P8327476651696760248

namespace A097539

/-- `A002313(2+n)-4` -/
def P8327476651696760248.Spec : Prop :=
  ∀ n, P8327476651696760248.a n = A097539 (n + 1)

end A097539

/-! ## A097539.P16784184818499339546

`A280084(n+2)-4`
-/

namespace A097539.P16784184818499339546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280084 (n + 2) - 4

end

end A097539.P16784184818499339546

namespace A097539

/-- `A280084(n+2)-4` -/
def P16784184818499339546.Spec : Prop :=
  ∀ n, P16784184818499339546.a n = A097539 (n + 1)

end A097539

/-! ## A097539.P16499567944486097719

`A055131(n)/3-4`
-/

namespace A097539.P16499567944486097719
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055131 n : ℚ) / 3 - 4

end

end A097539.P16499567944486097719

namespace A097539

/-- `A055131(n)/3-4` -/
def P16499567944486097719.Spec : Prop :=
  ∀ n, P16499567944486097719.a n = (A097539 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16499567944486097719.correct : P16499567944486097719.Spec := by
  intro n
  simp only [A097539, Nat.add_sub_cancel, A097539.P16499567944486097719.a, A097539.P1835301190722499886.f1, A097539.P1835301190722499886.a, A055131, A055131.P8908878053079909028.f1, A055131.P8908878053079909028.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097539

/-! ## A097539.P277142523993267478

`sqrt(A080109(n+1))-4`
-/

namespace A097539.P277142523993267478
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A080109 (n + 1) : ℝ) - 4

end

end A097539.P277142523993267478

namespace A097539

/-- `sqrt(A080109(n+1))-4` -/
def P277142523993267478.Spec : Prop :=
  ∀ n, P277142523993267478.a n = (A097539 (n + 1) : ℝ)

end A097539

/-! ## A097539.P16853954905408495661

`4*A111215(n+1)+1`
-/

namespace A097539.P16853954905408495661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A111215 (n + 1) + 1

end

end A097539.P16853954905408495661

namespace A097539

/-- `4*A111215(n+1)+1` -/
def P16853954905408495661.Spec : Prop :=
  ∀ n, P16853954905408495661.a n = A097539 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16853954905408495661.correct : P16853954905408495661.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097539] [A097539.P16853954905408495661.a, A097539.P1835301190722499886.f1, A097539.P1835301190722499886.a] [A111215, A111215.P14583532471026945765.a, A005098, A005098.P11082951874071842411.f1, A005098.P11082951874071842411.a]

end A097539

/-! ## A097539.P14187973338177450258

`2*A104636(n+1)-3`
-/

namespace A097539.P14187973338177450258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A104636 (n + 1) - 3

end

end A097539.P14187973338177450258

namespace A097539

/-- `2*A104636(n+1)-3` -/
def P14187973338177450258.Spec : Prop :=
  ∀ n, P14187973338177450258.a n = A097539 (n + 1)

end A097539

/-! ## A097539.P16457124245018983527

`A111744(2*n+1)-4`
-/

namespace A097539.P16457124245018983527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111744 (2 * n + 1) - 4

end

end A097539.P16457124245018983527

namespace A097539

/-- `A111744(2*n+1)-4` -/
def P16457124245018983527.Spec : Prop :=
  ∀ n, P16457124245018983527.a n = A097539 (n + 1)

end A097539

/-! ## A097539.P5958831211428797665

`4*A005098(n+1)-3`
-/

namespace A097539.P5958831211428797665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A005098 (n + 1) - 3

end

end A097539.P5958831211428797665

namespace A097539

/-- `4*A005098(n+1)-3` -/
def P5958831211428797665.Spec : Prop :=
  ∀ n, P5958831211428797665.a n = A097539 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5958831211428797665.correct : P5958831211428797665.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097539] [A097539.P5958831211428797665.a, A097539.P1835301190722499886.f1, A097539.P1835301190722499886.a] [A005098, A005098.P11082951874071842411.f1, A005098.P11082951874071842411.a]

end A097539

/-! ## A097539.P8220779432536282586

`2*A119681(n+1)-5`
-/

namespace A097539.P8220779432536282586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A119681 (n + 1) - 5

end

end A097539.P8220779432536282586

namespace A097539

/-- `2*A119681(n+1)-5` -/
def P8220779432536282586.Spec : Prop :=
  ∀ n, P8220779432536282586.a n = A097539 (n + 1)

end A097539

/-! ## A097539.P15704189821421190056

`A139794(3*(n+1))-4`
-/

namespace A097539.P15704189821421190056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139794 (3 * (n + 1)) - 4

end

end A097539.P15704189821421190056

namespace A097539

/-- `A139794(3*(n+1))-4` -/
def P15704189821421190056.Spec : Prop :=
  ∀ n, P15704189821421190056.a n = A097539 (n + 1)

end A097539

/-! ## A097539.P16881647354009332018

`A082073(n)+a(n-1)` with `a(0)=1`
-/

namespace A097539.P16881647354009332018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A082073 n + a (n - 1)

end

end A097539.P16881647354009332018

namespace A097539

/-- `A082073(n)+a(n-1)` -/
def P16881647354009332018.Spec : Prop :=
  ∀ n, P16881647354009332018.a n = A097539 (n + 1)

end A097539

/-! ## A097539.P9936499454116582797

`record[A057033(2*(n+1))-2]`
-/

namespace A097539.P9936499454116582797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057033 (2 * (n + 1)) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097539.P9936499454116582797

namespace A097539

/-- `record[A057033(2*(n+1))-2]` -/
def P9936499454116582797.Spec : Prop :=
  ∀ n, P9936499454116582797.a n = A097539 (n + 1)

end A097539

/-! ## A097539.P1702162340900650940

`eq[and(2, n), A000005(n+2)]-2`
-/

namespace A097539.P1702162340900650940
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - 2

end

end A097539.P1702162340900650940

namespace A097539

/-- `eq[and(2, n), A000005(n+2)]-2` -/
def P1702162340900650940.Spec : Prop :=
  ∀ n, P1702162340900650940.a n = A097539 (n + 1)

end A097539

/-! ## A097539.P14876386736412425390

`4*eq[2, A000005(4*n+1)]-3`
-/

namespace A097539.P14876386736412425390
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (4 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - 3

end

end A097539.P14876386736412425390

namespace A097539

/-- `4*eq[2, A000005(4*n+1)]-3` -/
def P14876386736412425390.Spec : Prop :=
  ∀ n, P14876386736412425390.a n = A097539 (n + 1)

end A097539

/-! ## A097539.P2281254376743600133

`eq[n+3, A000010(and(2, n+2)²+n)]`
-/

namespace A097539.P2281254376743600133
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (Nat.land 2 (n + 2) ^ 2 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097539.P2281254376743600133

namespace A097539

/-- `eq[n+3, A000010(and(2, n+2)²+n)]` -/
def P2281254376743600133.Spec : Prop :=
  ∀ n, (P2281254376743600133.a n : ℤ) = A097539 (n + 1)

end A097539

/-! ## A097539.P16614116828477709608

`eq[n+3, A000010(and(2, n+1)+n+2)]`
-/

namespace A097539.P16614116828477709608
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (Nat.land 2 (n + 1) + (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097539.P16614116828477709608

namespace A097539

/-- `eq[n+3, A000010(and(2, n+1)+n+2)]` -/
def P16614116828477709608.Spec : Prop :=
  ∀ n, (P16614116828477709608.a n : ℤ) = A097539 (n + 1)

end A097539

/-!
# A097542: a(n) = Sum_{k=1..2*n-1} J(4*n,k)*k, where J(i,j) is the Jacobi symbol.

The programs for A097542, there is no canonical definition to state claims against.
-/

/-! ## A097542.P7330024895766454114

`A097541(2*(1+n))`
-/

namespace A097542.P7330024895766454114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097541 (2 * (1 + n))

end

end A097542.P7330024895766454114

/-!
# A097544: Sum_{k=1..2n-1} J(4*n,k)*k^2, where J(i,j) is the Jacobi symbol.

The programs for A097544, there is no canonical definition to state claims against.
-/

/-! ## A097544.P11918762166597209262

`A097543(2*(n+1))`
-/

namespace A097544.P11918762166597209262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097543 (2 * (n + 1))

end

end A097544.P11918762166597209262

/-!
# A097547: a(n) = n^(2^n).

The programs for A097547, the canonical program `A097547.P15178310136394932174` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097547 has offset 0).

The definition of A097547 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^2^n` (program `A097547.P15178310136394932174`, by `A097547.P15178310136394932174.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097547.P15178310136394932174

`n^2^n`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097547

/-- `n^2^n` -/
def P15178310136394932174.Spec : Prop :=
  ∀ n, (P15178310136394932174.a n : ℤ) = A097547 n

theorem P15178310136394932174.correct : P15178310136394932174.Spec := by
  intro n
  simp only [A097547]

end A097547

/-!
# A097550: Number of positive words of length n in the monoid Br_3 of positive braids on 4 strands.

The programs for A097550, the canonical program `A097550.P6935689270028629698` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097550 has offset 0).

The definition of A097550 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097550.P6935689270028629698

`ogf((1+x^2)/(1-3x+2x^2-x^3))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097550

/-- `ogf((1+x^2)/(1-3x+2x^2-x^3))` -/
def P6935689270028629698.Spec : Prop :=
  ∀ n, P6935689270028629698.a n = A097550 n

theorem P6935689270028629698.correct : P6935689270028629698.Spec := by
  intro n
  simp only [A097550]

end A097550

/-! ## A097550.P2845546144587948553

`3*a(n-1)-2*a(n-2)+a(n-3)` with `a(0)=1, a(1)=3, a(2)=8`
-/

namespace A097550.P2845546144587948553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 8] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2) + a (n - 3)

end

end A097550.P2845546144587948553

namespace A097550

/-- `3*a(n-1)-2*a(n-2)+a(n-3)` -/
def P2845546144587948553.Spec : Prop :=
  ∀ n, P2845546144587948553.a n = A097550 n

/-- Found by the tactic `generating_function`. -/
theorem P2845546144587948553.correct : P2845546144587948553.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097550, Nat.add_sub_cancel, A097550.P2845546144587948553.a, A097550.P6935689270028629698.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097550

/-! ## A097550.P6207315326763900277

`A084338(1+3*n)`
-/

namespace A097550.P6207315326763900277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084338 (1 + 3 * n)

end

end A097550.P6207315326763900277

namespace A097550

/-- `A084338(1+3*n)` -/
def P6207315326763900277.Spec : Prop :=
  ∀ n, P6207315326763900277.a n = A097550 n

end A097550

/-! ## A097550.P15389276625850363197

`A159329(n)-A159347(n)`
-/

namespace A097550.P15389276625850363197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159329 n - A159347 n

end

end A097550.P15389276625850363197

namespace A097550

/-- `A159329(n)-A159347(n)` -/
def P15389276625850363197.Spec : Prop :=
  ∀ n, P15389276625850363197.a n = A097550 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15389276625850363197.correct : P15389276625850363197.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097550, Nat.add_sub_cancel, A097550.P15389276625850363197.a, A097550.P6935689270028629698.a, A159329, A159329.P12453220821871767599.a, A159347, A159347.P5324079294090841476.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, 1] [1, -3, 2, -1] [1] [1, -3, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [2, -2, 1, 2, -1] [1, -3, 2, -1] [1] [1, -3, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097550

/-! ## A097550.P15661922100295288051

`A159330(n)-A159348(n)`
-/

namespace A097550.P15661922100295288051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159330 n - A159348 n

end

end A097550.P15661922100295288051

namespace A097550

/-- `A159330(n)-A159348(n)` -/
def P15661922100295288051.Spec : Prop :=
  ∀ n, P15661922100295288051.a n = A097550 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15661922100295288051.correct : P15661922100295288051.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097550, Nat.add_sub_cancel, A097550.P15661922100295288051.a, A097550.P6935689270028629698.a, A159330, A159330.P300977842450147509.a, A159348, A159348.P12820908986681061517.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, 1] [1, -3, 2, -1] [1] [1, -3, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097550

/-! ## A097550.P14036201182934279608

`A159331(n)-A159349(n)`
-/

namespace A097550.P14036201182934279608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159331 n - A159349 n

end

end A097550.P14036201182934279608

namespace A097550

/-- `A159331(n)-A159349(n)` -/
def P14036201182934279608.Spec : Prop :=
  ∀ n, P14036201182934279608.a n = A097550 n

/-- Found by the tactic `unfold_references`. -/
theorem P14036201182934279608.correct : P14036201182934279608.Spec := by
  intro n
  simp only [A097550, Nat.add_sub_cancel, A097550.P14036201182934279608.a, A097550.P6935689270028629698.a, A159331, A159331.P2025219793887168336.a, A159349, A159349.P16127559482196554441.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097550

/-! ## A097550.P7924401587804211281

`A159334(n)-A159350(n)`
-/

namespace A097550.P7924401587804211281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159334 n - A159350 n

end

end A097550.P7924401587804211281

namespace A097550

/-- `A159334(n)-A159350(n)` -/
def P7924401587804211281.Spec : Prop :=
  ∀ n, P7924401587804211281.a n = A097550 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7924401587804211281.correct : P7924401587804211281.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097550, Nat.add_sub_cancel, A097550.P7924401587804211281.a, A097550.P6935689270028629698.a, A159334, A159334.P5931310929522797128.a, A159350, A159350.P8992939901403246150.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 0, 1] [1, -3, 2, -1] [1, -3, 3, -4, 2, -1] [1, -6, 14, -20, 23, -18, 11, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [2, -2, 3, 0, 1] [1, -3, 3, -4, 2, -1] [1, -3, 2, -1] [1, -6, 14, -20, 23, -18, 11, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097550

/-! ## A097550.P8999773529346497999

`A052921(n+1)-A034943(n)`
-/

namespace A097550.P8999773529346497999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052921 (n + 1) - A034943 n

end

end A097550.P8999773529346497999

namespace A097550

/-- `A052921(n+1)-A034943(n)` -/
def P8999773529346497999.Spec : Prop :=
  ∀ n, P8999773529346497999.a n = A097550 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8999773529346497999.correct : P8999773529346497999.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097550, Nat.add_sub_cancel, A097550.P8999773529346497999.a, A097550.P6935689270028629698.a, A034943, A034943.P7979161656748620110.a, A052921, A052921.P10942325696102487285.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, 1] [1, -3, 2, -1] [1] [1, -3, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1] [1, -3, 2, -1] [1] [1, -3, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097550

/-! ## A097550.P7653938349806780547

`A159328(n)-A034943(n+1)`
-/

namespace A097550.P7653938349806780547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159328 n - A034943 (n + 1)

end

end A097550.P7653938349806780547

namespace A097550

/-- `A159328(n)-A034943(n+1)` -/
def P7653938349806780547.Spec : Prop :=
  ∀ n, P7653938349806780547.a n = A097550 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7653938349806780547.correct : P7653938349806780547.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097550] [A097550.P7653938349806780547.a, A097550.P6935689270028629698.a] [A034943, A034943.P7979161656748620110.a, A159328, A159328.P6853743607200588841.a]

end A097550

/-! ## A097550.P3645732062474325072

`A181984(n+1)-A052921(n)`
-/

namespace A097550.P3645732062474325072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181984 (n + 1) - A052921 n

end

end A097550.P3645732062474325072

namespace A097550

/-- `A181984(n+1)-A052921(n)` -/
def P3645732062474325072.Spec : Prop :=
  ∀ n, P3645732062474325072.a n = A097550 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3645732062474325072.correct : P3645732062474325072.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097550] [A097550.P3645732062474325072.a, A097550.P6935689270028629698.a] [A052921, A052921.P10942325696102487285.a, A181984, A181984.P13479675070080437777.a, A034943, A034943.P7979161656748620110.a]

end A097550

/-! ## A097550.P1036397104653912332

`Δ[A034943(n)]+Δ[A181984(n)]`
-/

namespace A097550.P1036397104653912332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034943 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181984 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (f2 (n + 1) - f2 n)

end

end A097550.P1036397104653912332

namespace A097550

/-- `Δ[A034943(n)]+Δ[A181984(n)]` -/
def P1036397104653912332.Spec : Prop :=
  ∀ n, P1036397104653912332.a n = A097550 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1036397104653912332.correct : P1036397104653912332.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097550] [A097550.P1036397104653912332.f1, A097550.P1036397104653912332.f2, A097550.P1036397104653912332.a, A097550.P6935689270028629698.a] [A034943, A034943.P7979161656748620110.a, A181984, A181984.P13479675070080437777.a]

end A097550

/-! ## A097550.P4547304970045069889

`A034943(n+2)+Δ[A034943(n+1)]`
-/

namespace A097550.P4547304970045069889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034943 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034943 (n + 2) + (f1 (n + 1) - f1 n)

end

end A097550.P4547304970045069889

namespace A097550

/-- `A034943(n+2)+Δ[A034943(n+1)]` -/
def P4547304970045069889.Spec : Prop :=
  ∀ n, P4547304970045069889.a n = A097550 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4547304970045069889.correct : P4547304970045069889.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097550, Nat.add_sub_cancel, A097550.P4547304970045069889.f1, A097550.P4547304970045069889.a, A097550.P6935689270028629698.a, A034943, A034943.P7979161656748620110.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, 1] [1, -3, 2, -1] [1] [1, -3, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097550

/-! ## A097550.P17904554182001094904

`A134816(3*n+1)+A007307(3*n)`
-/

namespace A097550.P17904554182001094904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134816 (3 * n + 1) + A007307 (3 * n)

end

end A097550.P17904554182001094904

namespace A097550

/-- `A134816(3*n+1)+A007307(3*n)` -/
def P17904554182001094904.Spec : Prop :=
  ∀ n, P17904554182001094904.a n = A097550 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17904554182001094904.correct : P17904554182001094904.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097550] [A097550.P17904554182001094904.a, A097550.P6935689270028629698.a] [A007307, A007307.P1862521173156794449.a, A134816, A134816.P8825365697420007670.a]

end A097550

/-! ## A097550.P12661644214657962927

`A182097(A016777(n))+A181984(n)`
-/

namespace A097550.P12661644214657962927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182097 (A016777 n).toNat + A181984 n

end

end A097550.P12661644214657962927

namespace A097550

/-- `A182097(A016777(n))+A181984(n)` -/
def P12661644214657962927.Spec : Prop :=
  ∀ n, P12661644214657962927.a n = A097550 n

end A097550

/-! ## A097550.P17978833014925475479

`A181984(n)+A181984(n)-A034943(n+1)`
-/

namespace A097550.P17978833014925475479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181984 n + (A181984 n - A034943 (n + 1))

end

end A097550.P17978833014925475479

namespace A097550

/-- `A181984(n)+A181984(n)-A034943(n+1)` -/
def P17978833014925475479.Spec : Prop :=
  ∀ n, P17978833014925475479.a n = A097550 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17978833014925475479.correct : P17978833014925475479.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097550] [A097550.P17978833014925475479.a, A097550.P6935689270028629698.a] [A034943, A034943.P7979161656748620110.a, A181984, A181984.P13479675070080437777.a]

end A097550

/-! ## A097550.P2026593811215898821

`A034943(n+1)+A095263(n+1)-A034943(n)`
-/

namespace A097550.P2026593811215898821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034943 (n + 1) + (A095263 (n + 1) - A034943 n)

end

end A097550.P2026593811215898821

namespace A097550

/-- `A034943(n+1)+A095263(n+1)-A034943(n)` -/
def P2026593811215898821.Spec : Prop :=
  ∀ n, P2026593811215898821.a n = A097550 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2026593811215898821.correct : P2026593811215898821.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097550, Nat.add_sub_cancel, A097550.P2026593811215898821.a, A097550.P6935689270028629698.a, A034943, A034943.P7979161656748620110.a, A095263, A095263.P8832766277265287307.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, 1] [1, -3, 2, -1] [1] [1, -3, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097550

/-! ## A097550.P752166172399924560

`A023434(3*n)+A052954(3*n)-A000931(3*n)`
-/

namespace A097550.P752166172399924560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023434 (3 * n) + (A052954 (3 * n) - A000931 (3 * n))

end

end A097550.P752166172399924560

namespace A097550

/-- `A023434(3*n)+A052954(3*n)-A000931(3*n)` -/
def P752166172399924560.Spec : Prop :=
  ∀ n, P752166172399924560.a n = A097550 n

end A097550

/-! ## A097550.P7824532169566815984

`floor(A159340(n+1)/2)`
-/

namespace A097550.P7824532169566815984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A159340 (n + 1) : ℚ) / 2⌋

end

end A097550.P7824532169566815984

namespace A097550

/-- `floor(A159340(n+1)/2)` -/
def P7824532169566815984.Spec : Prop :=
  ∀ n, P7824532169566815984.a n = A097550 n

end A097550

/-! ## A097550.P16250542894728812938

`Δ[A181984(n)+A034943(n)]`
-/

namespace A097550.P16250542894728812938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181984 n + A034943 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097550.P16250542894728812938

namespace A097550

/-- `Δ[A181984(n)+A034943(n)]` -/
def P16250542894728812938.Spec : Prop :=
  ∀ n, P16250542894728812938.a n = A097550 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16250542894728812938.correct : P16250542894728812938.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097550] [A097550.P16250542894728812938.f1, A097550.P16250542894728812938.a, A097550.P6935689270028629698.a] [A034943, A034943.P7979161656748620110.a, A181984, A181984.P13479675070080437777.a]

end A097550

/-! ## A097550.P9691632813861718159

`A136305(n)-A181984(n+1)`
-/

namespace A097550.P9691632813861718159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136305 n - A181984 (n + 1)

end

end A097550.P9691632813861718159

namespace A097550

/-- `A136305(n)-A181984(n+1)` -/
def P9691632813861718159.Spec : Prop :=
  ∀ n, P9691632813861718159.a n = A097550 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9691632813861718159.correct : P9691632813861718159.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097550] [A097550.P9691632813861718159.a, A097550.P6935689270028629698.a] [A136305, A136305.P1688726428976492828.a, A181984, A181984.P13479675070080437777.a, A034943, A034943.P7979161656748620110.a]

end A097550

/-!
# A097551: Number of positive words of length n in the monoid Br_4 of positive braids on 5 strands.

The programs for A097551, the canonical program `A097551.P3330985739800114986` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097551 has offset 0).

The definition of A097551 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097551.P3330985739800114986

`ogf((1+2x^2+x^4)/(1-4x+5x^2-5x^3+3x^4-x^5))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097551

/-- `ogf((1+2x^2+x^4)/(1-4x+5x^2-5x^3+3x^4-x^5))` -/
def P3330985739800114986.Spec : Prop :=
  ∀ n, P3330985739800114986.a n = A097551 n

theorem P3330985739800114986.correct : P3330985739800114986.Spec := by
  intro n
  simp only [A097551]

end A097551

/-! ## A097551.P10224388334894078797

`A048473(n)-A139251(∑[floor(8^(n-1))])`
-/

namespace A097551.P10224388334894078797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(8 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048473 n - A139251 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A097551.P10224388334894078797

namespace A097551

/-- `A048473(n)-A139251(∑[floor(8^(n-1))])` -/
def P10224388334894078797.Spec : Prop :=
  ∀ n, P10224388334894078797.a n = A097551 n

end A097551

/-!
# A097552: Number of positive words of length n in the monoid Br_5 of positive braids on 6 strands.

The programs for A097552, the canonical program `A097552.P8144297795124332363` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097552 has offset 0).

The definition of A097552 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097552.P8144297795124332363

`ogf((1+3x^2+3x^4+x^6)/(1-5x+8x^2-7x^3+4x^4-x^5))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097552

/-- `ogf((1+3x^2+3x^4+x^6)/(1-5x+8x^2-7x^3+4x^4-x^5))` -/
def P8144297795124332363.Spec : Prop :=
  ∀ n, P8144297795124332363.a n = A097552 n

theorem P8144297795124332363.correct : P8144297795124332363.Spec := by
  intro n
  simp only [A097552]

end A097552

/-! ## A097552.P13360950381845556828

`∑[A008776(n)-A026834(A255631(n))]`
-/

namespace A097552.P13360950381845556828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008776 n - A026834 (A255631 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097552.P13360950381845556828

namespace A097552

/-- `∑[A008776(n)-A026834(A255631(n))]` -/
def P13360950381845556828.Spec : Prop :=
  ∀ n, P13360950381845556828.a n = A097552 n

end A097552

/-!
# A097553: Number of positive words of length n in the monoid Br_6 of positive braids on 7 strands.

The programs for A097553, the canonical program `A097553.P1150277095235214458` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097553 has offset 0).

The definition of A097553 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097553.P1150277095235214458

`ogf((1+4x^2+6x^4+4x^6+x^8)/(1-6x+13x^2-17x^3+17x^4-11x^5+5x^6-x^7))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097553

/-- `ogf((1+4x^2+6x^4+4x^6+x^8)/(1-6x+13x^2-17x^3+17x^4-11x^5+5x^6-x^7))` -/
def P1150277095235214458.Spec : Prop :=
  ∀ n, P1150277095235214458.a n = A097553 n

theorem P1150277095235214458.correct : P1150277095235214458.Spec := by
  intro n
  simp only [A097553]

end A097553

/-! ## A097553.P17411667283236428227

`A335473(2*(n+1))-A352517(A108976(2*(n+2)))`
-/

namespace A097553.P17411667283236428227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335473 (2 * (n + 1)) - A352517 (A108976 (2 * (n + 2))).toNat

end

end A097553.P17411667283236428227

namespace A097553

/-- `A335473(2*(n+1))-A352517(A108976(2*(n+2)))` -/
def P17411667283236428227.Spec : Prop :=
  ∀ n, P17411667283236428227.a n = A097553 n

end A097553

/-!
# A097554: Number of positive words of length n in the monoid Br_7 of positive braids on 8 strands.

The programs for A097554, the canonical program `A097554.P16510154969029917801` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097554 has offset 0).

The definition of A097554 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097554.P16510154969029917801

`ogf((1+5x^2+10x^4+10x^6+5x^8+x^10)/(1-7x+18x^2-25x^3+24x^4-15x^5+6x^6-x^7))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097554

/-- `ogf((1+5x^2+10x^4+10x^6+5x^8+x^10)/(1-7x+18x^2-25x^3+24x^4-15x^5+6x^6-x^7))` -/
def P16510154969029917801.Spec : Prop :=
  ∀ n, P16510154969029917801.a n = A097554 n

theorem P16510154969029917801.correct : P16510154969029917801.Spec := by
  intro n
  simp only [A097554]

end A097554

/-!
# A097555: Number of positive words of length n in the monoid Br_8 of positive braids on 9 strands.

The programs for A097555, the canonical program `A097555.P1128851904776066285` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097555 has offset 0).

The definition of A097555 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097555.P1128851904776066285

`ogf((1+6x^2+15x^4+20x^6+15x^8+6x^10+x^12)/(1-8x+25x^2-45x^3+59x^4-57x^5+41x^6-21x^7+7x^8-x^9))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097555

/-- `ogf((1+6x^2+15x^4+20x^6+15x^8+6x^10+x^12)/(1-8x+25x^2-45x^3+59x^4-57x^5+41x^6-21x^7+7x^8-x^9))` -/
def P1128851904776066285.Spec : Prop :=
  ∀ n, P1128851904776066285.a n = A097555 n

theorem P1128851904776066285.correct : P1128851904776066285.Spec := by
  intro n
  simp only [A097555]

end A097555

/-!
# A097556: Number of positive words of length n in the monoid Br_9 of positive braids on 10 strands.

The programs for A097556, the canonical program `A097556.P9977149105336911445` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097556 has offset 0).

The definition of A097556 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097556.P9977149105336911445

`ogf((1+7x^2+21x^4+35x^6+35x^8+21x^10+7x^12+x^14)/(1-9x+32x^2-63x^3+84x^4-81x^5+56x^6-27x^7+8x^8-x^9))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097556

/-- `ogf((1+7x^2+21x^4+35x^6+35x^8+21x^10+7x^12+x^14)/(1-9x+32x^2-63x^3+84x^4-81x^5+56x^6-27x^7+8x^8-x^9))` -/
def P9977149105336911445.Spec : Prop :=
  ∀ n, P9977149105336911445.a n = A097556 n

theorem P9977149105336911445.correct : P9977149105336911445.Spec := by
  intro n
  simp only [A097556]

end A097556

/-!
# A097557: a(n+1) = a(n) + number of nonprimes so far; a(1) = 1.

The programs for A097557, there is no canonical definition to state claims against.
-/

/-! ## A097557.P15397493804867142902

`∑[∑[A144611(A051013(n))]]`
-/

namespace A097557.P15397493804867142902
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144611 (A051013 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097557.P15397493804867142902

/-! ## A097557.P5087691143823311407

`∑[∑[A033182(n+6)]-A185284(2*n+1)]`
-/

namespace A097557.P5087691143823311407
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033182 (n + 6)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A185284 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097557.P5087691143823311407

/-! ## A097557.P11211460748516363915

`∑[∑[A267056(A005537(n+1))]]`
-/

namespace A097557.P11211460748516363915
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267056 (A005537 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097557.P11211460748516363915

/-! ## A097557.P4663819185391870699

`A261133(A105343(n))`
-/

namespace A097557.P4663819185391870699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261133 (A105343 n).toNat

end

end A097557.P4663819185391870699

/-!
# A097558: Sum{k=1 to oo} a(k)/k^r = sqrt(zeta(r) -3/4) +1/2.

The programs for A097558, there is no canonical definition to state claims against.
-/

/-! ## A097558.P8799624561345693064

`A356098(floor(∏{e}[n+1, #+1]/2)*∏{e}[n+1, 2*#+1])`
-/

namespace A097558.P8799624561345693064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356098 (⌊((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℚ) / 2⌋ * ((∏ p ∈ Nat.primeFactors (f2 n), (2 * Nat.factorization (f2 n) p + 1) : ℕ) : ℤ)).toNat

end

end A097558.P8799624561345693064

/-! ## A097558.P2338587958011877194

`A345416(A293514(n+1))`
-/

namespace A097558.P2338587958011877194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345416 (A293514 (n + 1)).toNat

end

end A097558.P2338587958011877194

/-! ## A097558.P2155191687532500660

`A342682(A063647(n+1)!)`
-/

namespace A097558.P2155191687532500660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342682 (Nat.factorial (A063647 (n + 1)).toNat)

end

end A097558.P2155191687532500660

/-! ## A097558.P12437110208985597659

`1-A127771(A347464(n+1))`
-/

namespace A097558.P12437110208985597659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A127771 (A347464 (n + 1)).toNat

end

end A097558.P12437110208985597659

/-! ## A097558.P11589313578438952117

`A203827(A273013(n+1)+7)`
-/

namespace A097558.P11589313578438952117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203827 (A273013 (n + 1) + 7).toNat

end

end A097558.P11589313578438952117

/-!
# A097563: Least integer that can be written as a sum of zero or more distinct squares in exactly n ways, or -1 if no such number exists.

The programs for A097563, there is no canonical definition to state claims against.
-/

/-! ## A097563.P10828943100899940137

`fo[A033461(n)]`
-/

namespace A097563.P10828943100899940137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033461 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A097563.P10828943100899940137

/-!
# A097564: a(n) = (a(n-1) mod 2)*a(n-1) + a(n-2) with a(0)=0, a(1)=1.

The programs for A097564, the canonical program `A097564.P6843869044627785215` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097564 has offset 0).

The definition of A097564 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)%2*a(n-1)+a(n-2)` (program `A097564.P6843869044627785215`, by `A097564.P6843869044627785215.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097564.P7007851749628662406

`2*a(n-3)+a(n-6)` with `a(0)=0, a(1)=1, a(2)=1, a(3)=2, a(4)=1, a(5)=3`
-/

namespace A097564.P7007851749628662406
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1, 2, 1, 3] fun n a =>
  2 * a (n - 3) + a (n - 6)

end

end A097564.P7007851749628662406

namespace A097564

/-- `2*a(n-3)+a(n-6)` -/
def P7007851749628662406.Spec : Prop :=
  ∀ n, (P7007851749628662406.a n : ℤ) = A097564 n

end A097564

/-! ## A097564.P6843869044627785215

`a(n-1)%2*a(n-1)+a(n-2)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097564

/-- `a(n-1)%2*a(n-1)+a(n-2)` -/
def P6843869044627785215.Spec : Prop :=
  ∀ n, (P6843869044627785215.a n : ℤ) = A097564 n

theorem P6843869044627785215.correct : P6843869044627785215.Spec := by
  intro n
  simp only [A097564]

end A097564

/-! ## A097564.P3887671945175409714

`ogf((x+x^2+2x^3-x^4+x^5)/(1-2x^3-x^6))`
-/

namespace A097564.P3887671945175409714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 2, -1, 1] [1, 0, 0, -2, 0, 0, -1] n

end

end A097564.P3887671945175409714

namespace A097564

/-- `ogf((x+x^2+2x^3-x^4+x^5)/(1-2x^3-x^6))` -/
def P3887671945175409714.Spec : Prop :=
  ∀ n, P3887671945175409714.a n = A097564 n

end A097564

/-! ## A097564.P18406682787906278279

`lcm(2, a(n-1))+a(n-2)-a(n-1)` with `a(0)=0, a(1)=1`
-/

namespace A097564.P18406682787906278279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (Int.lcm 2 (a (n - 1)) : ℤ) + (a (n - 2) - a (n - 1))

end

end A097564.P18406682787906278279

namespace A097564

/-- `lcm(2, a(n-1))+a(n-2)-a(n-1)` -/
def P18406682787906278279.Spec : Prop :=
  ∀ n, P18406682787906278279.a n = A097564 n

end A097564

/-! ## A097564.P16643897713557375641

`A249576(A061800(n)+1)`
-/

namespace A097564.P16643897713557375641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249576 (A061800 n + 1).toNat

end

end A097564.P16643897713557375641

namespace A097564

/-- `A249576(A061800(n)+1)` -/
def P16643897713557375641.Spec : Prop :=
  ∀ n, P16643897713557375641.a n = A097564 n

end A097564

/-! ## A097564.P16122903443835083750

`A116560(A020735(n+2))-A116560(2*n+1)`
-/

namespace A097564.P16122903443835083750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116560 (A020735 (n + 2)).toNat - A116560 (2 * n + 1)

end

end A097564.P16122903443835083750

namespace A097564

/-- `A116560(A020735(n+2))-A116560(2*n+1)` -/
def P16122903443835083750.Spec : Prop :=
  ∀ n, P16122903443835083750.a n = A097564 n

end A097564

/-! ## A097564.P15588198068276800816

`Δ[A249576(n+1)+A249576(n+4)]`
-/

namespace A097564.P15588198068276800816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249576 (n + 1) + A249576 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097564.P15588198068276800816

namespace A097564

/-- `Δ[A249576(n+1)+A249576(n+4)]` -/
def P15588198068276800816.Spec : Prop :=
  ∀ n, P15588198068276800816.a n = A097564 n

end A097564

/-!
# A097565: a(0) = 0, a(1) = 1, a(n) = (a(n-1) mod F(n))*a(n-1) + a(n-2) for n > 2 where F(n) is the n-th Fibonacci number.

The programs for A097565, the canonical program `A097565.P6992040740427793631` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097565 has offset 0).

The definition of A097565 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)%A000045(n)*a(n-1)+a(n-2)` (program `A097565.P6992040740427793631`, by `A097565.P6992040740427793631.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097565.P6992040740427793631

`a(n-1)%A000045(n)*a(n-1)+a(n-2)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A097565

/-- `a(n-1)%A000045(n)*a(n-1)+a(n-2)` -/
def P6992040740427793631.Spec : Prop :=
  ∀ n, P6992040740427793631.a n = A097565 n

theorem P6992040740427793631.correct : P6992040740427793631.Spec := by
  intro n
  simp only [A097565]

end A097565

/-! ## A097565.P5852656069420523929

`A085857(or(A082237(n+1), A270890(3*n+1)))`
-/

namespace A097565.P5852656069420523929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085857 (Int.lor (A082237 (n + 1)) (A270890 (3 * n + 1))).toNat

end

end A097565.P5852656069420523929

namespace A097565

/-- `A085857(or(A082237(n+1), A270890(3*n+1)))` -/
def P5852656069420523929.Spec : Prop :=
  ∀ n, P5852656069420523929.a n = A097565 n

end A097565

/-!
# A097566: Number of partitions p of n for which Odd(p) = Odd(p') (mod 4), where p' is the conjugate of p.

The programs for A097566, there is no canonical definition to state claims against.
-/

/-! ## A097566.P6664969404297350510

`(A000041(n)+A085261(n))/2`
-/

namespace A097566.P6664969404297350510
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000041 n + A085261 n : ℚ) / 2

end

end A097566.P6664969404297350510

/-! ## A097566.P5168855050693460987

`A085261(n)+2*A190101(n)`
-/

namespace A097566.P5168855050693460987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085261 n + 2 * A190101 n

end

end A097566.P5168855050693460987

/-! ## A097566.P9332184086022635093

`A000041(n)-2*A190101(n)`
-/

namespace A097566.P9332184086022635093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - 2 * A190101 n

end

end A097566.P9332184086022635093

/-! ## A097566.P10607839029718871267

`∑[A002865(n)]-2*A190101(n)`
-/

namespace A097566.P10607839029718871267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2 * A190101 n

end

end A097566.P10607839029718871267

/-! ## A097566.P16291599379071343372

`sqrt(A001255(n))-2*A190101(n)`
-/

namespace A097566.P16291599379071343372
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001255 n : ℝ) - (2 * A190101 n : ℝ)

end

end A097566.P16291599379071343372

/-!
# A097567: T(n,k)= count of partitions p such that Abs( Odd(p)-Odd(p') ) = k, where p' is the transpose of p and Odd(p) counts the odd elements in p. Related to Stanley's 'f'.

The programs for A097567, there is no canonical definition to state claims against.
-/

/-! ## A097567.P9951506526790856727

`A052173(n)*A163351(A260361(n))`
-/

namespace A097567.P9951506526790856727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052173 n * A163351 (A260361 n).toNat

end

end A097567.P9951506526790856727

/-! ## A097567.P2021979668339472220

`C(A048996(n), A199898(A048986(n+1)))`
-/

namespace A097567.P2021979668339472220
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A048996 n).toNat (A199898 (A048986 (n + 1)).toNat).toNat

end

end A097567.P2021979668339472220

/-! ## A097567.P15679163154234205755

`and(A000001(A208567(n+2)), A204890(n+1))`
-/

namespace A097567.P15679163154234205755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000001 (A208567 (n + 2)).toNat) (A204890 (n + 1))

end

end A097567.P15679163154234205755

/-!
# A097569: Right-truncatable Harshad numbers (zeros not permitted).

The programs for A097569, there is no canonical definition to state claims against.
-/

/-! ## A097569.P12949587280168873058

`A185284(A332579(n))+A097518(n+1)`
-/

namespace A097569.P12949587280168873058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 (A332579 n).toNat + A097518 (n + 1)

end

end A097569.P12949587280168873058

/-!
# A097571: Numbers n such that triangular number t(n) (see A000217) = n(n+1)/2 is a product of three consecutive integers.

The programs for A097571, there is no canonical definition to state claims against.
-/

/-! ## A097571.P18157638699613587595

`row(A001219(n+1))`
-/

namespace A097571.P18157638699613587595
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A001219 (n + 1)).toNat

end

end A097571.P18157638699613587595

/-!
# A097572: Numerator of f(n) where f(1) = 1, f(n+1) = n^2/f(n) + f(n)/n^2 + 2.

The programs for A097572, there is no canonical definition to state claims against.
-/

/-! ## A097572.P626749788198321788

`A233278(A334254(n)+A094578(n))²`
-/

namespace A097572.P626749788198321788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233278 (A334254 n + A094578 n).toNat ^ 2

end

end A097572.P626749788198321788

/-!
# A097573: Denominator of f(n) where f(1) = 1, f(n+1) = n^2/f(n) + f(n)/n^2 + 2.

The programs for A097573, there is no canonical definition to state claims against.
-/

/-! ## A097573.P14665675918188751414

`∏[A105607(round(n!/2))²]`
-/

namespace A097573.P14665675918188751414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105607 (SequenceMachineLib.roundAway ((Nat.factorial n : ℚ) / 2)).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A097573.P14665675918188751414

/-!
# A097575: A 2 X 2 matrix Fibonacci sequence.

The programs for A097575, the canonical program `A097575.P9353994462816053905` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097575 has offset 0).

The definition of A097575 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097575.P9353994462816053905

`a(n-4)+a(n-8)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2, a(4)=1, a(5)=2, a(6)=2, a(7)=3`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097575

/-- `a(n-4)+a(n-8)` -/
def P9353994462816053905.Spec : Prop :=
  ∀ n, (P9353994462816053905.a n : ℤ) = A097575 n

theorem P9353994462816053905.correct : P9353994462816053905.Spec := by
  intro n
  simp only [A097575]

end A097575

/-! ## A097575.P1472755017486432945

`A103610(2*n+9)`
-/

namespace A097575.P1472755017486432945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103610 (2 * n + 9)

end

end A097575.P1472755017486432945

namespace A097575

/-- `A103610(2*n+9)` -/
def P1472755017486432945.Spec : Prop :=
  ∀ n, P1472755017486432945.a n = A097575 n

end A097575

/-! ## A097575.P9302135033303202915

`A000045(n+3-∑[log2(gcd(4, n))])`
-/

namespace A097575.P9302135033303202915
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd 4 n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.roundAway ((n + 3 : ℝ) - ∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A097575.P9302135033303202915

namespace A097575

/-- `A000045(n+3-∑[log2(gcd(4, n))])` -/
def P9302135033303202915.Spec : Prop :=
  ∀ n, P9302135033303202915.a n = A097575 n

end A097575

/-! ## A097575.P18312980271907330398

`A001611(2*n+1-A047344(n+1))-1`
-/

namespace A097575.P18312980271907330398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 ((2 * n + 1 : ℤ) - A047344 (n + 1)).toNat - 1

end

end A097575.P18312980271907330398

namespace A097575

/-- `A001611(2*n+1-A047344(n+1))-1` -/
def P18312980271907330398.Spec : Prop :=
  ∀ n, P18312980271907330398.a n = A097575 n

end A097575

/-! ## A097575.P853438390710416453

`A097637(4*n+2)`
-/

namespace A097575.P853438390710416453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097637 (4 * n + 2)

end

end A097575.P853438390710416453

namespace A097575

/-- `A097637(4*n+2)` -/
def P853438390710416453.Spec : Prop :=
  ∀ n, P853438390710416453.a n = A097575 n

end A097575

/-! ## A097575.P15877764755291143453

`A104762(A166515(n+1))`
-/

namespace A097575.P15877764755291143453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104762 (A166515 (n + 1)).toNat

end

end A097575.P15877764755291143453

namespace A097575

/-- `A104762(A166515(n+1))` -/
def P15877764755291143453.Spec : Prop :=
  ∀ n, P15877764755291143453.a n = A097575 n

end A097575

/-!
# A097576: A 2 X 2 matrix version of A005185: Hofstadter's sequence.

The programs for A097576, there is no canonical definition to state claims against.
-/

/-! ## A097576.P17806186739999654658

`A097865(A055264(n))`
-/

namespace A097576.P17806186739999654658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097865 (A055264 n).toNat

end

end A097576.P17806186739999654658

/-!
# A097578: a(n) = (2*n+1)*2^floor((n+1)/2).

The programs for A097578, the canonical program `A097578.P11091662220531960434` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097578 has offset 0).

The definition of A097578 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097578.P11091662220531960434

`(2*n+1)*2^floor((n+1)/2)`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097578

/-- `(2*n+1)*2^floor((n+1)/2)` -/
def P11091662220531960434.Spec : Prop :=
  ∀ n, P11091662220531960434.a n = (A097578 n : ℚ)

end A097578

/-! ## A097578.P10134836965122088133

`ogf((1+6x+6x^2+4x^3)/(1-4x^2+4x^4))`
-/

namespace A097578.P10134836965122088133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, 6, 4] [1, 0, -4, 0, 4] n

end

end A097578.P10134836965122088133

namespace A097578

/-- `ogf((1+6x+6x^2+4x^3)/(1-4x^2+4x^4))` -/
def P10134836965122088133.Spec : Prop :=
  ∀ n, P10134836965122088133.a n = A097578 n

end A097578

/-! ## A097578.P5002399023533871330

`Δ[n²]*∏[1+n%2]`
-/

namespace A097578.P5002399023533871330
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n % 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * ((∏ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A097578.P5002399023533871330

namespace A097578

/-- `Δ[n²]*∏[1+n%2]` -/
def P5002399023533871330.Spec : Prop :=
  ∀ n, P5002399023533871330.a n = A097578 n

end A097578

/-! ## A097578.P4570858817359806745

`lcm(2^ceil(n/2), Δ[n²])`
-/

namespace A097578.P4570858817359806745
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌈(n : ℚ) / 2⌉ : ℤ))) ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A097578.P4570858817359806745

namespace A097578

/-- `lcm(2^ceil(n/2), Δ[n²])` -/
def P4570858817359806745.Spec : Prop :=
  ∀ n, (P4570858817359806745.a n : ℤ) = A097578 n

end A097578

/-! ## A097578.P600485729152599082

`(2*n+1)*∏[gcd(2, n+1)]`
-/

namespace A097578.P600485729152599082
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A097578.P600485729152599082

namespace A097578

/-- `(2*n+1)*∏[gcd(2, n+1)]` -/
def P600485729152599082.Spec : Prop :=
  ∀ n, (P600485729152599082.a n : ℤ) = A097578 n

end A097578

/-! ## A097578.P14882955634317930313

`(2*n+1)*∏[3-a(n-1)]` with `a(0)=1`
-/

namespace A097578.P14882955634317930313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  3 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A097578.P14882955634317930313

namespace A097578

/-- `(2*n+1)*∏[3-a(n-1)]` -/
def P14882955634317930313.Spec : Prop :=
  ∀ n, P14882955634317930313.a n = A097578 n

end A097578

/-! ## A097578.P16314748767978217722

`(2*n+1)*Δ[2*a(n-2)]` with `a(0)=3, a(1)=4`
-/

namespace A097578.P16314748767978217722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 4] fun n f1 =>
  2 * f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A097578.P16314748767978217722

namespace A097578

/-- `(2*n+1)*Δ[2*a(n-2)]` -/
def P16314748767978217722.Spec : Prop :=
  ∀ n, P16314748767978217722.a n = A097578 n

end A097578

/-! ## A097578.P17653428912910515039

`(2*n+1)*∑[2*a(n-2)]` with `a(0)=1, a(1)=1, a(2)=0`
-/

namespace A097578.P17653428912910515039
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 0] fun n f1 =>
  2 * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A097578.P17653428912910515039

namespace A097578

/-- `(2*n+1)*∑[2*a(n-2)]` -/
def P17653428912910515039.Spec : Prop :=
  ∀ n, (P17653428912910515039.a n : ℤ) = A097578 n

end A097578

/-! ## A097578.P13741770297243174799

`(2*n+1)/∏[(n+2)/lcm(2, n+2)]`
-/

namespace A097578.P13741770297243174799
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (Nat.lcm 2 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℚ) / (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A097578.P13741770297243174799

namespace A097578

/-- `(2*n+1)/∏[(n+2)/lcm(2, n+2)]` -/
def P13741770297243174799.Spec : Prop :=
  ∀ n, P13741770297243174799.a n = (A097578 n : ℚ)

end A097578

/-! ## A097578.P3916830308024608622

`abs(Δ[n²]*A152166(n))`
-/

namespace A097578.P3916830308024608622
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * A152166 n|

end

end A097578.P3916830308024608622

namespace A097578

/-- `abs(Δ[n²]*A152166(n))` -/
def P3916830308024608622.Spec : Prop :=
  ∀ n, P3916830308024608622.a n = A097578 n

end A097578

/-! ## A097578.P12955850727910039875

`abs((2*n+1)*A117575(n+2))`
-/

namespace A097578.P12955850727910039875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 * n + 1 : ℤ) * A117575 (n + 2)|

end

end A097578.P12955850727910039875

namespace A097578

/-- `abs((2*n+1)*A117575(n+2))` -/
def P12955850727910039875.Spec : Prop :=
  ∀ n, P12955850727910039875.a n = A097578 n

end A097578

/-! ## A097578.P1047413959414383393

`2*A132344(n+1)-A016116(n+1)`
-/

namespace A097578.P1047413959414383393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A132344 (n + 1) - A016116 (n + 1)

end

end A097578.P1047413959414383393

namespace A097578

/-- `2*A132344(n+1)-A016116(n+1)` -/
def P1047413959414383393.Spec : Prop :=
  ∀ n, P1047413959414383393.a n = A097578 n

end A097578

/-! ## A097578.P2199630699161783727

`A016116(n+1)+A005843(n)*A016116(n+1)`
-/

namespace A097578.P2199630699161783727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (n + 1) + A005843 n * A016116 (n + 1)

end

end A097578.P2199630699161783727

namespace A097578

/-- `A016116(n+1)+A005843(n)*A016116(n+1)` -/
def P2199630699161783727.Spec : Prop :=
  ∀ n, P2199630699161783727.a n = A097578 n

end A097578

/-! ## A097578.P13481064659920874906

`A004277(n+1)*A016116(n+1)-A016116(n+1)`
-/

namespace A097578.P13481064659920874906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (n + 1) * A016116 (n + 1) - A016116 (n + 1)

end

end A097578.P13481064659920874906

namespace A097578

/-- `A004277(n+1)*A016116(n+1)-A016116(n+1)` -/
def P13481064659920874906.Spec : Prop :=
  ∀ n, P13481064659920874906.a n = A097578 n

end A097578

/-! ## A097578.P11312416981652508523

`A132344(n+1)+A004526(2*n)*A016116(n+1)`
-/

namespace A097578.P11312416981652508523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132344 (n + 1) + A004526 (2 * n) * A016116 (n + 1)

end

end A097578.P11312416981652508523

namespace A097578

/-- `A132344(n+1)+A004526(2*n)*A016116(n+1)` -/
def P11312416981652508523.Spec : Prop :=
  ∀ n, P11312416981652508523.a n = A097578 n

end A097578

/-! ## A097578.P10286187833620987452

`A016116(n+1)+A004442(2*n+1)*A016116(n+1)`
-/

namespace A097578.P10286187833620987452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (n + 1) + A004442 (2 * n + 1) * A016116 (n + 1)

end

end A097578.P10286187833620987452

namespace A097578

/-- `A016116(n+1)+A004442(2*n+1)*A016116(n+1)` -/
def P10286187833620987452.Spec : Prop :=
  ∀ n, P10286187833620987452.a n = A097578 n

end A097578

/-! ## A097578.P9629873780658596931

`∑{#}[n, (2*n+1)*C(n-floor(n/2), #)]`
-/

namespace A097578.P9629873780658596931
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (2 * n + 1) * Nat.choose ((n : ℤ) - ⌊(n : ℚ) / 2⌋).toNat k

end

end A097578.P9629873780658596931

namespace A097578

/-- `∑{#}[n, (2*n+1)*C(n-floor(n/2), #)]` -/
def P9629873780658596931.Spec : Prop :=
  ∀ n, (P9629873780658596931.a n : ℤ) = A097578 n

end A097578

/-! ## A097578.P12966028565156211242

`A014480(n)/A016116(n)`
-/

namespace A097578.P12966028565156211242
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014480 n : ℚ) / (A016116 n : ℚ)

end

end A097578.P12966028565156211242

namespace A097578

/-- `A014480(n)/A016116(n)` -/
def P12966028565156211242.Spec : Prop :=
  ∀ n, P12966028565156211242.a n = (A097578 n : ℚ)

end A097578

/-! ## A097578.P14466146986892169070

`A014480(n)/2^A004526(n)`
-/

namespace A097578.P14466146986892169070
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014480 n : ℚ) / (2 : ℚ) ^ (A004526 n : ℤ)

end

end A097578.P14466146986892169070

namespace A097578

/-- `A014480(n)/2^A004526(n)` -/
def P14466146986892169070.Spec : Prop :=
  ∀ n, P14466146986892169070.a n = (A097578 n : ℚ)

end A097578

/-! ## A097578.P16971864827209581389

`A093968(2*n+1)/A016116(n)`
-/

namespace A097578.P16971864827209581389
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A093968 (2 * n + 1) : ℚ) / (A016116 n : ℚ)

end

end A097578.P16971864827209581389

namespace A097578

/-- `A093968(2*n+1)/A016116(n)` -/
def P16971864827209581389.Spec : Prop :=
  ∀ n, P16971864827209581389.a n = (A097578 n : ℚ)

end A097578

/-!
# A097579: Triangular numbers k such that 2*k-1 is also a triangular number.

The programs for A097579, the canonical program `A097579.P629745848451280136` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097579 has offset 1).

The definition of A097579 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097579.P629745848451280136

`ogf((1-7x+x^2)/(1-35x+35x^2-x^3))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097579

/-- `ogf((1-7x+x^2)/(1-35x+35x^2-x^3))` -/
def P629745848451280136.Spec : Prop :=
  ∀ n, P629745848451280136.a n = A097579 (n + 1)

theorem P629745848451280136.correct : P629745848451280136.Spec := by
  intro n
  simp only [A097579, Nat.add_sub_cancel]

end A097579

/-! ## A097579.P16622009716950124958

`1+9*A075528(n)`
-/

namespace A097579.P16622009716950124958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 9 * A075528 n

end

end A097579.P16622009716950124958

namespace A097579

/-- `1+9*A075528(n)` -/
def P16622009716950124958.Spec : Prop :=
  ∀ n, P16622009716950124958.a n = A097579 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16622009716950124958.correct : P16622009716950124958.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097579] [A097579.P16622009716950124958.a, A097579.P629745848451280136.a] [A075528, A075528.P17696167381433019680.a]

end A097579

/-! ## A097579.P12302876762110564252

`ceil(A217758(1+n)/2)`
-/

namespace A097579.P12302876762110564252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A217758 (1 + n) : ℚ) / 2⌉

end

end A097579.P12302876762110564252

namespace A097579

/-- `ceil(A217758(1+n)/2)` -/
def P12302876762110564252.Spec : Prop :=
  ∀ n, P12302876762110564252.a n = A097579 (n + 1)

end A097579

/-! ## A097579.P15166581824084478837

`(A217758(n+1)+1)/2`
-/

namespace A097579.P15166581824084478837
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A217758 (n + 1) + 1 : ℚ) / 2

end

end A097579.P15166581824084478837

namespace A097579

/-- `(A217758(n+1)+1)/2` -/
def P15166581824084478837.Spec : Prop :=
  ∀ n, P15166581824084478837.a n = (A097579 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P15166581824084478837.correct : P15166581824084478837.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097579, Nat.add_sub_cancel, A097579.P15166581824084478837.a, A097579.P629745848451280136.a, A217758, A217758.P8827698807691671389.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -7, 1] [1, -35, 35, -1] [1] [1, -35, 35, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 20, 1] [1, -35, 35, -1] [1] [1, -35, 35, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097579

/-! ## A097579.P11674109535278287392

`9/2*A029549(n)+1`
-/

namespace A097579.P11674109535278287392
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 : ℚ) / 2 * (A029549 n : ℚ) + 1

end

end A097579.P11674109535278287392

namespace A097579

/-- `9/2*A029549(n)+1` -/
def P11674109535278287392.Spec : Prop :=
  ∀ n, P11674109535278287392.a n = (A097579 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11674109535278287392.correct : P11674109535278287392.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097579] [A097579.P11674109535278287392.a, A097579.P629745848451280136.a] [A029549, A029549.P2226111609078348210.a, A001109, A001109.P14455961844001046772.a]

end A097579

/-! ## A097579.P12598235238988558389

`A075528(n)+A008844(n)`
-/

namespace A097579.P12598235238988558389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075528 n + A008844 n

end

end A097579.P12598235238988558389

namespace A097579

/-- `A075528(n)+A008844(n)` -/
def P12598235238988558389.Spec : Prop :=
  ∀ n, P12598235238988558389.a n = A097579 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12598235238988558389.correct : P12598235238988558389.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097579] [A097579.P12598235238988558389.a, A097579.P629745848451280136.a] [A008844, A008844.P17120387419384741438.a, A075528, A075528.P17696167381433019680.a]

end A097579

/-! ## A097579.P13566914971670329062

`A008844(n)+A029549(n)/2`
-/

namespace A097579.P13566914971670329062
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008844 n : ℚ) + (A029549 n : ℚ) / 2

end

end A097579.P13566914971670329062

namespace A097579

/-- `A008844(n)+A029549(n)/2` -/
def P13566914971670329062.Spec : Prop :=
  ∀ n, P13566914971670329062.a n = (A097579 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P13566914971670329062.correct : P13566914971670329062.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A097579] [A097579.P13566914971670329062.a, A097579.P629745848451280136.a] [A008844, A008844.P17120387419384741438.a, A029549, A029549.P2226111609078348210.a, A001109, A001109.P14455961844001046772.a]

end A097579

/-! ## A097579.P3392845709838776168

`A075528(n)+A001653(n+1)²`
-/

namespace A097579.P3392845709838776168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075528 n + A001653 (n + 1) ^ 2

end

end A097579.P3392845709838776168

namespace A097579

/-- `A075528(n)+A001653(n+1)²` -/
def P3392845709838776168.Spec : Prop :=
  ∀ n, P3392845709838776168.a n = A097579 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3392845709838776168.correct : P3392845709838776168.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097579] [A097579.P3392845709838776168.a, A097579.P629745848451280136.a] [A001653, A001653.P8010489916102110827.a, A075528, A075528.P17696167381433019680.a]

end A097579

/-! ## A097579.P11827939736147127404

`A078522(n+1)+A075528(n)+1`
-/

namespace A097579.P11827939736147127404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078522 (n + 1) + (A075528 n + 1)

end

end A097579.P11827939736147127404

namespace A097579

/-- `A078522(n+1)+A075528(n)+1` -/
def P11827939736147127404.Spec : Prop :=
  ∀ n, P11827939736147127404.a n = A097579 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11827939736147127404.correct : P11827939736147127404.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097579] [A097579.P11827939736147127404.a, A097579.P629745848451280136.a] [A075528, A075528.P17696167381433019680.a, A078522, A078522.P18325188573431788692.a]

end A097579

/-! ## A097579.P13004584038847578912

`A079291(A005408(n))+A075528(n)`
-/

namespace A097579.P13004584038847578912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079291 (A005408 n).toNat + A075528 n

end

end A097579.P13004584038847578912

namespace A097579

/-- `A079291(A005408(n))+A075528(n)` -/
def P13004584038847578912.Spec : Prop :=
  ∀ n, P13004584038847578912.a n = A097579 (n + 1)

end A097579

/-!
# A097581: a(n) = 3*2^floor((n-1)/2) + (-1)^n.

The programs for A097581, the canonical program `A097581.P3844673181179479712` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097581 has offset 1).

The definition of A097581 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097581.P3844673181179479712

`3*2^floor(n/2)+(-1)^(n+1)`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097581

/-- `3*2^floor(n/2)+(-1)^(n+1)` -/
def P3844673181179479712.Spec : Prop :=
  ∀ n, P3844673181179479712.a n = (A097581 (n + 1) : ℚ)

end A097581

/-! ## A097581.P3393259251246875998

`ogf((2+6x+5x^2)/(1+x-2x^2-2x^3))`
-/

namespace A097581.P3393259251246875998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 6, 5] [1, 1, -2, -2] n

end

end A097581.P3393259251246875998

namespace A097581

/-- `ogf((2+6x+5x^2)/(1+x-2x^2-2x^3))` -/
def P3393259251246875998.Spec : Prop :=
  ∀ n, P3393259251246875998.a n = A097581 (n + 1)

end A097581

/-! ## A097581.P955801288958855587

`lcm(3, 2^floor(n/2))-(-1)^n`
-/

namespace A097581.P955801288958855587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 3 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ))) : ℤ) - (-1) ^ n

end

end A097581.P955801288958855587

namespace A097581

/-- `lcm(3, 2^floor(n/2))-(-1)^n` -/
def P955801288958855587.Spec : Prop :=
  ∀ n, P955801288958855587.a n = A097581 (n + 1)

end A097581

/-! ## A097581.P7648342270744869898

`(-1)^n+2*a(n-2)` with `a(0)=2, a(1)=4`
-/

namespace A097581.P7648342270744869898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4] fun n a =>
  (-1) ^ n + 2 * a (n - 2)

end

end A097581.P7648342270744869898

namespace A097581

/-- `(-1)^n+2*a(n-2)` -/
def P7648342270744869898.Spec : Prop :=
  ∀ n, P7648342270744869898.a n = A097581 (n + 1)

end A097581

/-! ## A097581.P9847149521169206528

`2*(a(n-2)-n%2)+1` with `a(0)=2, a(1)=4`
-/

namespace A097581.P9847149521169206528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4] fun n a =>
  2 * (a (n - 2) - ((n % 2 : ℕ) : ℤ)) + 1

end

end A097581.P9847149521169206528

namespace A097581

/-- `2*(a(n-2)-n%2)+1` -/
def P9847149521169206528.Spec : Prop :=
  ∀ n, P9847149521169206528.a n = A097581 (n + 1)

end A097581

/-! ## A097581.P14747150214873693706

`2*(a(n-2)+gcd(2, n))-3` with `a(0)=2, a(1)=4`
-/

namespace A097581.P14747150214873693706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4] fun n a =>
  2 * (a (n - 2) + (Nat.gcd 2 n : ℤ)) - 3

end

end A097581.P14747150214873693706

namespace A097581

/-- `2*(a(n-2)+gcd(2, n))-3` -/
def P14747150214873693706.Spec : Prop :=
  ∀ n, P14747150214873693706.a n = A097581 (n + 1)

end A097581

/-! ## A097581.P2038792902734237197

`floor(a(n-2)+a(n-2)+(-1)^n)` with `a(0)=2, a(1)=4`

`floor` is left out, it is the identity on integers.
-/

namespace A097581.P2038792902734237197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4] fun n a =>
  a (n - 2) + (a (n - 2) + (-1) ^ n)

end

end A097581.P2038792902734237197

namespace A097581

/-- `floor(a(n-2)+a(n-2)+(-1)^n)` -/
def P2038792902734237197.Spec : Prop :=
  ∀ n, P2038792902734237197.a n = A097581 (n + 1)

end A097581

/-! ## A097581.P388118302542466612

`2*(a(n-3)+a(n-2))-a(n-1)` with `a(0)=2, a(1)=4, a(2)=5`
-/

namespace A097581.P388118302542466612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4, 5] fun n a =>
  2 * (a (n - 3) + a (n - 2)) - a (n - 1)

end

end A097581.P388118302542466612

namespace A097581

/-- `2*(a(n-3)+a(n-2))-a(n-1)` -/
def P388118302542466612.Spec : Prop :=
  ∀ n, P388118302542466612.a n = A097581 (n + 1)

end A097581

/-! ## A097581.P12841564651753067704

`A354785(n+1)-a(n-1)` with `a(0)=2`
-/

namespace A097581.P12841564651753067704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A354785 (n + 1) - a (n - 1)

end

end A097581.P12841564651753067704

namespace A097581

/-- `A354785(n+1)-a(n-1)` -/
def P12841564651753067704.Spec : Prop :=
  ∀ n, P12841564651753067704.a n = A097581 (n + 1)

end A097581

/-! ## A097581.P16966701388505426763

`∪[A153893(n), A181565(n)]`
-/

namespace A097581.P16966701388505426763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153893 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181565 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A097581.P16966701388505426763

namespace A097581

/-- `∪[A153893(n), A181565(n)]` -/
def P16966701388505426763.Spec : Prop :=
  ∀ n, (P16966701388505426763.a n : ℤ) = A097581 (n + 1)

end A097581

/-! ## A097581.P262491450824787857

`∪[A103204(n+1), A153893(n)]`
-/

namespace A097581.P262491450824787857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103204 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153893 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A097581.P262491450824787857

namespace A097581

/-- `∪[A103204(n+1), A153893(n)]` -/
def P262491450824787857.Spec : Prop :=
  ∀ n, (P262491450824787857.a n : ℤ) = A097581 (n + 1)

end A097581

/-! ## A097581.P3358954095793110435

`∪[A003945(n+1)+1, A083329(n+1)]`
-/

namespace A097581.P3358954095793110435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003945 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083329 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A097581.P3358954095793110435

namespace A097581

/-- `∪[A003945(n+1)+1, A083329(n+1)]` -/
def P3358954095793110435.Spec : Prop :=
  ∀ n, (P3358954095793110435.a n : ℤ) = A097581 (n + 1)

end A097581

/-! ## A097581.P7229469428591241295

`∪[A042950(n+1)+1, A083329(n+1)]`
-/

namespace A097581.P7229469428591241295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042950 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083329 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A097581.P7229469428591241295

namespace A097581

/-- `∪[A042950(n+1)+1, A083329(n+1)]` -/
def P7229469428591241295.Spec : Prop :=
  ∀ n, (P7229469428591241295.a n : ℤ) = A097581 (n + 1)

end A097581

/-! ## A097581.P10700152114047542263

`∪[A004119(n+1)-2, A004119(n+1)]`
-/

namespace A097581.P10700152114047542263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004119 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004119 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A097581.P10700152114047542263

namespace A097581

/-- `∪[A004119(n+1)-2, A004119(n+1)]` -/
def P10700152114047542263.Spec : Prop :=
  ∀ n, (P10700152114047542263.a n : ℤ) = A097581 (n + 1)

end A097581

/-! ## A097581.P8668487593130197597

`∪[A103204(n+2)-2, A103204(n+2)]`
-/

namespace A097581.P8668487593130197597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103204 (n + 2) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103204 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A097581.P8668487593130197597

namespace A097581

/-- `∪[A103204(n+2)-2, A103204(n+2)]` -/
def P8668487593130197597.Spec : Prop :=
  ∀ n, (P8668487593130197597.a n : ℤ) = A097581 (n + 1)

end A097581

/-! ## A097581.P4413673794376457724

`∪[A052955(2*n+1), A052955(2*n+1)+2]`
-/

namespace A097581.P4413673794376457724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (2 * n + 1) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A097581.P4413673794376457724

namespace A097581

/-- `∪[A052955(2*n+1), A052955(2*n+1)+2]` -/
def P4413673794376457724.Spec : Prop :=
  ∀ n, (P4413673794376457724.a n : ℤ) = A097581 (n + 1)

end A097581

/-!
# A097584: Number of well-rounded minimal classes of lattices in dimension n.

The programs for A097584, there is no canonical definition to state claims against.
-/

/-! ## A097584.P7883236024574281725

`ceil(∑[sqrt(A231490(n))])`
-/

namespace A097584.P7883236024574281725
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A231490 n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A097584.P7883236024574281725

/-!
# A097585: Binary representation of n if n is prime, otherwise the ternary representation of n.

The programs for A097585, there is no canonical definition to state claims against.
-/

/-! ## A097585.P11559102777678744307

`A007913(A281848(n))`
-/

namespace A097585.P11559102777678744307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A281848 n).toNat

end

end A097585.P11559102777678744307

/-!
# A097587: a(n)= floor(P(k)/P(n)) with P(k)=Fortunate prime numbers for P(n)# (A005235).

The programs for A097587, there is no canonical definition to state claims against.
-/

/-! ## A097587.P16909924816449559193

`A001285(A061898(n+1)*A174618(n+1))`
-/

namespace A097587.P16909924816449559193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 (A061898 (n + 1) * A174618 (n + 1)).toNat

end

end A097587.P16909924816449559193

/-! ## A097587.P14611866258097380542

`gcd(2, A083346(A079933(2*n+5)))`
-/

namespace A097587.P14611866258097380542
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A083346 (A079933 (2 * n + 5)).toNat)

end

end A097587.P14611866258097380542

/-! ## A097587.P10336850185365659521

`gcd(A016035(A262883(n)), A094840(n+1))`
-/

namespace A097587.P10336850185365659521
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A016035 (A262883 n).toNat) (A094840 (n + 1))

end

end A097587.P10336850185365659521

/-!
# A097588: a(n)=floor(P(k)/P(n)) with P(k)=lesser Fortunate numbers for P(n)# (A055211).

The programs for A097588, there is no canonical definition to state claims against.
-/

/-! ## A097588.P8898290898318520303

`floor(A055211(n+2)/A065091(n+1))`
-/

namespace A097588.P8898290898318520303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A055211 (n + 2) : ℚ) / (A065091 (n + 1) : ℚ)⌋

end

end A097588.P8898290898318520303

/-! ## A097588.P13027997171102910074

`floor(A055211(n+2)/A135731(n+1))`
-/

namespace A097588.P13027997171102910074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A055211 (n + 2) : ℚ) / (A135731 (n + 1) : ℚ)⌋

end

end A097588.P13027997171102910074

/-! ## A097588.P1607375327826518146

`floor(A055211(n+2)/A000040(n+2))`
-/

namespace A097588.P1607375327826518146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A055211 (n + 2) : ℚ) / (A000040 (n + 2) : ℚ)⌋

end

end A097588.P1607375327826518146

/-! ## A097588.P15573817929684875202

`floor(A000040(A098166(n+2))/A065091(n+1))`
-/

namespace A097588.P15573817929684875202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000040 (A098166 (n + 2)).toNat : ℚ) / (A065091 (n + 1) : ℚ)⌋

end

end A097588.P15573817929684875202

/-! ## A097588.P14731527355794960892

`floor(A008578(A098166(n+2)+1)/A065091(n+1))`
-/

namespace A097588.P14731527355794960892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A008578 (A098166 (n + 2) + 1).toNat : ℚ) / (A065091 (n + 1) : ℚ)⌋

end

end A097588.P14731527355794960892

/-! ## A097588.P7435753220375455866

`floor(A065091(A098166(n+2)-1)/A065091(n+1))`
-/

namespace A097588.P7435753220375455866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A065091 (A098166 (n + 2) - 1).toNat : ℚ) / (A065091 (n + 1) : ℚ)⌋

end

end A097588.P7435753220375455866

/-!
# A097589: a(n) = Sum_{i=1..n} A005235(i).

The programs for A097589, there is no canonical definition to state claims against.
-/

/-! ## A097589.P700214179379451144

`∑[A005235(1+n)]`
-/

namespace A097589.P700214179379451144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005235 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097589.P700214179379451144

/-! ## A097589.P13647994789689862634

`∑[A281318(1+n)+2]`
-/

namespace A097589.P13647994789689862634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281318 (1 + n) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097589.P13647994789689862634

/-! ## A097589.P3926025039972445821

`A005235(n+1)+a(n-1)` with `a(0)=3`
-/

namespace A097589.P3926025039972445821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A005235 (n + 1) + a (n - 1)

end

end A097589.P3926025039972445821

/-! ## A097589.P6961678255687147636

`a(n-1)+A281318(n+1)+2` with `a(0)=3`
-/

namespace A097589.P6961678255687147636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) + (A281318 (n + 1) + 2)

end

end A097589.P6961678255687147636

/-! ## A097589.P2975547936398776205

`∑[A009056(A281318(n+1))]`
-/

namespace A097589.P2975547936398776205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009056 (A281318 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097589.P2975547936398776205

/-! ## A097589.P11069679428254818836

`∑[A051543(A281318(-xor(n, -1)))]`
-/

namespace A097589.P11069679428254818836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051543 (A281318 (-Int.xor (n : ℤ) (-1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097589.P11069679428254818836

/-! ## A097589.P1104748603189360976

`∑[A000040(A348424(n+1)+1+n)]`
-/

namespace A097589.P1104748603189360976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A348424 (n + 1) + 1 + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097589.P1104748603189360976

/-! ## A097589.P1790358466867479722

`∑[A000040(A098168(n+1))]`
-/

namespace A097589.P1790358466867479722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A098168 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097589.P1790358466867479722

/-!
# A097590: a(n) = Sum_{i=2..n} A055211(i).

The programs for A097590, there is no canonical definition to state claims against.
-/

/-! ## A097590.P2659972504318105158

`∑[A055211(2+n)]`
-/

namespace A097590.P2659972504318105158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055211 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097590.P2659972504318105158

/-! ## A097590.P11813849946267508283

`∑[A000040(A098166(2+n))]`
-/

namespace A097590.P11813849946267508283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A098166 (2 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097590.P11813849946267508283

/-! ## A097590.P16589335301701429

`∑[A008578(A098166(2+n)+1)]`
-/

namespace A097590.P16589335301701429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A098166 (2 + n) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097590.P16589335301701429

/-! ## A097590.P13345519808924564724

`∑[A182986(A098166(n+2)+1)]`
-/

namespace A097590.P13345519808924564724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A098166 (n + 2) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097590.P13345519808924564724

/-! ## A097590.P2280042334348108285

`∑[A065091(A098166(n+2)-1)]`
-/

namespace A097590.P2280042334348108285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A098166 (n + 2) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097590.P2280042334348108285

/-! ## A097590.P15385307044453774843

`∑[∑{d}[A098166(n+2), A007444(#)]]`
-/

namespace A097590.P15385307044453774843
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098166 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n).natAbs, A007444 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097590.P15385307044453774843

/-!
# A097591: Triangle read by rows: T(n,k) is the number of permutations of [n] with exactly k increasing runs of odd length.

The programs for A097591, there is no canonical definition to state claims against.
-/

/-! ## A097591.P5568525554195880597

`A241322(A282252(n))%26`
-/

namespace A097591.P5568525554195880597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A241322 (A282252 n).toNat) 26

end

end A097591.P5568525554195880597

/-! ## A097591.P14632984514440063633

`∑{d}[A119879(n), A006075(#)]`
-/

namespace A097591.P14632984514440063633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119879 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A006075 d

end

end A097591.P14632984514440063633

/-! ## A097591.P6583776269741644891

`A000196(A031876(A147309(n)²))`
-/

namespace A097591.P6583776269741644891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A031876 (A147309 n ^ 2).toNat).toNat

end

end A097591.P6583776269741644891

/-! ## A097591.P5426323905478506657

`A020994(n+2)%A089006(A053121(n))`
-/

namespace A097591.P5426323905478506657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020994 (n + 2)) (A089006 (A053121 n).toNat)

end

end A097591.P5426323905478506657

/-! ## A097591.P11306693141459166282

`A307297(A147308(n)²)`
-/

namespace A097591.P11306693141459166282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307297 (A147308 n ^ 2).toNat

end

end A097591.P11306693141459166282

/-!
# A097593: Number of increasing runs of even length in all permutations of [n].

The programs for A097593, there is no canonical definition to state claims against.
-/

/-! ## A097593.P13599968418812877198

`A057354(Δ[A038128(n!)]+1)`
-/

namespace A097593.P13599968418812877198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038128 (Nat.factorial n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057354 (f1 (n + 1) - f1 n + 1).toNat

end

end A097593.P13599968418812877198

/-! ## A097593.P10962154883350432372

`∑[A002266(∑[A295104(n+1)])]`
-/

namespace A097593.P10962154883350432372
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295104 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097593.P10962154883350432372

/-! ## A097593.P9248914072140822140

`Δ[floor((A048103(A000142(n))-1)/6)]`
-/

namespace A097593.P9248914072140822140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A048103 (A000142 n).toNat - 1 : ℚ) / 6⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097593.P9248914072140822140

/-!
# A097594: a(n) = (a(n-1) mod a(n-2)) + a(n-2), a(0) = 3, a(1) = 2.

The programs for A097594, the canonical program `A097594.P2885613450787305445` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097594 has offset 0).

The definition of A097594 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)%a(n-2)+a(n-2)` (program `A097594.P2885613450787305445`, by `A097594.P2885613450787305445.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097594.P14953331597497830275

`ogf((2+5x+x^2+3x^3)/(1-x^2-x^4))`
-/

namespace A097594.P14953331597497830275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 5, 1, 3] [1, 0, -1, 0, -1] n

end

end A097594.P14953331597497830275

namespace A097594

/-- `ogf((2+5x+x^2+3x^3)/(1-x^2-x^4))` -/
def P14953331597497830275.Spec : Prop :=
  ∀ n, P14953331597497830275.a n = A097594 n

end A097594

/-! ## A097594.P2885613450787305445

`a(n-1)%a(n-2)+a(n-2)` with `a(0)=2, a(1)=5`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097594

/-- `a(n-1)%a(n-2)+a(n-2)` -/
def P2885613450787305445.Spec : Prop :=
  ∀ n, (P2885613450787305445.a n : ℤ) = A097594 n

theorem P2885613450787305445.correct : P2885613450787305445.Spec := by
  intro n
  simp only [A097594]

end A097594

/-! ## A097594.P11923209112492583808

`A053602(n+6)`
-/

namespace A097594.P11923209112492583808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 (n + 6)

end

end A097594.P11923209112492583808

namespace A097594

/-- `A053602(n+6)` -/
def P11923209112492583808.Spec : Prop :=
  ∀ n, P11923209112492583808.a n = A097594 n

end A097594

/-! ## A097594.P1903758853275336611

`abs(A051792(n+12))`
-/

namespace A097594.P1903758853275336611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A051792 (n + 12)|

end

end A097594.P1903758853275336611

namespace A097594

/-- `abs(A051792(n+12))` -/
def P1903758853275336611.Spec : Prop :=
  ∀ n, P1903758853275336611.a n = A097594 n

end A097594

/-! ## A097594.P10581768878065197715

`A000045(3+floor(n/2)+2*n%2)`
-/

namespace A097594.P10581768878065197715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (3 + ⌊(n : ℚ) / 2⌋ + ((2 * (n % 2) : ℕ) : ℤ)).toNat

end

end A097594.P10581768878065197715

namespace A097594

/-- `A000045(3+floor(n/2)+2*n%2)` -/
def P10581768878065197715.Spec : Prop :=
  ∀ n, P10581768878065197715.a n = A097594 n

end A097594

/-! ## A097594.P10292416886519585608

`round(ϕ*a(n-2))` with `a(0)=2, a(1)=5`
-/

namespace A097594.P10292416886519585608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 5] fun n a =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (a (n - 2) : ℝ))

end

end A097594.P10292416886519585608

namespace A097594

/-- `round(ϕ*a(n-2))` -/
def P10292416886519585608.Spec : Prop :=
  ∀ n, P10292416886519585608.a n = A097594 n

end A097594

/-! ## A097594.P1863844169987094066

`round(a(n-2)/(ϕ-1))` with `a(0)=2, a(1)=5`
-/

namespace A097594.P1863844169987094066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 5] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 2) : ℝ) / (Real.goldenRatio - 1))

end

end A097594.P1863844169987094066

namespace A097594

/-- `round(a(n-2)/(ϕ-1))` -/
def P1863844169987094066.Spec : Prop :=
  ∀ n, P1863844169987094066.a n = A097594 n

end A097594

/-! ## A097594.P5023414390281146100

`a(n-2)+a(n-4)` with `a(0)=2, a(1)=5, a(2)=3, a(3)=8`
-/

namespace A097594.P5023414390281146100
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 5, 3, 8] fun n a =>
  a (n - 2) + a (n - 4)

end

end A097594.P5023414390281146100

namespace A097594

/-- `a(n-2)+a(n-4)` -/
def P5023414390281146100.Spec : Prop :=
  ∀ n, (P5023414390281146100.a n : ℤ) = A097594 n

end A097594

/-! ## A097594.P10383904101888300509

`A123231(n+5)`
-/

namespace A097594.P10383904101888300509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123231 (n + 5)

end

end A097594.P10383904101888300509

namespace A097594

/-- `A123231(n+5)` -/
def P10383904101888300509.Spec : Prop :=
  ∀ n, P10383904101888300509.a n = A097594 n

end A097594

/-! ## A097594.P4455525516145443720

`A272912(n+8)`
-/

namespace A097594.P4455525516145443720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272912 (n + 8)

end

end A097594.P4455525516145443720

namespace A097594

/-- `A272912(n+8)` -/
def P4455525516145443720.Spec : Prop :=
  ∀ n, P4455525516145443720.a n = A097594 n

end A097594

/-! ## A097594.P17430907074429300662

`A000045(round(xor(1, n+7)/2))`
-/

namespace A097594.P17430907074429300662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.roundAway ((Nat.xor 1 (n + 7) : ℚ) / 2)).toNat

end

end A097594.P17430907074429300662

namespace A097594

/-- `A000045(round(xor(1, n+7)/2))` -/
def P17430907074429300662.Spec : Prop :=
  ∀ n, P17430907074429300662.a n = A097594 n

end A097594

/-! ## A097594.P1199521964200862452

`A020695(A030451(n))`
-/

namespace A097594.P1199521964200862452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 (A030451 n).toNat

end

end A097594.P1199521964200862452

namespace A097594

/-- `A020695(A030451(n))` -/
def P1199521964200862452.Spec : Prop :=
  ∀ n, P1199521964200862452.a n = A097594 n

end A097594

/-! ## A097594.P8582886735394481387

`A212804(A060762(n+5))`
-/

namespace A097594.P8582886735394481387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (A060762 (n + 5)).toNat

end

end A097594.P8582886735394481387

namespace A097594

/-- `A212804(A060762(n+5))` -/
def P8582886735394481387.Spec : Prop :=
  ∀ n, P8582886735394481387.a n = A097594 n

end A097594

/-! ## A097594.P7520656124016770051

`A094443(A008795(n+1))`
-/

namespace A097594.P7520656124016770051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094443 (A008795 (n + 1)).toNat

end

end A097594.P7520656124016770051

namespace A097594

/-- `A094443(A008795(n+1))` -/
def P7520656124016770051.Spec : Prop :=
  ∀ n, P7520656124016770051.a n = A097594 n

end A097594

/-! ## A097594.P11533852373793721616

`A059389(A401964(n+1))`
-/

namespace A097594.P11533852373793721616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059389 (A401964 (n + 1)).toNat

end

end A097594.P11533852373793721616

namespace A097594

/-- `A059389(A401964(n+1))` -/
def P11533852373793721616.Spec : Prop :=
  ∀ n, P11533852373793721616.a n = A097594 n

end A097594

/-!
# A097595: a(0) = 2, a(1) = 5, a(n) = a(n-2)^2 + a(n-1)*a(n-2).

The programs for A097595, the canonical program `A097595.P15220110636586135811` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097595 has offset 0).

The definition of A097595 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-2)²+a(n-1)*a(n-2)` (program `A097595.P15220110636586135811`, by `A097595.P15220110636586135811.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097595.P15220110636586135811

`a(n-2)²+a(n-1)*a(n-2)` with `a(0)=2, a(1)=5`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097595

/-- `a(n-2)²+a(n-1)*a(n-2)` -/
def P15220110636586135811.Spec : Prop :=
  ∀ n, (P15220110636586135811.a n : ℤ) = A097595 n

theorem P15220110636586135811.correct : P15220110636586135811.Spec := by
  intro n
  simp only [A097595]

end A097595

/-! ## A097595.P8851517539077739311

`(a(n-1)+a(n-2))*a(n-2)` with `a(0)=2, a(1)=5`
-/

namespace A097595.P8851517539077739311
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 5] fun n a =>
  (a (n - 1) + a (n - 2)) * a (n - 2)

end

end A097595.P8851517539077739311

namespace A097595

/-- `(a(n-1)+a(n-2))*a(n-2)` -/
def P8851517539077739311.Spec : Prop :=
  ∀ n, (P8851517539077739311.a n : ℤ) = A097595 n

end A097595

/-! ## A097595.P5951781684291391177

`lcm(a(n-1)+a(n-2), a(n-2))` with `a(0)=2, a(1)=5`
-/

namespace A097595.P5951781684291391177
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 5] fun n a =>
  Nat.lcm (a (n - 1) + a (n - 2)) (a (n - 2))

end

end A097595.P5951781684291391177

namespace A097595

/-- `lcm(a(n-1)+a(n-2), a(n-2))` -/
def P5951781684291391177.Spec : Prop :=
  ∀ n, (P5951781684291391177.a n : ℤ) = A097595 n

end A097595

/-! ## A097595.P17901627465159695242

`(a(n-1)-floor(-a(n-2)))*a(n-2)` with `a(0)=2, a(1)=5`

`floor` is left out, it is the identity on integers.
-/

namespace A097595.P17901627465159695242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 5] fun n a =>
  (a (n - 1) - (-a (n - 2))) * a (n - 2)

end

end A097595.P17901627465159695242

namespace A097595

/-- `(a(n-1)-floor(-a(n-2)))*a(n-2)` -/
def P17901627465159695242.Spec : Prop :=
  ∀ n, P17901627465159695242.a n = A097595 n

end A097595

/-! ## A097595.P17744728442042906948

`(a(n-1)-ceil(-a(n-2)))*a(n-2)` with `a(0)=2, a(1)=5`

`ceil` is left out, it is the identity on integers.
-/

namespace A097595.P17744728442042906948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 5] fun n a =>
  (a (n - 1) - (-a (n - 2))) * a (n - 2)

end

end A097595.P17744728442042906948

namespace A097595

/-- `(a(n-1)-ceil(-a(n-2)))*a(n-2)` -/
def P17744728442042906948.Spec : Prop :=
  ∀ n, P17744728442042906948.a n = A097595 n

end A097595

/-!
# A097596: Expansion of g.f. x*(1-x+x^5+x^6-x^7+x^9)/(1-2*x+x^4+x^6-2*x^7+x^10).

The programs for A097596, the canonical program `A097596.P3111812478219867186` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097596 has offset 1).

The definition of A097596 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x+x^5+x^6-x^7+x^9)/(1-2x+x^4+x^6-2x^7+x^10))` (program `A097596.P3111812478219867186`, by `A097596.P3111812478219867186.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097596.P3111812478219867186

`ogf((1-x+x^5+x^6-x^7+x^9)/(1-2x+x^4+x^6-2x^7+x^10))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097596

/-- `ogf((1-x+x^5+x^6-x^7+x^9)/(1-2x+x^4+x^6-2x^7+x^10))` -/
def P3111812478219867186.Spec : Prop :=
  ∀ n, P3111812478219867186.a n = A097596 (n + 1)

theorem P3111812478219867186.correct : P3111812478219867186.Spec := by
  intro n
  simp only [A097596, Nat.add_sub_cancel]

end A097596

/-! ## A097596.P4648669206790262908

`2*a(n-1)-a(n-4)-a(n-6)+2*a(n-7)-a(n-10)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4, a(4)=7, a(5)=14, a(6)=26, a(7)=48, a(8)=89, a(9)=165`
-/

namespace A097596.P4648669206790262908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 4, 7, 14, 26, 48, 89, 165] fun n a =>
  2 * a (n - 1) - a (n - 4) - a (n - 6) + 2 * a (n - 7) - a (n - 10)

end

end A097596.P4648669206790262908

namespace A097596

/-- `2*a(n-1)-a(n-4)-a(n-6)+2*a(n-7)-a(n-10)` -/
def P4648669206790262908.Spec : Prop :=
  ∀ n, P4648669206790262908.a n = A097596 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4648669206790262908.correct : P4648669206790262908.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097596, Nat.add_sub_cancel, A097596.P4648669206790262908.a, A097596.P3111812478219867186.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 10 - 7 = m + 3 by omega, show m + 3 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 10 - 7 = m + 3 by omega, show m + 3 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097596

/-! ## A097596.P2621070911698720257

`floor(A000213(2*(n+1))/A141523(n+2))`
-/

namespace A097596.P2621070911698720257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000213 (2 * (n + 1)) : ℚ) / (A141523 (n + 2) : ℚ)⌋

end

end A097596.P2621070911698720257

namespace A097596

/-- `floor(A000213(2*(n+1))/A141523(n+2))` -/
def P2621070911698720257.Spec : Prop :=
  ∀ n, P2621070911698720257.a n = A097596 (n + 1)

end A097596

/-! ## A097596.P7807767354540649016

`floor(A000073(2*n+3)/A020992(n+2))`
-/

namespace A097596.P7807767354540649016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000073 (2 * n + 3) : ℚ) / (A020992 (n + 2) : ℚ)⌋

end

end A097596.P7807767354540649016

namespace A097596

/-- `floor(A000073(2*n+3)/A020992(n+2))` -/
def P7807767354540649016.Spec : Prop :=
  ∀ n, P7807767354540649016.a n = A097596 (n + 1)

end A097596

/-! ## A097596.P14679934935224556481

`floor(A112476(2*(n+2))/A020992(n+3))`
-/

namespace A097596.P14679934935224556481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A112476 (2 * (n + 2)) : ℚ) / (A020992 (n + 3) : ℚ)⌋

end

end A097596.P14679934935224556481

namespace A097596

/-- `floor(A112476(2*(n+2))/A020992(n+3))` -/
def P14679934935224556481.Spec : Prop :=
  ∀ n, P14679934935224556481.a n = A097596 (n + 1)

end A097596

/-! ## A097596.P14500872848309154755

`floor(A301657(3*(n+1))/A020992(2*(n+2)))`
-/

namespace A097596.P14500872848309154755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A301657 (3 * (n + 1)) : ℚ) / (A020992 (2 * (n + 2)) : ℚ)⌋

end

end A097596.P14500872848309154755

namespace A097596

/-- `floor(A301657(3*(n+1))/A020992(2*(n+2)))` -/
def P14500872848309154755.Spec : Prop :=
  ∀ n, P14500872848309154755.a n = A097596 (n + 1)

end A097596

/-!
# A097597: Number of permutations of [n] with no increasing runs of even length.

The programs for A097597, there is no canonical definition to state claims against.
-/

/-! ## A097597.P15951400155062890657

`A097592(A002620(n+1))`
-/

namespace A097597.P15951400155062890657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097592 (A002620 (n + 1)).toNat

end

end A097597.P15951400155062890657

/-! ## A097597.P375025218936730766

`A130676(A000988(n))`
-/

namespace A097597.P375025218936730766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130676 (A000988 n).toNat

end

end A097597.P375025218936730766

/-! ## A097597.P9296435898484558966

`A176745(A027432(n))`
-/

namespace A097597.P9296435898484558966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176745 (A027432 n).toNat

end

end A097597.P9296435898484558966

/-!
# A097598: Describe n from right to left.

The programs for A097598, there is no canonical definition to state claims against.
-/

/-! ## A097598.P74640083570393641

`A047842(n)+99*and(2^n-1, n%10-val(∑{digits}[n, 5^#], 5))`
-/

namespace A097598.P74640083570393641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047842 n + 99 * Int.land ((2 ^ n : ℤ) - 1) (((n % 10 : ℕ) : ℤ) - (SequenceMachineLib.valuation ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => 5 ^ x).sum 5 : ℤ))

end

end A097598.P74640083570393641

/-! ## A097598.P8502600869096593035

`A045918(n)+11-11*((11*floor(n/10)-n)*dr(n-dr(n))+1)`
-/

namespace A097598.P8502600869096593035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045918 n + (11 - 11 * ((11 * ⌊(n : ℚ) / 10⌋ - (n : ℤ)) * (SequenceMachineLib.digitalRoot ((n : ℤ) - (SequenceMachineLib.digitalRoot (n : ℤ) : ℤ)) : ℤ) + 1))

end

end A097598.P8502600869096593035

/-! ## A097598.P11714750911096838552

`A244112(n)-A097601(n)`
-/

namespace A097598.P11714750911096838552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244112 n - A097601 n

end

end A097598.P11714750911096838552

/-! ## A097598.P6136650339878117860

`A047842(n)+11*A108782(n)`
-/

namespace A097598.P6136650339878117860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047842 n + 11 * A108782 n

end

end A097598.P6136650339878117860

/-! ## A097598.P1423152509321819858

`A244112(n)-11*A193581(n)`
-/

namespace A097598.P1423152509321819858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244112 n - 11 * A193581 n

end

end A097598.P1423152509321819858

/-!
# A097599: Differences between A097598 and A047842.

The programs for A097599, there is no canonical definition to state claims against.
-/

/-! ## A097599.P13823368678777307167

`99*(dr(val(∑{digits}[n, 5^#], 5)-n)-floor(n/10))`
-/

namespace A097599.P13823368678777307167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  99 * ((SequenceMachineLib.digitalRoot ((SequenceMachineLib.valuation ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => 5 ^ x).sum 5 : ℤ) - (n : ℤ)) : ℤ) - ⌊(n : ℚ) / 10⌋)

end

end A097599.P13823368678777307167

/-! ## A097599.P2742291548960769598

`99*and(2^n-1, n%10-val(∑{digits}[n, 5^#], 5))`
-/

namespace A097599.P2742291548960769598
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  99 * Int.land ((2 ^ n : ℤ) - 1) (((n % 10 : ℕ) : ℤ) - (SequenceMachineLib.valuation ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => 5 ^ x).sum 5 : ℤ))

end

end A097599.P2742291548960769598

/-! ## A097599.P6169604338105787014

`11*9*(dr(val(∑{digits}[n, 5^#], 5)-n)-((n-∑{digits}[n, #])/9)%(2^n))`
-/

namespace A097599.P6169604338105787014
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * (9 * ((SequenceMachineLib.digitalRoot ((SequenceMachineLib.valuation ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => 5 ^ x).sum 5 : ℤ) - (n : ℤ)) : ℤ) - Int.tmod (SequenceMachineLib.roundAway (((n : ℤ) - ((((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).sum : ℕ) : ℤ) : ℚ) / 9)) (2 ^ n : ℤ)))

end

end A097599.P6169604338105787014

/-! ## A097599.P8405637095701449809

`11*A108782(n)`
-/

namespace A097599.P8405637095701449809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * A108782 n

end

end A097599.P8405637095701449809

/-! ## A097599.P9301200428066328308

`A097601(A004086(n))`
-/

namespace A097599.P9301200428066328308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097601 (A004086 n).toNat

end

end A097599.P9301200428066328308

