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
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C053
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
import Seq.B001.C010
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B006.C000
import Seq.B006.C002
import Seq.B007.C001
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
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A079900: a(n) = the smallest positive number which furnishes a "one-line proof" for primality of prime(n), the n-th prime; i.e., the smallest k which is relatively prime to p such that k*(p+k) is divisible by every prime less than sqrt(p), where p=prime(n).

The programs for A079900, there is no canonical definition to state claims against.
-/

/-! ## A079900.P2837097968425244014

`A233782(A246796(n+2)^A029380(n))`
-/

namespace A079900.P2837097968425244014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233782 (SequenceMachineLib.roundAway ((A246796 (n + 2) : ℚ) ^ (A029380 n : ℤ))).toNat

end

end A079900.P2837097968425244014

/-!
# A079901: Triangle of powers, T(n,k) = n^k, 0 <= k <= n, read by rows.

The programs for A079901, the canonical program `A079901.P10366005500401989366` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079901 has offset 0).

The definition of A079901 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `row(n)^col(n)` (program `A079901.P10366005500401989366`, by `A079901.P10366005500401989366.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A079901.P10366005500401989366

`row(n)^col(n)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079901

/-- `row(n)^col(n)` -/
def P10366005500401989366.Spec : Prop :=
  ∀ n, (P10366005500401989366.a n : ℤ) = A079901 n

theorem P10366005500401989366.correct : P10366005500401989366.Spec := by
  intro n
  simp only [A079901]

end A079901

/-! ## A079901.P6656601635926300357

`∑[abs(T(n-1,k))]^col(n)` with `a(0)=0, a(1)=1`
-/

namespace A079901.P6656601635926300357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ SequenceMachineLib.triCol n

end

end A079901.P6656601635926300357

namespace A079901

/-- `∑[abs(T(n-1,k))]^col(n)` -/
def P6656601635926300357.Spec : Prop :=
  ∀ n, (P6656601635926300357.a n : ℤ) = A079901 n

end A079901

/-! ## A079901.P10237202134102444016

`∑[char[∑[1+n]]]^col(n)`
-/

namespace A079901.P10237202134102444016
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ SequenceMachineLib.triCol n

end

end A079901.P10237202134102444016

namespace A079901

/-- `∑[char[∑[1+n]]]^col(n)` -/
def P10237202134102444016.Spec : Prop :=
  ∀ n, (P10237202134102444016.a n : ℤ) = A079901 n

end A079901

/-! ## A079901.P14949289623903927652

`row(n)^(n-C(row(n)+1, 2))`
-/

namespace A079901.P14949289623903927652
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℚ) ^ ((n : ℤ) - (Nat.choose (SequenceMachineLib.triRow n + 1) 2 : ℤ) : ℤ)

end

end A079901.P14949289623903927652

namespace A079901

/-- `row(n)^(n-C(row(n)+1, 2))` -/
def P14949289623903927652.Spec : Prop :=
  ∀ n, P14949289623903927652.a n = (A079901 n : ℚ)

end A079901

/-! ## A079901.P9010697059184009785

`row(n)^A002262(n)`
-/

namespace A079901.P9010697059184009785
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℚ) ^ (A002262 n : ℤ)

end

end A079901.P9010697059184009785

namespace A079901

/-- `row(n)^A002262(n)` -/
def P9010697059184009785.Spec : Prop :=
  ∀ n, P9010697059184009785.a n = (A079901 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9010697059184009785.correct : P9010697059184009785.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079901] [A079901.P9010697059184009785.a, A079901.P10366005500401989366.a] [A002262, A002262.P17823619022233514403.a]

end A079901

/-! ## A079901.P16559796230314228836

`row(n)^sqrt(A143844(n))`
-/

namespace A079901.P16559796230314228836
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℝ) ^ (Real.sqrt (A143844 n : ℝ))

end

end A079901.P16559796230314228836

namespace A079901

/-- `row(n)^sqrt(A143844(n))` -/
def P16559796230314228836.Spec : Prop :=
  ∀ n, P16559796230314228836.a n = (A079901 n : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16559796230314228836.correct : P16559796230314228836.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079901] [A079901.P16559796230314228836.a, A079901.P10366005500401989366.a] [A143844, A143844.P13341456288637914710.a]

end A079901

/-! ## A079901.P1406321391181553514

`row(n)^(A002260(n+1)-1)`
-/

namespace A079901.P1406321391181553514
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℚ) ^ (A002260 (n + 1) - 1 : ℤ)

end

end A079901.P1406321391181553514

namespace A079901

/-- `row(n)^(A002260(n+1)-1)` -/
def P1406321391181553514.Spec : Prop :=
  ∀ n, P1406321391181553514.a n = (A079901 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1406321391181553514.correct : P1406321391181553514.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079901] [A079901.P1406321391181553514.a, A079901.P10366005500401989366.a] [A002260, A002260.P9170571874073898642.a]

end A079901

/-! ## A079901.P2229976081096235068

`A003056(n)^(n-C(round(sqrt(2*(n+1))), 2))`
-/

namespace A079901.P2229976081096235068
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003056 n : ℚ) ^ ((n : ℤ) - (Nat.choose (SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ))).toNat 2 : ℤ) : ℤ)

end

end A079901.P2229976081096235068

namespace A079901

/-- `A003056(n)^(n-C(round(sqrt(2*(n+1))), 2))` -/
def P2229976081096235068.Spec : Prop :=
  ∀ n, P2229976081096235068.a n = (A079901 n : ℚ)

end A079901

/-! ## A079901.P1463165230727689920

`A003056(n)^A002262(n)`
-/

namespace A079901.P1463165230727689920
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003056 n : ℚ) ^ (A002262 n : ℤ)

end

end A079901.P1463165230727689920

namespace A079901

/-- `A003056(n)^A002262(n)` -/
def P1463165230727689920.Spec : Prop :=
  ∀ n, P1463165230727689920.a n = (A079901 n : ℚ)

end A079901

/-! ## A079901.P17322902965204391621

`A003056(n)^A057554(Δ[n²])`
-/

namespace A079901.P17322902965204391621
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003056 n : ℚ) ^ (A057554 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℤ)

end

end A079901.P17322902965204391621

namespace A079901

/-- `A003056(n)^A057554(Δ[n²])` -/
def P17322902965204391621.Spec : Prop :=
  ∀ n, P17322902965204391621.a n = (A079901 n : ℚ)

end A079901

/-! ## A079901.P1049819836314786899

`A003056(n)^(A002260(n+1)-1)`
-/

namespace A079901.P1049819836314786899
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003056 n : ℚ) ^ (A002260 (n + 1) - 1 : ℤ)

end

end A079901.P1049819836314786899

namespace A079901

/-- `A003056(n)^(A002260(n+1)-1)` -/
def P1049819836314786899.Spec : Prop :=
  ∀ n, P1049819836314786899.a n = (A079901 n : ℚ)

end A079901

/-! ## A079901.P7547086214189307918

`A003056(n)^(A057555(2*n+1)-1)`
-/

namespace A079901.P7547086214189307918
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003056 n : ℚ) ^ (A057555 (2 * n + 1) - 1 : ℤ)

end

end A079901.P7547086214189307918

namespace A079901

/-- `A003056(n)^(A057555(2*n+1)-1)` -/
def P7547086214189307918.Spec : Prop :=
  ∀ n, P7547086214189307918.a n = (A079901 n : ℚ)

end A079901

/-! ## A079901.P15634783984893445057

`A003056(n)^(A057554(2*n+1)%63)`
-/

namespace A079901.P15634783984893445057
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003056 n : ℚ) ^ (Int.tmod (A057554 (2 * n + 1)) 63 : ℤ)

end

end A079901.P15634783984893445057

namespace A079901

/-- `A003056(n)^(A057554(2*n+1)%63)` -/
def P15634783984893445057.Spec : Prop :=
  ∀ n, P15634783984893445057.a n = (A079901 n : ℚ)

end A079901

/-! ## A079901.P3566664317552954949

`A003056(n)^(A026100(A026098(n+1))-1)`
-/

namespace A079901.P3566664317552954949
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003056 n : ℚ) ^ (A026100 (A026098 (n + 1)).toNat - 1 : ℤ)

end

end A079901.P3566664317552954949

namespace A079901

/-- `A003056(n)^(A026100(A026098(n+1))-1)` -/
def P3566664317552954949.Spec : Prop :=
  ∀ n, P3566664317552954949.a n = (A079901 n : ℚ)

end A079901

/-! ## A079901.P1740923639899816132

`A007318(1-A002262(n)+n)^A002262(n)`
-/

namespace A079901.P1740923639899816132
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007318 (1 - A002262 n + (n : ℤ)).toNat : ℚ) ^ (A002262 n : ℤ)

end

end A079901.P1740923639899816132

namespace A079901

/-- `A007318(1-A002262(n)+n)^A002262(n)` -/
def P1740923639899816132.Spec : Prop :=
  ∀ n, P1740923639899816132.a n = (A079901 n : ℚ)

end A079901

/-! ## A079901.P13628383666302304342

`A398482(n)/A095888(n+1)`
-/

namespace A079901.P13628383666302304342
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A398482 n : ℚ) / (A095888 (n + 1) : ℚ)

end

end A079901.P13628383666302304342

namespace A079901

/-- `A398482(n)/A095888(n+1)` -/
def P13628383666302304342.Spec : Prop :=
  ∀ n, P13628383666302304342.a n = (A079901 n : ℚ)

end A079901

/-! ## A079901.P5594829114478223070

`A071207(A061579(n))/A007318(n)`
-/

namespace A079901.P5594829114478223070
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071207 (A061579 n).toNat : ℚ) / (A007318 n : ℚ)

end

end A079901.P5594829114478223070

namespace A079901

/-- `A071207(A061579(n))/A007318(n)` -/
def P5594829114478223070.Spec : Prop :=
  ∀ n, P5594829114478223070.a n = (A079901 n : ℚ)

end A079901

/-! ## A079901.P8096973443889298122

`A071207(A114327(n)+n)/A007318(n)`
-/

namespace A079901.P8096973443889298122
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071207 (A114327 n + (n : ℤ)).toNat : ℚ) / (A007318 n : ℚ)

end

end A079901.P8096973443889298122

namespace A079901

/-- `A071207(A114327(n)+n)/A007318(n)` -/
def P8096973443889298122.Spec : Prop :=
  ∀ n, P8096973443889298122.a n = (A079901 n : ℚ)

end A079901

/-! ## A079901.P17610129237764757886

`A003992(C(col(n)+row(n)+1, 2)+col(n))`
-/

namespace A079901.P17610129237764757886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003992 (Nat.choose (SequenceMachineLib.triCol n + SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n)

end

end A079901.P17610129237764757886

namespace A079901

/-- `A003992(C(col(n)+row(n)+1, 2)+col(n))` -/
def P17610129237764757886.Spec : Prop :=
  ∀ n, P17610129237764757886.a n = A079901 n

end A079901

/-! ## A079901.P3324506197229763908

`A153188(n)/A233543(n)`
-/

namespace A079901.P3324506197229763908
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153188 n : ℚ) / (A233543 n : ℚ)

end

end A079901.P3324506197229763908

namespace A079901

/-- `A153188(n)/A233543(n)` -/
def P3324506197229763908.Spec : Prop :=
  ∀ n, P3324506197229763908.a n = (A079901 n : ℚ)

end A079901

/-!
# A079903: a(n) = (9n^4 - 18n^3 + 18n^2 - 9n + 2)/2.

The programs for A079903, the canonical program `A079903.P16053741885466887550` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079903 has offset 1).

The definition of A079903 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A079903.anchor (n : ℕ) : (A079903 (n + 1) : ℚ) = ((9 * (n + 1) ^ 4 : ℤ) - (18 * (n + 1) ^ 3 : ℤ) + (18 * (n + 1) ^ 2 : ℤ) - (9 * (n + 1) : ℤ) + 2 : ℚ) / 2` in `Proof.A079.A079903`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A079903.P17469292577119012646

`ogf((1+23x+60x^2+23x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A079903.P17469292577119012646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 23, 60, 23, 1] [1, -5, 10, -10, 5, -1] n

end

end A079903.P17469292577119012646

namespace A079903

/-- `ogf((1+23x+60x^2+23x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P17469292577119012646.Spec : Prop :=
  ∀ n, P17469292577119012646.a n = A079903 (n + 1)

end A079903

/-! ## A079903.P14427449765344040203

`(((9*(n+1)-18)*(n+1)+18)*(n+1)-9)*(n+1)/2+1`
-/

namespace A079903.P14427449765344040203
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((((9 * (n + 1) : ℤ) - 18) * (n + 1 : ℤ) + 18) * (n + 1 : ℤ) - 9) * (n + 1 : ℤ) : ℚ) / 2 + 1

end

end A079903.P14427449765344040203

namespace A079903

/-- `(((9*(n+1)-18)*(n+1)+18)*(n+1)-9)*(n+1)/2+1` -/
def P14427449765344040203.Spec : Prop :=
  ∀ n, P14427449765344040203.a n = (A079903 (n + 1) : ℚ)

end A079903

/-! ## A079903.P16053741885466887550

`(9*(n+1)^4-18*(n+1)^3+18*(n+1)²-9*(n+1)+2)/2`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079903

/-- `(9*(n+1)^4-18*(n+1)^3+18*(n+1)²-9*(n+1)+2)/2` -/
def P16053741885466887550.Spec : Prop :=
  ∀ n, P16053741885466887550.a n = (A079903 (n + 1) : ℚ)

end A079903

/-! ## A079903.P137626731644437167

`C(2+∑[6*n], 2)`
-/

namespace A079903.P137626731644437167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 + ∑ j ∈ Finset.range (n + 1), f1 j) 2

end

end A079903.P137626731644437167

namespace A079903

/-- `C(2+∑[6*n], 2)` -/
def P137626731644437167.Spec : Prop :=
  ∀ n, (P137626731644437167.a n : ℤ) = A079903 (n + 1)

end A079903

/-! ## A079903.P7869838675895316541

`Δ[n^3]+C(Δ[n^3], 2)`
-/

namespace A079903.P7869838675895316541
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + (Nat.choose ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat 2 : ℤ)

end

end A079903.P7869838675895316541

namespace A079903

/-- `Δ[n^3]+C(Δ[n^3], 2)` -/
def P7869838675895316541.Spec : Prop :=
  ∀ n, P7869838675895316541.a n = A079903 (n + 1)

end A079903

/-! ## A079903.P2177759856129923058

`∑[floor(3/acot(n))]*Δ[n^3]`
-/

namespace A079903.P2177759856129923058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊3 / SequenceMachineLib.acot (n : ℝ)⌋

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

end

end A079903.P2177759856129923058

namespace A079903

/-- `∑[floor(3/acot(n))]*Δ[n^3]` -/
def P2177759856129923058.Spec : Prop :=
  ∀ n, P2177759856129923058.a n = A079903 (n + 1)

end A079903

/-! ## A079903.P6823080585260465778

`A003215(n)*A005448(n+1)`
-/

namespace A079903.P6823080585260465778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003215 n * A005448 (n + 1)

end

end A079903.P6823080585260465778

namespace A079903

/-- `A003215(n)*A005448(n+1)` -/
def P6823080585260465778.Spec : Prop :=
  ∀ n, P6823080585260465778.a n = A079903 (n + 1)

end A079903

/-! ## A079903.P3848292502373679157

`(A045943(n)+1)*A003215(n)`
-/

namespace A079903.P3848292502373679157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A045943 n + 1) * A003215 n

end

end A079903.P3848292502373679157

namespace A079903

/-- `(A045943(n)+1)*A003215(n)` -/
def P3848292502373679157.Spec : Prop :=
  ∀ n, P3848292502373679157.a n = A079903 (n + 1)

end A079903

/-! ## A079903.P5368999900542334623

`lcm(Δ[n^3], Δ[A006003(n)])`
-/

namespace A079903.P5368999900542334623
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006003 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) (f2 (n + 1) - f2 n)

end

end A079903.P5368999900542334623

namespace A079903

/-- `lcm(Δ[n^3], Δ[A006003(n)])` -/
def P5368999900542334623.Spec : Prop :=
  ∀ n, (P5368999900542334623.a n : ℤ) = A079903 (n + 1)

end A079903

/-! ## A079903.P9179423354065020576

`(A143208(n+2)+A139482(n+2))*A005448(n+1)`
-/

namespace A079903.P9179423354065020576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A143208 (n + 2) + A139482 (n + 2)) * A005448 (n + 1)

end

end A079903.P9179423354065020576

namespace A079903

/-- `(A143208(n+2)+A139482(n+2))*A005448(n+1)` -/
def P9179423354065020576.Spec : Prop :=
  ∀ n, P9179423354065020576.a n = A079903 (n + 1)

end A079903

/-! ## A079903.P10956075569776303700

`A005448(n+1)*A077043(2*n+1)`
-/

namespace A079903.P10956075569776303700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005448 (n + 1) * A077043 (2 * n + 1)

end

end A079903.P10956075569776303700

namespace A079903

/-- `A005448(n+1)*A077043(2*n+1)` -/
def P10956075569776303700.Spec : Prop :=
  ∀ n, P10956075569776303700.a n = A079903 (n + 1)

end A079903

/-! ## A079903.P7067903247650206780

`A272399(∑[n]+1)`
-/

namespace A079903.P7067903247650206780
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272399 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A079903.P7067903247650206780

namespace A079903

/-- `A272399(∑[n]+1)` -/
def P7067903247650206780.Spec : Prop :=
  ∀ n, P7067903247650206780.a n = A079903 (n + 1)

end A079903

/-! ## A079903.P16062568591661836745

`(n²+A000217(2*n+1))*A016777(A000217(n))`
-/

namespace A079903.P16062568591661836745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) + A000217 (2 * n + 1)) * A016777 (A000217 n).toNat

end

end A079903.P16062568591661836745

namespace A079903

/-- `(n²+A000217(2*n+1))*A016777(A000217(n))` -/
def P16062568591661836745.Spec : Prop :=
  ∀ n, P16062568591661836745.a n = A079903 (n + 1)

end A079903

/-! ## A079903.P1437078770755580509

`A000217(Δ[n^3])`
-/

namespace A079903.P1437078770755580509
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A079903.P1437078770755580509

namespace A079903

/-- `A000217(Δ[n^3])` -/
def P1437078770755580509.Spec : Prop :=
  ∀ n, P1437078770755580509.a n = A079903 (n + 1)

end A079903

/-! ## A079903.P17534797604397597591

`A060544(n²+n+1)`
-/

namespace A079903.P17534797604397597591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060544 (n ^ 2 + n + 1)

end

end A079903.P17534797604397597591

namespace A079903

/-- `A060544(n²+n+1)` -/
def P17534797604397597591.Spec : Prop :=
  ∀ n, P17534797604397597591.a n = A079903 (n + 1)

end A079903

/-!
# A079904: Triangle read by rows: T(n, k) = n*k, 0 <= k <= n.

The programs for A079904, the canonical program `A079904.P681072687927778273` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079904 has offset 0).

The definition of A079904 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `col(n)*row(n)` (program `A079904.P681072687927778273`, by `A079904.P681072687927778273.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A079904.P681072687927778273

`col(n)*row(n)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079904

/-- `col(n)*row(n)` -/
def P681072687927778273.Spec : Prop :=
  ∀ n, (P681072687927778273.a n : ℤ) = A079904 n

theorem P681072687927778273.correct : P681072687927778273.Spec := by
  intro n
  simp only [A079904]

end A079904

/-! ## A079904.P16490908950673954302

`row(n)*col(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A079904.P16490908950673954302
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n * SequenceMachineLib.triCol n

end

end A079904.P16490908950673954302

namespace A079904

/-- `row(n)*col(n)` -/
def P16490908950673954302.Spec : Prop :=
  ∀ n, (P16490908950673954302.a n : ℤ) = A079904 n

/-- Found by the tactic `unfold_ring`. -/
theorem P16490908950673954302.correct : P16490908950673954302.Spec := by
  intro n
  simp only [A079904, Nat.add_sub_cancel, A079904.P16490908950673954302.a, A079904.P681072687927778273.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A079904

/-! ## A079904.P5519601351083989384

`∑[abs(T(n-1,k))]*col(n)` with `a(0)=0, a(1)=1`
-/

namespace A079904.P5519601351083989384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * SequenceMachineLib.triCol n

end

end A079904.P5519601351083989384

namespace A079904

/-- `∑[abs(T(n-1,k))]*col(n)` -/
def P5519601351083989384.Spec : Prop :=
  ∀ n, (P5519601351083989384.a n : ℤ) = A079904 n

end A079904

/-! ## A079904.P5143802683792766485

`∑[char[∑[1+n]]]*col(n)`
-/

namespace A079904.P5143802683792766485
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * SequenceMachineLib.triCol n

end

end A079904.P5143802683792766485

namespace A079904

/-- `∑[char[∑[1+n]]]*col(n)` -/
def P5143802683792766485.Spec : Prop :=
  ∀ n, (P5143802683792766485.a n : ℤ) = A079904 n

end A079904

/-! ## A079904.P5885970752117442211

`col(n)*(∑[char[∑[n]]]-1)`
-/

namespace A079904.P5885970752117442211
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℤ) * (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1)

end

end A079904.P5885970752117442211

namespace A079904

/-- `col(n)*(∑[char[∑[n]]]-1)` -/
def P5885970752117442211.Spec : Prop :=
  ∀ n, P5885970752117442211.a n = A079904 n

end A079904

/-! ## A079904.P17268384373171445802

`(n-C(row(n)+1, 2))*row(n)`
-/

namespace A079904.P17268384373171445802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - (Nat.choose (SequenceMachineLib.triRow n + 1) 2 : ℤ)) * (SequenceMachineLib.triRow n : ℤ)

end

end A079904.P17268384373171445802

namespace A079904

/-- `(n-C(row(n)+1, 2))*row(n)` -/
def P17268384373171445802.Spec : Prop :=
  ∀ n, P17268384373171445802.a n = A079904 n

end A079904

/-! ## A079904.P7278741833471650638

`row(n)*A002262(n)`
-/

namespace A079904.P7278741833471650638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) * A002262 n

end

end A079904.P7278741833471650638

namespace A079904

/-- `row(n)*A002262(n)` -/
def P7278741833471650638.Spec : Prop :=
  ∀ n, P7278741833471650638.a n = A079904 n

/-- Found by the tactic `unfold_references`. -/
theorem P7278741833471650638.correct : P7278741833471650638.Spec := by
  intro n
  simp only [A079904, Nat.add_sub_cancel, A079904.P7278741833471650638.a, A079904.P681072687927778273.a, A002262, A002262.P17823619022233514403.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079904

/-! ## A079904.P15499997979219404657

`A144204(n+1)+1`
-/

namespace A079904.P15499997979219404657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144204 (n + 1) + 1

end

end A079904.P15499997979219404657

namespace A079904

/-- `A144204(n+1)+1` -/
def P15499997979219404657.Spec : Prop :=
  ∀ n, P15499997979219404657.a n = A079904 n

/-- Found by the tactic `unfold_references`. -/
theorem P15499997979219404657.correct : P15499997979219404657.Spec := by
  intro n
  simp only [A079904, Nat.add_sub_cancel, A079904.P15499997979219404657.a, A079904.P681072687927778273.a, A144204, A144204.P8638300400995235908.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079904

/-! ## A079904.P1795222969403769225

`A076110(n+1)-1`
-/

namespace A079904.P1795222969403769225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076110 (n + 1) - 1

end

end A079904.P1795222969403769225

namespace A079904

/-- `A076110(n+1)-1` -/
def P1795222969403769225.Spec : Prop :=
  ∀ n, P1795222969403769225.a n = A079904 n

/-- Found by the tactic `unfold_references`. -/
theorem P1795222969403769225.correct : P1795222969403769225.Spec := by
  intro n
  simp only [A079904, Nat.add_sub_cancel, A079904.P1795222969403769225.a, A079904.P681072687927778273.a, A076110, A076110.P1795246513683719096.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079904

/-! ## A079904.P16214592013687405169

`∑[char[∑[n+1]]]²-A091435(n)`
-/

namespace A079904.P16214592013687405169
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - A091435 n

end

end A079904.P16214592013687405169

namespace A079904

/-- `∑[char[∑[n+1]]]²-A091435(n)` -/
def P16214592013687405169.Spec : Prop :=
  ∀ n, P16214592013687405169.a n = A079904 n

end A079904

/-! ## A079904.P7404453923390853498

`(A002260(n+1)-1)*∑[char[∑[n+1]]]`
-/

namespace A079904.P7404453923390853498
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002260 (n + 1) - 1) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A079904.P7404453923390853498

namespace A079904

/-- `(A002260(n+1)-1)*∑[char[∑[n+1]]]` -/
def P7404453923390853498.Spec : Prop :=
  ∀ n, P7404453923390853498.a n = A079904 n

end A079904

/-! ## A079904.P8011707399043750662

`A143844(n)+A004247(n)`
-/

namespace A079904.P8011707399043750662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143844 n + A004247 n

end

end A079904.P8011707399043750662

namespace A079904

/-- `A143844(n)+A004247(n)` -/
def P8011707399043750662.Spec : Prop :=
  ∀ n, P8011707399043750662.a n = A079904 n

/-- Found by the tactic `unfold_references`. -/
theorem P8011707399043750662.correct : P8011707399043750662.Spec := by
  intro n
  simp only [A079904, Nat.add_sub_cancel, A079904.P8011707399043750662.a, A079904.P681072687927778273.a, A004247, A004247.P2751605162508615148.a, A143844, A143844.P13341456288637914710.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079904

/-! ## A079904.P11500301725221224682

`A112367(n)+A087401(n)`
-/

namespace A079904.P11500301725221224682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112367 n + A087401 n

end

end A079904.P11500301725221224682

namespace A079904

/-- `A112367(n)+A087401(n)` -/
def P11500301725221224682.Spec : Prop :=
  ∀ n, P11500301725221224682.a n = A079904 n

/-- Found by the tactic `unfold_references`. -/
theorem P11500301725221224682.correct : P11500301725221224682.Spec := by
  intro n
  simp only [A079904, Nat.add_sub_cancel, A079904.P11500301725221224682.a, A079904.P681072687927778273.a, A087401, A087401.P10568550885334757291.a, A112367, A112367.P5378126856570841990.a, A000217, A000217.P10269402890581615239.a, A057944, A057944.P16851463738746886639.a, A003056, A003056.P5318256527314048597.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A079904

/-! ## A079904.P5763278809266024306

`A069011(n)-A073254(n)`
-/

namespace A079904.P5763278809266024306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069011 n - A073254 n

end

end A079904.P5763278809266024306

namespace A079904

/-- `A069011(n)-A073254(n)` -/
def P5763278809266024306.Spec : Prop :=
  ∀ n, P5763278809266024306.a n = A079904 n

/-- Found by the tactic `unfold_references`. -/
theorem P5763278809266024306.correct : P5763278809266024306.Spec := by
  intro n
  simp only [A079904, Nat.add_sub_cancel, A079904.P5763278809266024306.a, A079904.P681072687927778273.a, A069011, A069011.P12730965949212328677.a, A073254, A073254.P5875854829665146571.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079904

/-! ## A079904.P8010544481285988955

`A126890(n)-A057944(n)`
-/

namespace A079904.P8010544481285988955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126890 n - A057944 n

end

end A079904.P8010544481285988955

namespace A079904

/-- `A126890(n)-A057944(n)` -/
def P8010544481285988955.Spec : Prop :=
  ∀ n, P8010544481285988955.a n = A079904 n

end A079904

/-! ## A079904.P112738968153820737

`A159797(n)-A025581(n)`
-/

namespace A079904.P112738968153820737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159797 n - A025581 n

end

end A079904.P112738968153820737

namespace A079904

/-- `A159797(n)-A025581(n)` -/
def P112738968153820737.Spec : Prop :=
  ∀ n, P112738968153820737.a n = A079904 n

/-- Found by the tactic `unfold_references`. -/
theorem P112738968153820737.correct : P112738968153820737.Spec := by
  intro n
  simp only [A079904, Nat.add_sub_cancel, A079904.P112738968153820737.a, A079904.P681072687927778273.a, A025581, A025581.P16112744757063613497.a, A159797, A159797.P12777153155351090962.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079904

/-! ## A079904.P18434983473455328145

`A132111(n)-A069011(n)`
-/

namespace A079904.P18434983473455328145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132111 n - A069011 n

end

end A079904.P18434983473455328145

namespace A079904

/-- `A132111(n)-A069011(n)` -/
def P18434983473455328145.Spec : Prop :=
  ∀ n, P18434983473455328145.a n = A079904 n

/-- Found by the tactic `unfold_references`. -/
theorem P18434983473455328145.correct : P18434983473455328145.Spec := by
  intro n
  simp only [A079904, Nat.add_sub_cancel, A079904.P18434983473455328145.a, A079904.P681072687927778273.a, A069011, A069011.P12730965949212328677.a, A132111, A132111.P14495534047387877315.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079904

/-! ## A079904.P4078417384507553897

`A281385(n)-A335821(n)`
-/

namespace A079904.P4078417384507553897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281385 n - A335821 n

end

end A079904.P4078417384507553897

namespace A079904

/-- `A281385(n)-A335821(n)` -/
def P4078417384507553897.Spec : Prop :=
  ∀ n, P4078417384507553897.a n = A079904 n

/-- Found by the tactic `unfold_references`. -/
theorem P4078417384507553897.correct : P4078417384507553897.Spec := by
  intro n
  simp only [A079904, Nat.add_sub_cancel, A079904.P4078417384507553897.a, A079904.P681072687927778273.a, A281385, A281385.P1365053129118161988.a, A335821, A335821.P109563387027522563.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079904

/-! ## A079904.P2737241221988550936

`A002262(n)*A003056(n)`
-/

namespace A079904.P2737241221988550936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n * A003056 n

end

end A079904.P2737241221988550936

namespace A079904

/-- `A002262(n)*A003056(n)` -/
def P2737241221988550936.Spec : Prop :=
  ∀ n, P2737241221988550936.a n = A079904 n

end A079904

/-! ## A079904.P4928416280162683494

`A004247(n)+A002262(n)²`
-/

namespace A079904.P4928416280162683494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004247 n + A002262 n ^ 2

end

end A079904.P4928416280162683494

namespace A079904

/-- `A004247(n)+A002262(n)²` -/
def P4928416280162683494.Spec : Prop :=
  ∀ n, P4928416280162683494.a n = A079904 n

/-- Found by the tactic `unfold_references`. -/
theorem P4928416280162683494.correct : P4928416280162683494.Spec := by
  intro n
  simp only [A079904, Nat.add_sub_cancel, A079904.P4928416280162683494.a, A079904.P681072687927778273.a, A002262, A002262.P17823619022233514403.a, A004247, A004247.P2751605162508615148.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079904

/-!
# A079905: a(1)=1; then a(n) is smallest positive integer which is consistent with sequence being monotonically increasing and satisfying a(a(n)) = 2n+1 for n>1.

The programs for A079905, the canonical program `A079905.P13453434443057595003` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079905 has offset 1).

The definition of A079905 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A079905.P17100328905438956613

`lt[xor(n, lcm(2, n)/2), n]`
-/

namespace A079905.P17100328905438956613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (SequenceMachineLib.roundAway ((Nat.lcm 2 n : ℚ) / 2))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A079905.P17100328905438956613

namespace A079905

/-- `lt[xor(n, lcm(2, n)/2), n]` -/
def P17100328905438956613.Spec : Prop :=
  ∀ n, (P17100328905438956613.a n : ℤ) = A079905 (n + 1)

end A079905

/-! ## A079905.P4314473782471811318

`lt[xor(n, floor(n/2))*(-1)^n, n]`
-/

namespace A079905.P4314473782471811318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) ⌊(n : ℚ) / 2⌋ * (-1) ^ n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A079905.P4314473782471811318

namespace A079905

/-- `lt[xor(n, floor(n/2))*(-1)^n, n]` -/
def P4314473782471811318.Spec : Prop :=
  ∀ n, (P4314473782471811318.a n : ℤ) = A079905 (n + 1)

end A079905

/-! ## A079905.P14056436734061926576

`lt[xor(n, floor(n/2))/(-1)^n, n]`
-/

namespace A079905.P14056436734061926576
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.xor (n : ℤ) ⌊(n : ℚ) / 2⌋ : ℚ) / ((-1) ^ n : ℚ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A079905.P14056436734061926576

namespace A079905

/-- `lt[xor(n, floor(n/2))/(-1)^n, n]` -/
def P14056436734061926576.Spec : Prop :=
  ∀ n, (P14056436734061926576.a n : ℤ) = A079905 (n + 1)

end A079905

/-! ## A079905.P13453434443057595003

`lt[xor(and(n, n+1), a(n-1)), n]` with `a(0)=0`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079905

/-- `lt[xor(and(n, n+1), a(n-1)), n]` -/
def P13453434443057595003.Spec : Prop :=
  ∀ n, (P13453434443057595003.a n : ℤ) = A079905 (n + 1)

theorem P13453434443057595003.correct : P13453434443057595003.Spec := by
  intro n
  simp only [A079905, Nat.add_sub_cancel]

end A079905

/-! ## A079905.P14606811696898373968

`∑[abs(a(floor((n-1)/2)))]` with `a(0)=1, a(1)=2, a(2)=2, a(3)=1, a(4)=1, a(5)=2`
-/

namespace A079905.P14606811696898373968
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 2, 1, 1, 2] fun n f1 =>
  f1 ⌊((n : ℤ) - 1 : ℚ) / 2⌋.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079905.P14606811696898373968

namespace A079905

/-- `∑[abs(a(floor((n-1)/2)))]` -/
def P14606811696898373968.Spec : Prop :=
  ∀ n, (P14606811696898373968.a n : ℤ) = A079905 (n + 1)

end A079905

/-! ## A079905.P14412370182529234052

`lt[xor(n+1, 2-a(n-1)), 2*n]` with `a(0)=3`
-/

namespace A079905.P14412370182529234052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  Int.xor (n + 1 : ℤ) (2 - f1 (n - 1))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A079905.P14412370182529234052

namespace A079905

/-- `lt[xor(n+1, 2-a(n-1)), 2*n]` -/
def P14412370182529234052.Spec : Prop :=
  ∀ n, (P14412370182529234052.a n : ℤ) = A079905 (n + 1)

end A079905

/-! ## A079905.P3433930816363617853

`lt[a(floor(n/2))*2, n^(n%2)]` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A079905.P3433930816363617853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1] fun n f1 =>
  f1 ⌊(n : ℚ) / 2⌋.toNat * 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ (n % 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A079905.P3433930816363617853

namespace A079905

/-- `lt[a(floor(n/2))*2, n^(n%2)]` -/
def P3433930816363617853.Spec : Prop :=
  ∀ n, (P3433930816363617853.a n : ℤ) = A079905 (n + 1)

end A079905

/-! ## A079905.P11810304270126174283

`lt[A003188(n), lcm(2, n)]`
-/

namespace A079905.P11810304270126174283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003188 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A079905.P11810304270126174283

namespace A079905

/-- `lt[A003188(n), lcm(2, n)]` -/
def P11810304270126174283.Spec : Prop :=
  ∀ n, (P11810304270126174283.a n : ℤ) = A079905 (n + 1)

end A079905

/-! ## A079905.P10212675855158978503

`comp[A346303(n+1)]+1`
-/

namespace A079905.P10212675855158978503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346303 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A079905.P10212675855158978503

namespace A079905

/-- `comp[A346303(n+1)]+1` -/
def P10212675855158978503.Spec : Prop :=
  ∀ n, (P10212675855158978503.a n : ℤ) = A079905 (n + 1)

end A079905

/-! ## A079905.P10370915335407674843

`comp[2*A004761(n+1)]`
-/

namespace A079905.P10370915335407674843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A004761 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A079905.P10370915335407674843

namespace A079905

/-- `comp[2*A004761(n+1)]` -/
def P10370915335407674843.Spec : Prop :=
  ∀ n, (P10370915335407674843.a n : ℤ) = A079905 (n + 1)

end A079905

/-! ## A079905.P845585955391007154

`comp[2*comp[A004755(n+1)]]`
-/

namespace A079905.P845585955391007154
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004755 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A079905.P845585955391007154

namespace A079905

/-- `comp[2*comp[A004755(n+1)]]` -/
def P845585955391007154.Spec : Prop :=
  ∀ n, (P845585955391007154.a n : ℤ) = A079905 (n + 1)

end A079905

/-! ## A079905.P682452428532074208

`floor(A007378(n+2)-acot(n))`
-/

namespace A079905.P682452428532074208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A007378 (n + 2) : ℝ) - SequenceMachineLib.acot (n : ℝ)⌋

end

end A079905.P682452428532074208

namespace A079905

/-- `floor(A007378(n+2)-acot(n))` -/
def P682452428532074208.Spec : Prop :=
  ∀ n, P682452428532074208.a n = A079905 (n + 1)

end A079905

/-! ## A079905.P16383093804178852784

`comp[A171757(n+1)-1]+1`
-/

namespace A079905.P16383093804178852784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171757 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A079905.P16383093804178852784

namespace A079905

/-- `comp[A171757(n+1)-1]+1` -/
def P16383093804178852784.Spec : Prop :=
  ∀ n, (P16383093804178852784.a n : ℤ) = A079905 (n + 1)

end A079905

/-! ## A079905.P16734390471322263761

`∑[and(1, A346040(n+1))]+n`
-/

namespace A079905.P16734390471322263761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A346040 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A079905.P16734390471322263761

namespace A079905

/-- `∑[and(1, A346040(n+1))]+n` -/
def P16734390471322263761.Spec : Prop :=
  ∀ n, P16734390471322263761.a n = A079905 (n + 1)

end A079905

/-! ## A079905.P12041320836111002387

`A080637(n+1)^ceil(abs(sin(n)))`
-/

namespace A079905.P12041320836111002387
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080637 (n + 1) : ℚ) ^ (⌈|Real.sin (n : ℝ)|⌉ : ℤ)

end

end A079905.P12041320836111002387

namespace A079905

/-- `A080637(n+1)^ceil(abs(sin(n)))` -/
def P12041320836111002387.Spec : Prop :=
  ∀ n, P12041320836111002387.a n = (A079905 (n + 1) : ℚ)

end A079905

/-! ## A079905.P2196152502781098682

`∪[2*n+1, A079946(n+1)]`
-/

namespace A079905.P2196152502781098682
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079946 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A079905.P2196152502781098682

namespace A079905

/-- `∪[2*n+1, A079946(n+1)]` -/
def P2196152502781098682.Spec : Prop :=
  ∀ n, (P2196152502781098682.a n : ℤ) = A079905 (n + 1)

end A079905

/-! ## A079905.P10817783606493095853

`∪[2*n+1, A004760(n+2)]`
-/

namespace A079905.P10817783606493095853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004760 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A079905.P10817783606493095853

namespace A079905

/-- `∪[2*n+1, A004760(n+2)]` -/
def P10817783606493095853.Spec : Prop :=
  ∀ n, (P10817783606493095853.a n : ℤ) = A079905 (n + 1)

end A079905

/-! ## A079905.P17342979675862500372

`∪[2*n+1, A080637(n+2)]`
-/

namespace A079905.P17342979675862500372
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080637 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A079905.P17342979675862500372

namespace A079905

/-- `∪[2*n+1, A080637(n+2)]` -/
def P17342979675862500372.Spec : Prop :=
  ∀ n, (P17342979675862500372.a n : ℤ) = A079905 (n + 1)

end A079905

/-! ## A079905.P1281018007145355930

`∪[2*n+1, A206332(n+2)]`
-/

namespace A079905.P1281018007145355930
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206332 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A079905.P1281018007145355930

namespace A079905

/-- `∪[2*n+1, A206332(n+2)]` -/
def P1281018007145355930.Spec : Prop :=
  ∀ n, (P1281018007145355930.a n : ℤ) = A079905 (n + 1)

end A079905

/-! ## A079905.P6011779445001327616

`∪[2*n+1, A346301(n+3)]`
-/

namespace A079905.P6011779445001327616
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346301 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A079905.P6011779445001327616

namespace A079905

/-- `∪[2*n+1, A346301(n+3)]` -/
def P6011779445001327616.Spec : Prop :=
  ∀ n, (P6011779445001327616.a n : ℤ) = A079905 (n + 1)

end A079905

/-!
# A079908: Solution to the Dancing School Problem with 3 girls and n+3 boys: f(3,n).

The programs for A079908, the canonical program `A079908.P2800468205617456520` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079908 has offset 0).

The definition of A079908 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079908.P17828496687801712196

`max(1, n^3+3*n)`
-/

namespace A079908.P17828496687801712196
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  max 1 (n ^ 3 + 3 * n)

end

end A079908.P17828496687801712196

namespace A079908

/-- `max(1, n^3+3*n)` -/
def P17828496687801712196.Spec : Prop :=
  ∀ n, (P17828496687801712196.a n : ℤ) = A079908 n

end A079908

/-! ## A079908.P6100863734800790264

`ogf((1+4x^2+x^4)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A079908.P6100863734800790264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 4, 0, 1] [1, -4, 6, -4, 1] n

end

end A079908.P6100863734800790264

namespace A079908

/-- `ogf((1+4x^2+x^4)/(1-4x+6x^2-4x^3+x^4))` -/
def P6100863734800790264.Spec : Prop :=
  ∀ n, P6100863734800790264.a n = A079908 n

/-- Found by the tactic `generating_function`. -/
theorem P6100863734800790264.correct : P6100863734800790264.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079908, Nat.add_sub_cancel, A079908.P6100863734800790264.a, A079908.P2800468205617456520.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079908

/-! ## A079908.P2800468205617456520

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=4, a(2)=14, a(3)=36, a(4)=76`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079908

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P2800468205617456520.Spec : Prop :=
  ∀ n, P2800468205617456520.a n = A079908 n

theorem P2800468205617456520.correct : P2800468205617456520.Spec := by
  intro n
  simp only [A079908]

end A079908

/-! ## A079908.P3696059596904314260

`round(sqrt(n^6+1))+3*n`
-/

namespace A079908.P3696059596904314260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (n ^ 6 + 1 : ℝ)) + (3 * n : ℤ)

end

end A079908.P3696059596904314260

namespace A079908

/-- `round(sqrt(n^6+1))+3*n` -/
def P3696059596904314260.Spec : Prop :=
  ∀ n, P3696059596904314260.a n = A079908 n

end A079908

/-! ## A079908.P8089766374661811046

`n*(3%a(n-1)+n²)` with `a(0)=1, a(1)=4`
-/

namespace A079908.P8089766374661811046
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  n * (3 % a (n - 1) + n ^ 2)

end

end A079908.P8089766374661811046

namespace A079908

/-- `n*(3%a(n-1)+n²)` -/
def P8089766374661811046.Spec : Prop :=
  ∀ n, (P8089766374661811046.a n : ℤ) = A079908 n

end A079908

/-! ## A079908.P10259214522957002320

`n*(n^(2%a(n-1))+3)` with `a(0)=1`
-/

namespace A079908.P10259214522957002320
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  n * (n ^ (2 % a (n - 1)) + 3)

end

end A079908.P10259214522957002320

namespace A079908

/-- `n*(n^(2%a(n-1))+3)` -/
def P10259214522957002320.Spec : Prop :=
  ∀ n, (P10259214522957002320.a n : ℤ) = A079908 n

end A079908

/-! ## A079908.P14498493957220889519

`n*(n^gcd(2, a(n-1))+3)` with `a(0)=1`
-/

namespace A079908.P14498493957220889519
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  n * (n ^ Nat.gcd 2 (a (n - 1)) + 3)

end

end A079908.P14498493957220889519

namespace A079908

/-- `n*(n^gcd(2, a(n-1))+3)` -/
def P14498493957220889519.Spec : Prop :=
  ∀ n, (P14498493957220889519.a n : ℤ) = A079908 n

end A079908

/-! ## A079908.P2008152916978353967

`n*(a(n-1)/floor(a(n-1))+n²+2)` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A079908.P2008152916978353967
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℚ) * (a (n - 1) / (⌊a (n - 1)⌋ : ℚ) + (n ^ 2 + 2 : ℚ))

end

end A079908.P2008152916978353967

namespace A079908

/-- `n*(a(n-1)/floor(a(n-1))+n²+2)` -/
def P2008152916978353967.Spec : Prop :=
  ∀ n, P2008152916978353967.a n = (A079908 n : ℚ)

end A079908

/-! ## A079908.P1956199148474943024

`n*(a(n-1)/floor(a(n-1))+n*n+2)` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A079908.P1956199148474943024
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℚ) * (a (n - 1) / (⌊a (n - 1)⌋ : ℚ) + (n * n : ℚ) + 2)

end

end A079908.P1956199148474943024

namespace A079908

/-- `n*(a(n-1)/floor(a(n-1))+n*n+2)` -/
def P1956199148474943024.Spec : Prop :=
  ∀ n, P1956199148474943024.a n = (A079908 n : ℚ)

end A079908

/-! ## A079908.P2446528915377297439

`xor(A005491(n), A057427(n))`
-/

namespace A079908.P2446528915377297439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A005491 n) (A057427 n)

end

end A079908.P2446528915377297439

namespace A079908

/-- `xor(A005491(n), A057427(n))` -/
def P2446528915377297439.Spec : Prop :=
  ∀ n, P2446528915377297439.a n = A079908 n

end A079908

/-! ## A079908.P4188197854411978319

`(A122553(n)+n²)*A028310(n)`
-/

namespace A079908.P4188197854411978319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A122553 n + (n ^ 2 : ℤ)) * A028310 n

end

end A079908.P4188197854411978319

namespace A079908

/-- `(A122553(n)+n²)*A028310(n)` -/
def P4188197854411978319.Spec : Prop :=
  ∀ n, P4188197854411978319.a n = A079908 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4188197854411978319.correct : P4188197854411978319.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079908] [A079908.P4188197854411978319.a, A079908.P2800468205617456520.a] [A028310, A028310.P18130301328277559831.a, A122553, A122553.P3927573479016407879.a]

end A079908

/-! ## A079908.P2123159284417212265

`abs(A000007(n)-A007531(n+1)-4*n)`
-/

namespace A079908.P2123159284417212265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000007 n - A007531 (n + 1) - (4 * n : ℤ)|

end

end A079908.P2123159284417212265

namespace A079908

/-- `abs(A000007(n)-A007531(n+1)-4*n)` -/
def P2123159284417212265.Spec : Prop :=
  ∀ n, P2123159284417212265.a n = A079908 n

end A079908

/-!
# A079909: Solution to the Dancing School Problem with 4 girls and n+4 boys: f(4,n).

The programs for A079909, the canonical program `A079909.P13376345747239587242` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079909 has offset 0).

The definition of A079909 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079909.P13376345747239587242

`ogf((1+11x^2+11x^4+x^6)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079909

/-- `ogf((1+11x^2+11x^4+x^6)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P13376345747239587242.Spec : Prop :=
  ∀ n, P13376345747239587242.a n = A079909 n

theorem P13376345747239587242.correct : P13376345747239587242.Spec := by
  intro n
  simp only [A079909]

end A079909

/-!
# A079910: Solution to the Dancing School Problem with 5 girls and n+5 boys: f(5,n).

The programs for A079910, the canonical program `A079910.P8954237850486187325` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079910 has offset 0).

The definition of A079910 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079910.P8954237850486187325

`ogf((1+25x^2+6x^3+51x^4+20x^5+11x^6+6x^7)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079910

/-- `ogf((1+25x^2+6x^3+51x^4+20x^5+11x^6+6x^7)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P8954237850486187325.Spec : Prop :=
  ∀ n, P8954237850486187325.a n = A079910 n

theorem P8954237850486187325.correct : P8954237850486187325.Spec := by
  intro n
  simp only [A079910]

end A079910

/-! ## A079910.P4223004563803328903

`A248944(A167499(n+2))%A250347(n+1)`
-/

namespace A079910.P4223004563803328903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A248944 (A167499 (n + 2)).toNat) (A250347 (n + 1))

end

end A079910.P4223004563803328903

namespace A079910

/-- `A248944(A167499(n+2))%A250347(n+1)` -/
def P4223004563803328903.Spec : Prop :=
  ∀ n, P4223004563803328903.a n = A079910 n

end A079910

/-! ## A079910.P7883167918474980638

`A248944(A167499(n+2))%A022136(A004937(n))`
-/

namespace A079910.P7883167918474980638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A248944 (A167499 (n + 2)).toNat) (A022136 (A004937 n).toNat)

end

end A079910.P7883167918474980638

namespace A079910

/-- `A248944(A167499(n+2))%A022136(A004937(n))` -/
def P7883167918474980638.Spec : Prop :=
  ∀ n, P7883167918474980638.a n = A079910 n

end A079910

/-! ## A079910.P10579003560108811793

`A248944(A167499(n+2))^A001221(A006005(n+1))`
-/

namespace A079910.P10579003560108811793
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A248944 (A167499 (n + 2)).toNat : ℚ) ^ (A001221 (A006005 (n + 1)).toNat : ℤ)

end

end A079910.P10579003560108811793

namespace A079910

/-- `A248944(A167499(n+2))^A001221(A006005(n+1))` -/
def P10579003560108811793.Spec : Prop :=
  ∀ n, P10579003560108811793.a n = (A079910 n : ℚ)

end A079910

/-! ## A079910.P358470608690653551

`A248944(A167499(n+2))^A001221(A061142(n+1))`
-/

namespace A079910.P358470608690653551
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A248944 (A167499 (n + 2)).toNat : ℚ) ^ (A001221 (A061142 (n + 1)).toNat : ℤ)

end

end A079910.P358470608690653551

namespace A079910

/-- `A248944(A167499(n+2))^A001221(A061142(n+1))` -/
def P358470608690653551.Spec : Prop :=
  ∀ n, P358470608690653551.a n = (A079910 n : ℚ)

end A079910

/-!
# A079911: Solution to the Dancing School Problem with 6 girls and n+6 boys: f(6,n).

The programs for A079911, the canonical program `A079911.P6786731312581219655` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079911 has offset 0).

The definition of A079911 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079911.P6786731312581219655

`ogf((1+51x^2+37x^3+211x^4+105x^5+267x^6-49x^7+120x^8-29x^9+6x^10)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079911

/-- `ogf((1+51x^2+37x^3+211x^4+105x^5+267x^6-49x^7+120x^8-29x^9+6x^10)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P6786731312581219655.Spec : Prop :=
  ∀ n, P6786731312581219655.a n = A079911 n

theorem P6786731312581219655.correct : P6786731312581219655.Spec := by
  intro n
  simp only [A079911]

end A079911

/-!
# A079921: Solution to the Dancing School Problem with n girls and n+2 boys: f(n,2).

The programs for A079921, the canonical program `A079921.P12727395483835638814` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079921 has offset 1).

The definition of A079921 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079921.P16840471888800718971

`ogf((3-2x-x^2+x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A079921.P16840471888800718971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -2, -1, 1] [1, -3, 2, 1, -1] n

end

end A079921.P16840471888800718971

namespace A079921

/-- `ogf((3-2x-x^2+x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P16840471888800718971.Spec : Prop :=
  ∀ n, P16840471888800718971.a n = A079921 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16840471888800718971.correct : P16840471888800718971.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079921, Nat.add_sub_cancel, A079921.P16840471888800718971.a, A079921.P12727395483835638814.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079921

/-! ## A079921.P12727395483835638814

`a(n-1)+a(n-2)+n+1+1` with `a(0)=3, a(1)=7`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079921

/-- `a(n-1)+a(n-2)+n+1+1` -/
def P12727395483835638814.Spec : Prop :=
  ∀ n, (P12727395483835638814.a n : ℤ) = A079921 (n + 1)

theorem P12727395483835638814.correct : P12727395483835638814.Spec := by
  intro n
  simp only [A079921, Nat.add_sub_cancel]

end A079921

/-! ## A079921.P16261658220192713631

`A000045(n+6)-(n+1)-4`
-/

namespace A079921.P16261658220192713631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 6) - (n + 1 : ℤ) - 4

end

end A079921.P16261658220192713631

namespace A079921

/-- `A000045(n+6)-(n+1)-4` -/
def P16261658220192713631.Spec : Prop :=
  ∀ n, P16261658220192713631.a n = A079921 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16261658220192713631.correct : P16261658220192713631.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079921] [A079921.P16261658220192713631.a, A079921.P12727395483835638814.a] [A000045, A000045.P11838749114346432762.a]

end A079921

/-! ## A079921.P11741880873764012496

`∑[ceil(ϕ*a(n-1))]` with `a(0)=3, a(1)=4`
-/

namespace A079921.P11741880873764012496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 4] fun n f1 =>
  ⌈Real.goldenRatio * (f1 (n - 1) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079921.P11741880873764012496

namespace A079921

/-- `∑[ceil(ϕ*a(n-1))]` -/
def P11741880873764012496.Spec : Prop :=
  ∀ n, P11741880873764012496.a n = A079921 (n + 1)

end A079921

/-! ## A079921.P8601910825504507799

`∑[round(ϕ*a(n-1))]-n` with `a(0)=3`
-/

namespace A079921.P8601910825504507799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (f1 (n - 1) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A079921.P8601910825504507799

namespace A079921

/-- `∑[round(ϕ*a(n-1))]-n` -/
def P8601910825504507799.Spec : Prop :=
  ∀ n, P8601910825504507799.a n = A079921 (n + 1)

end A079921

/-! ## A079921.P13855416254036400154

`∑[floor(ϕ*a(n-1))+1]` with `a(0)=3, a(1)=4`
-/

namespace A079921.P13855416254036400154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 4] fun n f1 =>
  ⌊Real.goldenRatio * (f1 (n - 1) : ℝ)⌋ + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079921.P13855416254036400154

namespace A079921

/-- `∑[floor(ϕ*a(n-1))+1]` -/
def P13855416254036400154.Spec : Prop :=
  ∀ n, P13855416254036400154.a n = A079921 (n + 1)

end A079921

/-! ## A079921.P18141682870483773340

`∑[a(n-1)+a(n-2)]-n` with `a(0)=3, a(1)=5`
-/

namespace A079921.P18141682870483773340
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 5] fun n f1 =>
  f1 (n - 1) + f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)

end

end A079921.P18141682870483773340

namespace A079921

/-- `∑[a(n-1)+a(n-2)]-n` -/
def P18141682870483773340.Spec : Prop :=
  ∀ n, P18141682870483773340.a n = A079921 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P18141682870483773340.correct : P18141682870483773340.Spec := by
  sequence_tactic Tactics.offset_window_closers [A079921] [A079921.P18141682870483773340.f1, A079921.P18141682870483773340.a, A079921.P12727395483835638814.a] []

end A079921

/-! ## A079921.P10394866482435565809

`a(n-1)+2+a(n-2)+n` with `a(0)=3, a(1)=7`
-/

namespace A079921.P10394866482435565809
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 7] fun n a =>
  a (n - 1) + 2 + (a (n - 2) + n)

end

end A079921.P10394866482435565809

namespace A079921

/-- `a(n-1)+2+a(n-2)+n` -/
def P10394866482435565809.Spec : Prop :=
  ∀ n, (P10394866482435565809.a n : ℤ) = A079921 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P10394866482435565809.correct : P10394866482435565809.Spec := by
  intro n
  simp only [A079921, Nat.add_sub_cancel, A079921.P10394866482435565809.a, A079921.P12727395483835638814.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A079921

/-! ## A079921.P4848615642725502890

`A001924(n+2)`
-/

namespace A079921.P4848615642725502890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001924 (n + 2)

end

end A079921.P4848615642725502890

namespace A079921

/-- `A001924(n+2)` -/
def P4848615642725502890.Spec : Prop :=
  ∀ n, P4848615642725502890.a n = A079921 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4848615642725502890.correct : P4848615642725502890.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079921] [A079921.P4848615642725502890.a, A079921.P12727395483835638814.a] [A001924, A001924.P6748893244149044388.a]

end A079921

/-! ## A079921.P10078971769456936018

`∑[A020701(n)]-n`
-/

namespace A079921.P10078971769456936018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020701 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A079921.P10078971769456936018

namespace A079921

/-- `∑[A020701(n)]-n` -/
def P10078971769456936018.Spec : Prop :=
  ∀ n, P10078971769456936018.a n = A079921 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10078971769456936018.correct : P10078971769456936018.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079921] [A079921.P10078971769456936018.f1, A079921.P10078971769456936018.a, A079921.P12727395483835638814.a] [A020701, A020701.P3023773977330208485.a]

end A079921

/-! ## A079921.P4645588255492401713

`A000126(n+3)-1`
-/

namespace A079921.P4645588255492401713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000126 (n + 3) - 1

end

end A079921.P4645588255492401713

namespace A079921

/-- `A000126(n+3)-1` -/
def P4645588255492401713.Spec : Prop :=
  ∀ n, P4645588255492401713.a n = A079921 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4645588255492401713.correct : P4645588255492401713.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079921] [A079921.P4645588255492401713.a, A079921.P12727395483835638814.a] [A000126, A000126.P17902304590121729003.a]

end A079921

/-! ## A079921.P89838879237786147

`A180671(n)+3-n`
-/

namespace A079921.P89838879237786147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180671 n + (3 - (n : ℤ))

end

end A079921.P89838879237786147

namespace A079921

/-- `A180671(n)+3-n` -/
def P89838879237786147.Spec : Prop :=
  ∀ n, P89838879237786147.a n = A079921 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P89838879237786147.correct : P89838879237786147.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079921] [A079921.P89838879237786147.a, A079921.P12727395483835638814.a] [A180671, A180671.P4992977774450914220.a, A000045, A000045.P11838749114346432762.a]

end A079921

/-! ## A079921.P17872813289638283377

`A167616(n+6)-n`
-/

namespace A079921.P17872813289638283377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167616 (n + 6) - (n : ℤ)

end

end A079921.P17872813289638283377

namespace A079921

/-- `A167616(n+6)-n` -/
def P17872813289638283377.Spec : Prop :=
  ∀ n, P17872813289638283377.a n = A079921 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17872813289638283377.correct : P17872813289638283377.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079921] [A079921.P17872813289638283377.a, A079921.P12727395483835638814.a] [A167616, A167616.P15994923462446151256.a, A000045, A000045.P11838749114346432762.a]

end A079921

/-! ## A079921.P15336510514037863545

`record[A001924(abs(2-n))]`
-/

namespace A079921.P15336510514037863545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001924 |2 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079921.P15336510514037863545

namespace A079921

/-- `record[A001924(abs(2-n))]` -/
def P15336510514037863545.Spec : Prop :=
  ∀ n, P15336510514037863545.a n = A079921 (n + 1)

end A079921

/-! ## A079921.P468425606083040877

`∑[∑[A373566(n)]]+2`
-/

namespace A079921.P468425606083040877
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373566 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A079921.P468425606083040877

namespace A079921

/-- `∑[∑[A373566(n)]]+2` -/
def P468425606083040877.Spec : Prop :=
  ∀ n, P468425606083040877.a n = A079921 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P468425606083040877.correct : P468425606083040877.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079921] [A079921.P468425606083040877.f2, A079921.P468425606083040877.f1, A079921.P468425606083040877.a, A079921.P12727395483835638814.a] [A373566, A373566.P5157134453378657965.a]

end A079921

/-! ## A079921.P5710099207541466730

`∑[A020706(n)-2]+1`
-/

namespace A079921.P5710099207541466730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020706 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A079921.P5710099207541466730

namespace A079921

/-- `∑[A020706(n)-2]+1` -/
def P5710099207541466730.Spec : Prop :=
  ∀ n, P5710099207541466730.a n = A079921 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5710099207541466730.correct : P5710099207541466730.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079921] [A079921.P5710099207541466730.f1, A079921.P5710099207541466730.a, A079921.P12727395483835638814.a] [A020706, A020706.P17542088062975438782.a, A000045, A000045.P11838749114346432762.a]

end A079921

/-! ## A079921.P1780968558890692556

`∑[A020695(n+1)]-n`
-/

namespace A079921.P1780968558890692556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A079921.P1780968558890692556

namespace A079921

/-- `∑[A020695(n+1)]-n` -/
def P1780968558890692556.Spec : Prop :=
  ∀ n, P1780968558890692556.a n = A079921 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1780968558890692556.correct : P1780968558890692556.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079921] [A079921.P1780968558890692556.f1, A079921.P1780968558890692556.a, A079921.P12727395483835638814.a] [A020695, A020695.P5292720263086745780.a]

end A079921

/-! ## A079921.P9450546699959090706

`∑[A071679(n+2)]-n`
-/

namespace A079921.P9450546699959090706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071679 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A079921.P9450546699959090706

namespace A079921

/-- `∑[A071679(n+2)]-n` -/
def P9450546699959090706.Spec : Prop :=
  ∀ n, P9450546699959090706.a n = A079921 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9450546699959090706.correct : P9450546699959090706.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079921] [A079921.P9450546699959090706.f1, A079921.P9450546699959090706.a, A079921.P12727395483835638814.a] [A071679, A071679.P9681515211929280395.a]

end A079921

/-! ## A079921.P6130785248943102815

`∑[A048584(n)-2]-n`
-/

namespace A079921.P6130785248943102815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048584 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A079921.P6130785248943102815

namespace A079921

/-- `∑[A048584(n)-2]-n` -/
def P6130785248943102815.Spec : Prop :=
  ∀ n, P6130785248943102815.a n = A079921 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6130785248943102815.correct : P6130785248943102815.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079921] [A079921.P6130785248943102815.f1, A079921.P6130785248943102815.a, A079921.P12727395483835638814.a] [A048584, A048584.P9091899586838581431.a]

end A079921

/-! ## A079921.P18052593145263512323

`∑[A000045(n+4)]-n`
-/

namespace A079921.P18052593145263512323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A079921.P18052593145263512323

namespace A079921

/-- `∑[A000045(n+4)]-n` -/
def P18052593145263512323.Spec : Prop :=
  ∀ n, P18052593145263512323.a n = A079921 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18052593145263512323.correct : P18052593145263512323.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079921] [A079921.P18052593145263512323.f1, A079921.P18052593145263512323.a, A079921.P12727395483835638814.a] [A000045, A000045.P11838749114346432762.a]

end A079921

/-!
# A079922: Solution to the Dancing School Problem with n girls and n+3 boys: f(n,3).

The programs for A079922, there is no canonical definition to state claims against.
-/

/-! ## A079922.P5574187517252667300

`ogf((4-3x-2x^3+4x^4-x^7)/(1-4x+4x^2+2x^4-4x^5+x^8))`
-/

namespace A079922.P5574187517252667300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -3, 0, -2, 4, 0, 0, -1] [1, -4, 4, 0, 2, -4, 0, 0, 1] n

end

end A079922.P5574187517252667300

/-! ## A079922.P15254472309132860631

`A248944(∑[n+3]+1)`
-/

namespace A079922.P15254472309132860631
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248944 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A079922.P15254472309132860631

/-!
# A079923: Solution to the Dancing School Problem with n girls and n+4 boys: f(n,4).

The programs for A079923, there is no canonical definition to state claims against.
-/

/-! ## A079923.P7301760235333391402

`A248944(∑[n+4]+3)`
-/

namespace A079923.P7301760235333391402
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248944 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A079923.P7301760235333391402

/-!
# A079924: Solution to the Dancing School Problem with n girls and n+5 boys: f(n,5).

The programs for A079924, there is no canonical definition to state claims against.
-/

/-! ## A079924.P2029189812961847168

`A248944(∑[n+5]+6)`
-/

namespace A079924.P2029189812961847168
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248944 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A079924.P2029189812961847168

/-!
# A079925: Solution to the Dancing School Problem with n girls and n+6 boys: f(n,6).

The programs for A079925, there is no canonical definition to state claims against.
-/

/-! ## A079925.P7844178900871767168

`A248944(∑[n+6]+10)`
-/

namespace A079925.P7844178900871767168
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248944 (∑ j ∈ Finset.range (n + 1), f1 j + 10)

end

end A079925.P7844178900871767168

/-! ## A079925.P12199622574732812843

`record[A248944(A052905(n+1))]`
-/

namespace A079925.P12199622574732812843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248944 (A052905 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079925.P12199622574732812843

/-! ## A079925.P17301516307962617199

`record[A248944(A155212(n)+3)]`
-/

namespace A079925.P17301516307962617199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248944 (A155212 n + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079925.P17301516307962617199

/-! ## A079925.P10736859133164559482

`record[A248944(eq[2, A054123(n+2)])]`
-/

namespace A079925.P10736859133164559482
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054123 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248944 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079925.P10736859133164559482

/-! ## A079925.P13219528221291909424

`record[A248944(eq[2, A054123(n)]-2)]`
-/

namespace A079925.P13219528221291909424
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054123 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248944 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079925.P13219528221291909424

/-!
# A079926: Solution to the Dancing School Problem with n girls and n+7 boys: f(n,7).

The programs for A079926, there is no canonical definition to state claims against.
-/

/-! ## A079926.P15221178660524788275

`A248944(A055999(n+4))`
-/

namespace A079926.P15221178660524788275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248944 (A055999 (n + 4)).toNat

end

end A079926.P15221178660524788275

/-!
# A079927: Solution to the Dancing School Problem with n girls and n+8 boys: f(n,8).

The programs for A079927, there is no canonical definition to state claims against.
-/

/-! ## A079927.P6666523310983135888

`A248944(A056126(n)+29)`
-/

namespace A079927.P6666523310983135888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248944 (A056126 n + 29).toNat

end

end A079927.P6666523310983135888

/-!
# A079928: Solution to the Dancing School Problem with n girls and n+9 boys: f(n,9).

The programs for A079928, there is no canonical definition to state claims against.
-/

/-! ## A079928.P4721261512001247978

`A248944(A155212(n+5))`
-/

namespace A079928.P4721261512001247978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248944 (A155212 (n + 5)).toNat

end

end A079928.P4721261512001247978

/-!
# A079929: a(n)=(3*n+1)!/(n!*3^n).

The programs for A079929, the canonical program `A079929.P5378076956741885089` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079929 has offset 0).

The definition of A079929 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079929.P5378076956741885089

`(3*n-1)*(3*n+1)*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079929

/-- `(3*n-1)*(3*n+1)*a(n-1)` -/
def P5378076956741885089.Spec : Prop :=
  ∀ n, P5378076956741885089.a n = A079929 n

theorem P5378076956741885089.correct : P5378076956741885089.Spec := by
  intro n
  simp only [A079929]

end A079929

/-! ## A079929.P2576789864157201395

`(3*n+1)!/(n!*3^n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A079929.P2576789864157201395
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (3 * n + 1) : ℚ) / (Nat.factorial n * 3 ^ n : ℚ)

end

end A079929.P2576789864157201395

namespace A079929

/-- `(3*n+1)!/(n!*3^n)` -/
def P2576789864157201395.Spec : Prop :=
  ∀ n, P2576789864157201395.a n = (A079929 n : ℚ)

end A079929

/-! ## A079929.P11539187359499047178

`∏[abs(1-(3*n)²)]`
-/

namespace A079929.P11539187359499047178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - ((3 * n) ^ 2 : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A079929.P11539187359499047178

namespace A079929

/-- `∏[abs(1-(3*n)²)]` -/
def P11539187359499047178.Spec : Prop :=
  ∀ n, P11539187359499047178.a n = A079929 n

end A079929

/-! ## A079929.P17976615235374850232

`record[∏[comp[3*n]]*(-1)^n]`
-/

namespace A079929.P17976615235374850232
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) * (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079929.P17976615235374850232

namespace A079929

/-- `record[∏[comp[3*n]]*(-1)^n]` -/
def P17976615235374850232.Spec : Prop :=
  ∀ n, P17976615235374850232.a n = A079929 n

end A079929

/-! ## A079929.P10085999328200370134

`((3*n)²-1)*abs(a(n-1))` with `a(0)=1`
-/

namespace A079929.P10085999328200370134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (((3 * n) ^ 2 : ℤ) - 1) * |a (n - 1)|

end

end A079929.P10085999328200370134

namespace A079929

/-- `((3*n)²-1)*abs(a(n-1))` -/
def P10085999328200370134.Spec : Prop :=
  ∀ n, P10085999328200370134.a n = A079929 n

end A079929

/-!
# A079931: Greedy powers of (1/sqrt(Pi)): Sum_{n>=1} (1/sqrt(Pi))^a(n) = 1.

The programs for A079931, there is no canonical definition to state claims against.
-/

/-! ## A079931.P3013883894896311999

`record[and(A153351(n+1), A322791(n+1))]`
-/

namespace A079931.P3013883894896311999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A153351 (n + 1)) (A322791 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079931.P3013883894896311999

/-! ## A079931.P9975427087056613218

`record[and(A092559(n+1), A305976(n+1))]`
-/

namespace A079931.P9975427087056613218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A092559 (n + 1)) (A305976 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A079931.P9975427087056613218

/-!
# A079934: Greedy frac multiples of sqrt(2): a(1)=1, Sum_{n>=0} frac(a(n)*x)=1 at x=sqrt(2).

The programs for A079934, the canonical program `A079934.P5382273257045984223` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079934 has offset 1).

The definition of A079934 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079934.P5382273257045984223

`ogf((1+3x+5x^2+4x^3-x^4-x^5-13x^6+2x^9)/(1-6x^3+x^6))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079934

/-- `ogf((1+3x+5x^2+4x^3-x^4-x^5-13x^6+2x^9)/(1-6x^3+x^6))` -/
def P5382273257045984223.Spec : Prop :=
  ∀ n, P5382273257045984223.a n = A079934 (n + 1)

theorem P5382273257045984223.correct : P5382273257045984223.Spec := by
  intro n
  simp only [A079934, Nat.add_sub_cancel]

end A079934

/-!
# A079935: a(n) = 4*a(n-1) - a(n-2) with a(1) = 1, a(2) = 3.

The programs for A079935, the canonical program `A079935.P8837609554070530735` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079935 has offset 1).

The definition of A079935 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)-a(n-2)` (program `A079935.P8837609554070530735`, by `A079935.P8837609554070530735.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A079935.P16632224986908537202

`ogf((1-x)/(1-4x+x^2))`
-/

namespace A079935.P16632224986908537202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -4, 1] n

end

end A079935.P16632224986908537202

namespace A079935

/-- `ogf((1-x)/(1-4x+x^2))` -/
def P16632224986908537202.Spec : Prop :=
  ∀ n, P16632224986908537202.a n = A079935 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16632224986908537202.correct : P16632224986908537202.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079935, Nat.add_sub_cancel, A079935.P16632224986908537202.a, A079935.P8837609554070530735.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A079935

/-! ## A079935.P2267726785559486091

`∑{#}[n, C(2*n-#, #)*2^(n-#)]`
-/

namespace A079935.P2267726785559486091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose ((2 * n : ℤ) - (k : ℤ)).toNat k : ℚ) * (2 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A079935.P2267726785559486091

namespace A079935

/-- `∑{#}[n, C(2*n-#, #)*2^(n-#)]` -/
def P2267726785559486091.Spec : Prop :=
  ∀ n, P2267726785559486091.a n = (A079935 (n + 1) : ℚ)

end A079935

/-! ## A079935.P8837609554070530735

`4*a(n-1)-a(n-2)` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079935

/-- `4*a(n-1)-a(n-2)` -/
def P8837609554070530735.Spec : Prop :=
  ∀ n, P8837609554070530735.a n = A079935 (n + 1)

theorem P8837609554070530735.correct : P8837609554070530735.Spec := by
  intro n
  simp only [A079935, Nat.add_sub_cancel]

end A079935

/-! ## A079935.P2444000927748111788

`ceil((2+sqrt(3))^(n+1)/(3+sqrt(3)))`
-/

namespace A079935.P2444000927748111788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 + Real.sqrt (3 : ℝ)) ^ (n + 1) / (3 + Real.sqrt (3 : ℝ))⌉

end

end A079935.P2444000927748111788

namespace A079935

/-- `ceil((2+sqrt(3))^(n+1)/(3+sqrt(3)))` -/
def P2444000927748111788.Spec : Prop :=
  ∀ n, P2444000927748111788.a n = A079935 (n + 1)

end A079935

/-! ## A079935.P16302730623622203265

`floor((2+sqrt(3))*a(n-1))` with `a(0)=1`
-/

namespace A079935.P16302730623622203265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(2 + Real.sqrt (3 : ℝ)) * (a (n - 1) : ℝ)⌋

end

end A079935.P16302730623622203265

namespace A079935

/-- `floor((2+sqrt(3))*a(n-1))` -/
def P16302730623622203265.Spec : Prop :=
  ∀ n, P16302730623622203265.a n = A079935 (n + 1)

end A079935

/-! ## A079935.P7093770628741186740

`round((sqrt(3)+2)*a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A079935.P7093770628741186740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  SequenceMachineLib.roundAway ((Real.sqrt (3 : ℝ) + 2) * (a (n - 1) : ℝ))

end

end A079935.P7093770628741186740

namespace A079935

/-- `round((sqrt(3)+2)*a(n-1))` -/
def P7093770628741186740.Spec : Prop :=
  ∀ n, P7093770628741186740.a n = A079935 (n + 1)

end A079935

/-! ## A079935.P4609483406937104350

`abs(round(a(n-1)/(sqrt(3)-2)))` with `a(0)=1, a(1)=3`
-/

namespace A079935.P4609483406937104350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  |SequenceMachineLib.roundAway ((a (n - 1) : ℝ) / (Real.sqrt (3 : ℝ) - 2))|

end

end A079935.P4609483406937104350

namespace A079935

/-- `abs(round(a(n-1)/(sqrt(3)-2)))` -/
def P4609483406937104350.Spec : Prop :=
  ∀ n, P4609483406937104350.a n = A079935 (n + 1)

end A079935

/-! ## A079935.P14304619356181779311

`-round(a(n-1)/(sqrt(3)-2))` with `a(0)=1, a(1)=3`
-/

namespace A079935.P14304619356181779311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  -SequenceMachineLib.roundAway ((a (n - 1) : ℝ) / (Real.sqrt (3 : ℝ) - 2))

end

end A079935.P14304619356181779311

namespace A079935

/-- `-round(a(n-1)/(sqrt(3)-2))` -/
def P14304619356181779311.Spec : Prop :=
  ∀ n, P14304619356181779311.a n = A079935 (n + 1)

end A079935

/-! ## A079935.P3052727312634094897

`∑{#}[n, 2^#*C(n+#, 2*#)]`
-/

namespace A079935.P3052727312634094897
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 2 ^ k * Nat.choose (n + k) (2 * k)

end

end A079935.P3052727312634094897

namespace A079935

/-- `∑{#}[n, 2^#*C(n+#, 2*#)]` -/
def P3052727312634094897.Spec : Prop :=
  ∀ n, (P3052727312634094897.a n : ℤ) = A079935 (n + 1)

end A079935

/-! ## A079935.P3109759675423113697

`a(n-1)+a(n-1)+a(n-1)+a(n-1)-a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A079935.P3109759675423113697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) + (a (n - 1) - a (n - 2))))

end

end A079935.P3109759675423113697

namespace A079935

/-- `a(n-1)+a(n-1)+a(n-1)+a(n-1)-a(n-2)` -/
def P3109759675423113697.Spec : Prop :=
  ∀ n, P3109759675423113697.a n = A079935 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P3109759675423113697.correct : P3109759675423113697.Spec := by
  intro n
  simp only [A079935, Nat.add_sub_cancel, A079935.P3109759675423113697.a, A079935.P8837609554070530735.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A079935

/-! ## A079935.P7776656607617490358

`a(n-1)-(a(n-2)-a(n-1)-a(n-1)-a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A079935.P7776656607617490358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) - (a (n - 2) - a (n - 1) - a (n - 1) - a (n - 1))

end

end A079935.P7776656607617490358

namespace A079935

/-- `a(n-1)-(a(n-2)-a(n-1)-a(n-1)-a(n-1))` -/
def P7776656607617490358.Spec : Prop :=
  ∀ n, P7776656607617490358.a n = A079935 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P7776656607617490358.correct : P7776656607617490358.Spec := by
  intro n
  simp only [A079935, Nat.add_sub_cancel, A079935.P7776656607617490358.a, A079935.P8837609554070530735.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A079935

/-! ## A079935.P7753198186863473944

`A001835(n+1)`
-/

namespace A079935.P7753198186863473944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001835 (n + 1)

end

end A079935.P7753198186863473944

namespace A079935

/-- `A001835(n+1)` -/
def P7753198186863473944.Spec : Prop :=
  ∀ n, P7753198186863473944.a n = A079935 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7753198186863473944.correct : P7753198186863473944.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079935] [A079935.P7753198186863473944.a, A079935.P8837609554070530735.a] [A001835, A001835.P17952656133348368422.a]

end A079935

/-! ## A079935.P7980564693064274115

`A140827(3*n)`
-/

namespace A079935.P7980564693064274115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140827 (3 * n)

end

end A079935.P7980564693064274115

namespace A079935

/-- `A140827(3*n)` -/
def P7980564693064274115.Spec : Prop :=
  ∀ n, P7980564693064274115.a n = A079935 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7980564693064274115.correct : P7980564693064274115.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079935] [A079935.P7980564693064274115.a, A079935.P8837609554070530735.a] [A140827, A140827.P16115100538548681983.a]

end A079935

/-! ## A079935.P8595502802093406627

`A002530(Δ[n²])`
-/

namespace A079935.P8595502802093406627
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002530 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A079935.P8595502802093406627

namespace A079935

/-- `A002530(Δ[n²])` -/
def P8595502802093406627.Spec : Prop :=
  ∀ n, P8595502802093406627.a n = A079935 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8595502802093406627.correct : P8595502802093406627.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079935] [A079935.P8595502802093406627.f1, A079935.P8595502802093406627.a, A079935.P8837609554070530735.a] [A002530, A002530.P2191391178083288675.a]

end A079935

/-! ## A079935.P18361525619235940206

`A048788(Δ[n²])`
-/

namespace A079935.P18361525619235940206
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048788 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A079935.P18361525619235940206

namespace A079935

/-- `A048788(Δ[n²])` -/
def P18361525619235940206.Spec : Prop :=
  ∀ n, P18361525619235940206.a n = A079935 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18361525619235940206.correct : P18361525619235940206.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079935] [A079935.P18361525619235940206.f1, A079935.P18361525619235940206.a, A079935.P8837609554070530735.a] [A048788, A048788.P6090502968987335348.a]

end A079935

/-! ## A079935.P13767630955830141740

`A305491(Δ[n²])`
-/

namespace A079935.P13767630955830141740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305491 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A079935.P13767630955830141740

namespace A079935

/-- `A305491(Δ[n²])` -/
def P13767630955830141740.Spec : Prop :=
  ∀ n, P13767630955830141740.a n = A079935 (n + 1)

end A079935

/-! ## A079935.P2867553622412280275

`∑[A052530(n)]+1`
-/

namespace A079935.P2867553622412280275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052530 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A079935.P2867553622412280275

namespace A079935

/-- `∑[A052530(n)]+1` -/
def P2867553622412280275.Spec : Prop :=
  ∀ n, P2867553622412280275.a n = A079935 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2867553622412280275.correct : P2867553622412280275.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079935] [A079935.P2867553622412280275.f1, A079935.P2867553622412280275.a, A079935.P8837609554070530735.a] [A052530, A052530.P4486985900610601816.a]

end A079935

/-! ## A079935.P17928497487130993958

`A005246(2*(n+1))`
-/

namespace A079935.P17928497487130993958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005246 (2 * (n + 1))

end

end A079935.P17928497487130993958

namespace A079935

/-- `A005246(2*(n+1))` -/
def P17928497487130993958.Spec : Prop :=
  ∀ n, P17928497487130993958.a n = A079935 (n + 1)

end A079935

/-! ## A079935.P8778832834836770056

`2*A061278(n)+1`
-/

namespace A079935.P8778832834836770056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A061278 n + 1

end

end A079935.P8778832834836770056

namespace A079935

/-- `2*A061278(n)+1` -/
def P8778832834836770056.Spec : Prop :=
  ∀ n, P8778832834836770056.a n = A079935 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8778832834836770056.correct : P8778832834836770056.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079935] [A079935.P8778832834836770056.a, A079935.P8837609554070530735.a] [A061278, A061278.P11758963265108169364.a]

end A079935

/-! ## A079935.P9173608658637960737

`A122573(2*(n+2))`
-/

namespace A079935.P9173608658637960737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122573 (2 * (n + 2))

end

end A079935.P9173608658637960737

namespace A079935

/-- `A122573(2*(n+2))` -/
def P9173608658637960737.Spec : Prop :=
  ∀ n, P9173608658637960737.a n = A079935 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9173608658637960737.correct : P9173608658637960737.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079935] [A079935.P9173608658637960737.a, A079935.P8837609554070530735.a] [A122573, A122573.P15973186930101598619.a]

end A079935

/-!
# A079936: Greedy frac multiples of sqrt(5): a(1)=1, sum(n>0,frac(a(n)*x))=1 at x=sqrt(5).

The programs for A079936, the canonical program `A079936.P12171327825752083606` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079936 has offset 1).

The definition of A079936 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079936.P12171327825752083606

`ogf((1+2x+5x^2+13x^3+17x^4+34x^5-17x^6-34x^7-13x^8-5x^9-x^10-2x^11)/(1-322x^6+x^12))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079936

/-- `ogf((1+2x+5x^2+13x^3+17x^4+34x^5-17x^6-34x^7-13x^8-5x^9-x^10-2x^11)/(1-322x^6+x^12))` -/
def P12171327825752083606.Spec : Prop :=
  ∀ n, P12171327825752083606.a n = A079936 (n + 1)

theorem P12171327825752083606.correct : P12171327825752083606.Spec := by
  intro n
  simp only [A079936, Nat.add_sub_cancel]

end A079936

/-! ## A079936.P5017749549425418560

`∩[A293173(n+1), A358374(n+1)]`
-/

namespace A079936.P5017749549425418560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293173 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358374 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A079936.P5017749549425418560

namespace A079936

/-- `∩[A293173(n+1), A358374(n+1)]` -/
def P5017749549425418560.Spec : Prop :=
  ∀ n, (P5017749549425418560.a n : ℤ) = A079936 (n + 1)

end A079936

/-!
# A079937: Greedy frac multiples of Pi^2/6: a(1)=1, Sum_{n>=1} frac(a(n)*x) = 1 at x = Pi^2/6.

The programs for A079937, there is no canonical definition to state claims against.
-/

/-! ## A079937.P11280586960520247322

`A003188(A056665(n+1))%A301362(n+3)`
-/

namespace A079937.P11280586960520247322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003188 (A056665 (n + 1)).toNat) (A301362 (n + 3))

end

end A079937.P11280586960520247322

/-!
# A079939: Greedy frac multiples of e: a(1)=1, Sum_{n>0} frac(a(n)*e)=1.

The programs for A079939, there is no canonical definition to state claims against.
-/

/-! ## A079939.P15544412752630056738

`A018653(A000040(n+1))-A284466(n)`
-/

namespace A079939.P15544412752630056738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018653 (A000040 (n + 1)).toNat - A284466 n

end

end A079939.P15544412752630056738

/-! ## A079939.P8190225732124897760

`A018653(A152242(n+1))-A284466(n)`
-/

namespace A079939.P8190225732124897760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018653 (A152242 (n + 1)).toNat - A284466 n

end

end A079939.P8190225732124897760

/-!
# A079940: Greedy fractional multiples of 1/e: a(1)=1, Sum_{n>0} frac(a(n)/e) = 1.

The programs for A079940, there is no canonical definition to state claims against.
-/

/-! ## A079940.P4553552690832783671

`∑[A002487(A137572(n))]`
-/

namespace A079940.P4553552690832783671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (A137572 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079940.P4553552690832783671

/-! ## A079940.P11732090926656744330

`A017666(A101483(n))+Δ[n*floor(n/2)]`
-/

namespace A079940.P11732090926656744330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017666 (A101483 n).toNat + (f1 (n + 1) - f1 n)

end

end A079940.P11732090926656744330

/-!
# A079942: Numerators of the convergents of the continued fraction for log(2).

The programs for A079942, there is no canonical definition to state claims against.
-/

/-! ## A079942.P7636842632921204405

`val(A121475(n+1), 2)`
-/

namespace A079942.P7636842632921204405
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A121475 (n + 1)).toNat 2

end

end A079942.P7636842632921204405

/-!
# A079944: A run of 2^n 0's followed by a run of 2^n 1's, for n=0, 1, 2, ...

The programs for A079944, the canonical program `A079944.P122616085984779513` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079944 has offset 0).

The definition of A079944 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A030101, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A079944.P122616085984779513

`A000035(A004526(A030101(n+2)))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A079944

/-- `A000035(A004526(A030101(n+2)))` -/
def P122616085984779513.Spec : Prop :=
  ∀ n, P122616085984779513.a n = A079944 n

theorem P122616085984779513.correct : P122616085984779513.Spec := by
  intro n
  simp only [A079944]

end A079944

/-! ## A079944.P10532003309974786280

`a(floor(n/2)-1)` with `a(0)=0, a(1)=1`
-/

namespace A079944.P10532003309974786280
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (⌊(n : ℚ) / 2⌋ - 1).toNat

end

end A079944.P10532003309974786280

namespace A079944

/-- `a(floor(n/2)-1)` -/
def P10532003309974786280.Spec : Prop :=
  ∀ n, (P10532003309974786280.a n : ℤ) = A079944 n

end A079944

/-! ## A079944.P6622268903130353798

`a(ceil((n-3)/2))²` with `a(0)=0, a(1)=1`
-/

namespace A079944.P6622268903130353798
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a ⌈((n : ℤ) - 3 : ℚ) / 2⌉.toNat ^ 2

end

end A079944.P6622268903130353798

namespace A079944

/-- `a(ceil((n-3)/2))²` -/
def P6622268903130353798.Spec : Prop :=
  ∀ n, (P6622268903130353798.a n : ℤ) = A079944 n

end A079944

/-! ## A079944.P4859382888729113837

`sqrt(a(ceil((n-3)/2)))` with `a(0)=0, a(1)=1`
-/

namespace A079944.P4859382888729113837
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [0, 1] fun n a =>
  Real.sqrt (a ⌈((n : ℤ) - 3 : ℚ) / 2⌉.toNat)

end

end A079944.P4859382888729113837

namespace A079944

/-- `sqrt(a(ceil((n-3)/2)))` -/
def P4859382888729113837.Spec : Prop :=
  ∀ n, P4859382888729113837.a n = (A079944 n : ℝ)

end A079944

/-! ## A079944.P16182460093953024346

`abs(a(∑[(n-1)%2]))` with `a(0)=0, a(1)=1`
-/

namespace A079944.P16182460093953024346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) - 1) 2

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A079944.P16182460093953024346

namespace A079944

/-- `abs(a(∑[(n-1)%2]))` -/
def P16182460093953024346.Spec : Prop :=
  ∀ n, (P16182460093953024346.a n : ℤ) = A079944 n

end A079944

/-! ## A079944.P13510711597235321946

`abs(a(gcd(n, ∑[n])-1))` with `a(0)=0, a(1)=1`
-/

namespace A079944.P13510711597235321946
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f1 j) - 1)

end

end A079944.P13510711597235321946

namespace A079944

/-- `abs(a(gcd(n, ∑[n])-1))` -/
def P13510711597235321946.Spec : Prop :=
  ∀ n, (P13510711597235321946.a n : ℤ) = A079944 n

end A079944

/-! ## A079944.P5442017273857700791

`char[∑[xor(1, n*char[2^n])]]`
-/

namespace A079944.P5442017273857700791
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n * (if ∃ j, f3 j = n then 1 else 0))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A079944.P5442017273857700791

namespace A079944

/-- `char[∑[xor(1, n*char[2^n])]]` -/
def P5442017273857700791.Spec : Prop :=
  ∀ n, (P5442017273857700791.a n : ℤ) = A079944 n

end A079944

/-! ## A079944.P17440269342210393841

`round(and(n+1, 2*(n+2))/(n+1))`
-/

namespace A079944.P17440269342210393841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.land (n + 1) (2 * (n + 2)) : ℚ) / (n + 1 : ℚ))

end

end A079944.P17440269342210393841

namespace A079944

/-- `round(and(n+1, 2*(n+2))/(n+1))` -/
def P17440269342210393841.Spec : Prop :=
  ∀ n, P17440269342210393841.a n = A079944 n

end A079944

/-! ## A079944.P3886450511523984627

`round((n+1)/xor(n+1, 2*(n+2)))`
-/

namespace A079944.P3886450511523984627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Nat.xor (n + 1) (2 * (n + 2)) : ℚ))

end

end A079944.P3886450511523984627

namespace A079944

/-- `round((n+1)/xor(n+1, 2*(n+2)))` -/
def P3886450511523984627.Spec : Prop :=
  ∀ n, P3886450511523984627.a n = A079944 n

end A079944

/-! ## A079944.P1630363475953763032

`floor(a(∑[3-a(n-1)]-(n+1)))` with `a(0)=0, a(1)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A079944.P1630363475953763032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  3 - f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (∑ j ∈ Finset.range (n + 1), f1 j - (n + 1 : ℤ)).toNat

end

end A079944.P1630363475953763032

namespace A079944

/-- `floor(a(∑[3-a(n-1)]-(n+1)))` -/
def P1630363475953763032.Spec : Prop :=
  ∀ n, (P1630363475953763032.a n : ℤ) = A079944 n

end A079944

/-! ## A079944.P10939334391650025415

`log2(A079882(n))`
-/

namespace A079944.P10939334391650025415
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A079882 n : ℝ)

end

end A079944.P10939334391650025415

namespace A079944

/-- `log2(A079882(n))` -/
def P10939334391650025415.Spec : Prop :=
  ∀ n, P10939334391650025415.a n = (A079944 n : ℝ)

end A079944

/-! ## A079944.P9391244092382515024

`A103697(n)%2`
-/

namespace A079944.P9391244092382515024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A103697 n) 2

end

end A079944.P9391244092382515024

namespace A079944

/-- `A103697(n)%2` -/
def P9391244092382515024.Spec : Prop :=
  ∀ n, P9391244092382515024.a n = A079944 n

end A079944

/-! ## A079944.P2810951859391087016

`Δ[A166079(n+3)]`
-/

namespace A079944.P2810951859391087016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166079 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A079944.P2810951859391087016

namespace A079944

/-- `Δ[A166079(n+3)]` -/
def P2810951859391087016.Spec : Prop :=
  ∀ n, P2810951859391087016.a n = A079944 n

end A079944

/-! ## A079944.P2758431790167068371

`1-A086694(n+1)`
-/

namespace A079944.P2758431790167068371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A086694 (n + 1)

end

end A079944.P2758431790167068371

namespace A079944

/-- `1-A086694(n+1)` -/
def P2758431790167068371.Spec : Prop :=
  ∀ n, P2758431790167068371.a n = A079944 n

end A079944

/-! ## A079944.P16761805323080390107

`A346302(n+1)%2`
-/

namespace A079944.P16761805323080390107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A346302 (n + 1)) 2

end

end A079944.P16761805323080390107

namespace A079944

/-- `A346302(n+1)%2` -/
def P16761805323080390107.Spec : Prop :=
  ∀ n, P16761805323080390107.a n = A079944 n

end A079944

/-! ## A079944.P5452412449189016434

`A362160(n+1)%2`
-/

namespace A079944.P5452412449189016434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A362160 (n + 1)) 2

end

end A079944.P5452412449189016434

namespace A079944

/-- `A362160(n+1)%2` -/
def P5452412449189016434.Spec : Prop :=
  ∀ n, P5452412449189016434.a n = A079944 n

end A079944

/-! ## A079944.P12231363956013557186

`char[record[A038572(n)-2]]`
-/

namespace A079944.P12231363956013557186
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038572 n - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A079944.P12231363956013557186

namespace A079944

/-- `char[record[A038572(n)-2]]` -/
def P12231363956013557186.Spec : Prop :=
  ∀ n, (P12231363956013557186.a n : ℤ) = A079944 n

end A079944

/-!
# A079945: Partial sums of A079882.

The programs for A079945, the canonical program `A079945.P8739937021354229717` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079945 has offset 0).

The definition of A079945 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A079945.P8739937021354229717

`∑[abs(a(floor(n/2)-1))]` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079945

/-- `∑[abs(a(floor(n/2)-1))]` -/
def P8739937021354229717.Spec : Prop :=
  ∀ n, (P8739937021354229717.a n : ℤ) = A079945 n

theorem P8739937021354229717.correct : P8739937021354229717.Spec := by
  intro n
  simp only [A079945]

end A079945

/-! ## A079945.P16019938848215410809

`∑[a(floor(n/2)-1)!]` with `a(0)=1, a(1)=2`
-/

namespace A079945.P16019938848215410809
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  Nat.factorial (f1 (⌊(n : ℚ) / 2⌋ - 1).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079945.P16019938848215410809

namespace A079945

/-- `∑[a(floor(n/2)-1)!]` -/
def P16019938848215410809.Spec : Prop :=
  ∀ n, (P16019938848215410809.a n : ℤ) = A079945 n

end A079945

/-! ## A079945.P18296792653919485879

`∑[dr(a(floor(n/2)-1))]` with `a(0)=1, a(1)=2`
-/

namespace A079945.P18296792653919485879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  SequenceMachineLib.digitalRoot (f1 (⌊(n : ℚ) / 2⌋ - 1).toNat : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079945.P18296792653919485879

namespace A079945

/-- `∑[dr(a(floor(n/2)-1))]` -/
def P18296792653919485879.Spec : Prop :=
  ∀ n, (P18296792653919485879.a n : ℤ) = A079945 n

end A079945

/-! ## A079945.P2976167916401008272

`∑[floor(a(floor(n/2)-1))]` with `a(0)=1, a(1)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A079945.P2976167916401008272
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  f1 (⌊(n : ℚ) / 2⌋ - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079945.P2976167916401008272

namespace A079945

/-- `∑[floor(a(floor(n/2)-1))]` -/
def P2976167916401008272.Spec : Prop :=
  ∀ n, (P2976167916401008272.a n : ℤ) = A079945 n

/-- Found by the tactic `unfold`. -/
theorem P2976167916401008272.correct : P2976167916401008272.Spec := by
  intro n
  simp only [A079945, Nat.add_sub_cancel, A079945.P2976167916401008272.f1, A079945.P2976167916401008272.a, A079945.P8739937021354229717.f1, A079945.P8739937021354229717.a, SequenceMachineLib.memo_apply]

end A079945

/-! ## A079945.P11896926822745262591

`∑[a(∑[n-1]%n)%10]` with `a(0)=1, a(1)=2`
-/

namespace A079945.P11896926822745262591
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  f1 (Int.tmod (∑ j ∈ Finset.range (n + 1), f2 j) (n : ℤ)).toNat % 10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079945.P11896926822745262591

namespace A079945

/-- `∑[a(∑[n-1]%n)%10]` -/
def P11896926822745262591.Spec : Prop :=
  ∀ n, (P11896926822745262591.a n : ℤ) = A079945 n

end A079945

/-! ## A079945.P9676678649475951790

`lt[xor(or(n, n+1), a(n-1)), n]-1` with `a(0)=1`
-/

namespace A079945.P9676678649475951790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.xor (Nat.lor n (n + 1)) (f1 (n - 1))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < f2 j) n : ℤ) - 1

end

end A079945.P9676678649475951790

namespace A079945

/-- `lt[xor(or(n, n+1), a(n-1)), n]-1` -/
def P9676678649475951790.Spec : Prop :=
  ∀ n, P9676678649475951790.a n = A079945 n

end A079945

/-! ## A079945.P17036541266079577044

`lt[xor(and(n, n+1), a(n-1)), n]-2` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A079945.P17036541266079577044
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2] fun n f1 =>
  Nat.xor (Nat.land n (n + 1)) (f1 (n - 1))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < f2 j) n : ℤ) - 2

end

end A079945.P17036541266079577044

namespace A079945

/-- `lt[xor(and(n, n+1), a(n-1)), n]-2` -/
def P17036541266079577044.Spec : Prop :=
  ∀ n, P17036541266079577044.a n = A079945 n

end A079945

/-! ## A079945.P17007992847285412293

`floor(a(n-1)+n/a(floor(a(n-1)/2))+1)` with `a(0)=1`
-/

namespace A079945.P17007992847285412293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(a (n - 1) : ℚ) + ((n : ℚ) / (a ⌊(a (n - 1) : ℚ) / 2⌋.toNat : ℚ) + 1)⌋

end

end A079945.P17007992847285412293

namespace A079945

/-- `floor(a(n-1)+n/a(floor(a(n-1)/2))+1)` -/
def P17007992847285412293.Spec : Prop :=
  ∀ n, P17007992847285412293.a n = A079945 n

end A079945

/-! ## A079945.P15570598464033667580

`∑[A079882(n)]`
-/

namespace A079945.P15570598464033667580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079882 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079945.P15570598464033667580

namespace A079945

/-- `∑[A079882(n)]` -/
def P15570598464033667580.Spec : Prop :=
  ∀ n, P15570598464033667580.a n = A079945 n

/-- Found by the tactic `unfold_references`. -/
theorem P15570598464033667580.correct : P15570598464033667580.Spec := by
  intro n
  simp only [A079945, Nat.add_sub_cancel, A079945.P15570598464033667580.f1, A079945.P15570598464033667580.a, A079945.P8739937021354229717.f1, A079945.P8739937021354229717.a, A079882, A079882.P12778706361266125530.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079945

/-! ## A079945.P2068368088164403644

`∑[A079944(n)+1]`
-/

namespace A079945.P2068368088164403644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079944 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079945.P2068368088164403644

namespace A079945

/-- `∑[A079944(n)+1]` -/
def P2068368088164403644.Spec : Prop :=
  ∀ n, P2068368088164403644.a n = A079945 n

end A079945

/-! ## A079945.P15893237513676101862

`A080653(n+1)-1`
-/

namespace A079945.P15893237513676101862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080653 (n + 1) - 1

end

end A079945.P15893237513676101862

namespace A079945

/-- `A080653(n+1)-1` -/
def P15893237513676101862.Spec : Prop :=
  ∀ n, P15893237513676101862.a n = A079945 n

end A079945

/-! ## A079945.P8673109525812754750

`∑[2-A086694(n+1)]`
-/

namespace A079945.P8673109525812754750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A086694 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079945.P8673109525812754750

namespace A079945

/-- `∑[2-A086694(n+1)]` -/
def P8673109525812754750.Spec : Prop :=
  ∀ n, P8673109525812754750.a n = A079945 n

end A079945

/-! ## A079945.P6312729989376804947

`comp[A346303(n+1)-1]`
-/

namespace A079945.P6312729989376804947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346303 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A079945.P6312729989376804947

namespace A079945

/-- `comp[A346303(n+1)-1]` -/
def P6312729989376804947.Spec : Prop :=
  ∀ n, (P6312729989376804947.a n : ℤ) = A079945 n

end A079945

/-! ## A079945.P2491934431803581015

`comp[A171757(n+1)-2]`
-/

namespace A079945.P2491934431803581015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171757 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A079945.P2491934431803581015

namespace A079945

/-- `comp[A171757(n+1)-2]` -/
def P2491934431803581015.Spec : Prop :=
  ∀ n, (P2491934431803581015.a n : ℤ) = A079945 n

end A079945

/-! ## A079945.P12391802953813870971

`∑[A132679(n+1)%3]`
-/

namespace A079945.P12391802953813870971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A132679 (n + 1)) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079945.P12391802953813870971

namespace A079945

/-- `∑[A132679(n+1)%3]` -/
def P12391802953813870971.Spec : Prop :=
  ∀ n, P12391802953813870971.a n = A079945 n

end A079945

/-! ## A079945.P13729729961153363540

`comp[2*comp[A206332(n+1)]]`
-/

namespace A079945.P13729729961153363540
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206332 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A079945.P13729729961153363540

namespace A079945

/-- `comp[2*comp[A206332(n+1)]]` -/
def P13729729961153363540.Spec : Prop :=
  ∀ n, (P13729729961153363540.a n : ℤ) = A079945 n

end A079945

/-! ## A079945.P9666133617583920295

`comp[2*(A004761(n+1)-1)]`
-/

namespace A079945.P9666133617583920295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A004761 (n + 1) - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A079945.P9666133617583920295

namespace A079945

/-- `comp[2*(A004761(n+1)-1)]` -/
def P9666133617583920295.Spec : Prop :=
  ∀ n, (P9666133617583920295.a n : ℤ) = A079945 n

end A079945

/-! ## A079945.P1703419845789535517

`comp[2*(A010078(n+1)-1)]`
-/

namespace A079945.P1703419845789535517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A010078 (n + 1) - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A079945.P1703419845789535517

namespace A079945

/-- `comp[2*(A010078(n+1)-1)]` -/
def P1703419845789535517.Spec : Prop :=
  ∀ n, (P1703419845789535517.a n : ℤ) = A079945 n

end A079945

/-! ## A079945.P4031736920393778651

`∪[2*n+1, A080596(n+1)]`
-/

namespace A079945.P4031736920393778651
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080596 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A079945.P4031736920393778651

namespace A079945

/-- `∪[2*n+1, A080596(n+1)]` -/
def P4031736920393778651.Spec : Prop :=
  ∀ n, (P4031736920393778651.a n : ℤ) = A079945 n

end A079945

/-!
# A079946: Numbers k whose binary expansion begins with two or more 1's and ends with at least one 0.

The programs for A079946, the canonical program `A079946.P6641926404484281` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079946 has offset 1).

The definition of A079946 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079946.P6641926404484281

`(2^(floor(log2(n+1))+1)+n+1)*2`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079946

/-- `(2^(floor(log2(n+1))+1)+n+1)*2` -/
def P6641926404484281.Spec : Prop :=
  ∀ n, (P6641926404484281.a n : ℤ) = A079946 (n + 1)

theorem P6641926404484281.correct : P6641926404484281.Spec := by
  intro n
  simp only [A079946, Nat.add_sub_cancel]

end A079946

/-! ## A079946.P13917836464120557386

`2*lt[xor(n, floor(n/2)), n]`
-/

namespace A079946.P13917836464120557386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) ⌊(n : ℚ) / 2⌋

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A079946.P13917836464120557386

namespace A079946

/-- `2*lt[xor(n, floor(n/2)), n]` -/
def P13917836464120557386.Spec : Prop :=
  ∀ n, (P13917836464120557386.a n : ℤ) = A079946 (n + 1)

end A079946

/-! ## A079946.P7426575009330757007

`2*lt[n, 2*and(2*n, n)]`
-/

namespace A079946.P7426575009330757007
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.land (2 * n) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A079946.P7426575009330757007

namespace A079946

/-- `2*lt[n, 2*and(2*n, n)]` -/
def P7426575009330757007.Spec : Prop :=
  ∀ n, (P7426575009330757007.a n : ℤ) = A079946 (n + 1)

end A079946

/-! ## A079946.P16021568809689060649

`or(a(n-1)+2, record[2-xor(1, -n)])` with `a(0)=6`
-/

namespace A079946.P16021568809689060649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - Int.xor 1 (-(n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.rec [6] fun n a =>
  Int.lor (a (n - 1) + 2) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A079946.P16021568809689060649

namespace A079946

/-- `or(a(n-1)+2, record[2-xor(1, -n)])` -/
def P16021568809689060649.Spec : Prop :=
  ∀ n, P16021568809689060649.a n = A079946 (n + 1)

end A079946

/-! ## A079946.P16337340636847187919

`A346304(n+1)+1`
-/

namespace A079946.P16337340636847187919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346304 (n + 1) + 1

end

end A079946.P16337340636847187919

namespace A079946

/-- `A346304(n+1)+1` -/
def P16337340636847187919.Spec : Prop :=
  ∀ n, P16337340636847187919.a n = A079946 (n + 1)

end A079946

/-! ## A079946.P11449381504813695500

`A004757(n+1)+1+n`
-/

namespace A079946.P11449381504813695500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004757 (n + 1) + 1 + (n : ℤ)

end

end A079946.P11449381504813695500

namespace A079946

/-- `A004757(n+1)+1+n` -/
def P11449381504813695500.Spec : Prop :=
  ∀ n, P11449381504813695500.a n = A079946 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11449381504813695500.correct : P11449381504813695500.Spec := by
  intro n
  simp only [A079946, Nat.add_sub_cancel, A079946.P11449381504813695500.a, A079946.P6641926404484281.a, A004757, A004757.P10177305203362355634.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079946

/-! ## A079946.P14771216051333723507

`A006257(A004759(n+1))-1`
-/

namespace A079946.P14771216051333723507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006257 (A004759 (n + 1)).toNat - 1

end

end A079946.P14771216051333723507

namespace A079946

/-- `A006257(A004759(n+1))-1` -/
def P14771216051333723507.Spec : Prop :=
  ∀ n, P14771216051333723507.a n = A079946 (n + 1)

end A079946

/-! ## A079946.P16333309482633138605

`A004755(n+1)+A004755(n+1)`
-/

namespace A079946.P16333309482633138605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004755 (n + 1) + A004755 (n + 1)

end

end A079946.P16333309482633138605

namespace A079946

/-- `A004755(n+1)+A004755(n+1)` -/
def P16333309482633138605.Spec : Prop :=
  ∀ n, P16333309482633138605.a n = A079946 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16333309482633138605.correct : P16333309482633138605.Spec := by
  intro n
  simp only [A079946, Nat.add_sub_cancel, A079946.P16333309482633138605.a, A079946.P6641926404484281.a, A004755, A004755.P18071614157387427853.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079946

/-! ## A079946.P15745394997044670534

`A004756(n+1)+A004754(n+1)`
-/

namespace A079946.P15745394997044670534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004756 (n + 1) + A004754 (n + 1)

end

end A079946.P15745394997044670534

namespace A079946

/-- `A004756(n+1)+A004754(n+1)` -/
def P15745394997044670534.Spec : Prop :=
  ∀ n, P15745394997044670534.a n = A079946 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15745394997044670534.correct : P15745394997044670534.Spec := by
  intro n
  simp only [A079946, Nat.add_sub_cancel, A079946.P15745394997044670534.a, A079946.P6641926404484281.a, A004754, A004754.P4191440086301751928.a, A004756, A004756.P4780538030628569258.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079946

/-! ## A079946.P11397162247389004318

`A053645(n+1)+A004758(n+1)`
-/

namespace A079946.P11397162247389004318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053645 (n + 1) + A004758 (n + 1)

end

end A079946.P11397162247389004318

namespace A079946

/-- `A053645(n+1)+A004758(n+1)` -/
def P11397162247389004318.Spec : Prop :=
  ∀ n, P11397162247389004318.a n = A079946 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11397162247389004318.correct : P11397162247389004318.Spec := by
  intro n
  simp only [A079946, Nat.add_sub_cancel, A079946.P11397162247389004318.a, A079946.P6641926404484281.a, A004758, A004758.P18199958472809387180.a, A053645, A053645.P13234994043849603743.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079946

/-! ## A079946.P5116409298375287435

`A004759(n+1)-A080079(n+1)`
-/

namespace A079946.P5116409298375287435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004759 (n + 1) - A080079 (n + 1)

end

end A079946.P5116409298375287435

namespace A079946

/-- `A004759(n+1)-A080079(n+1)` -/
def P5116409298375287435.Spec : Prop :=
  ∀ n, P5116409298375287435.a n = A079946 (n + 1)

end A079946

/-! ## A079946.P6876551158357268962

`A171763(A053644(n+1))+2*n+1`
-/

namespace A079946.P6876551158357268962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171763 (A053644 (n + 1)).toNat + (2 * n + 1 : ℤ)

end

end A079946.P6876551158357268962

namespace A079946

/-- `A171763(A053644(n+1))+2*n+1` -/
def P6876551158357268962.Spec : Prop :=
  ∀ n, P6876551158357268962.a n = A079946 (n + 1)

end A079946

/-! ## A079946.P17610961203655109184

`A080565(n+2)-1`
-/

namespace A079946.P17610961203655109184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080565 (n + 2) - 1

end

end A079946.P17610961203655109184

namespace A079946

/-- `A080565(n+2)-1` -/
def P17610961203655109184.Spec : Prop :=
  ∀ n, P17610961203655109184.a n = A079946 (n + 1)

end A079946

/-! ## A079946.P7761574253673476594

`2*A062383(n+1)+2*(n+1)`
-/

namespace A079946.P7761574253673476594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A062383 (n + 1) + (2 * (n + 1) : ℤ)

end

end A079946.P7761574253673476594

namespace A079946

/-- `2*A062383(n+1)+2*(n+1)` -/
def P7761574253673476594.Spec : Prop :=
  ∀ n, P7761574253673476594.a n = A079946 (n + 1)

end A079946

/-! ## A079946.P17892039672627607371

`A171757(n+2)+A062383(n+1)`
-/

namespace A079946.P17892039672627607371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171757 (n + 2) + A062383 (n + 1)

end

end A079946.P17892039672627607371

namespace A079946

/-- `A171757(n+2)+A062383(n+1)` -/
def P17892039672627607371.Spec : Prop :=
  ∀ n, P17892039672627607371.a n = A079946 (n + 1)

end A079946

/-! ## A079946.P2357828623780559449

`A004760(n+3)+A004760(n+3)`
-/

namespace A079946.P2357828623780559449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004760 (n + 3) + A004760 (n + 3)

end

end A079946.P2357828623780559449

namespace A079946

/-- `A004760(n+3)+A004760(n+3)` -/
def P2357828623780559449.Spec : Prop :=
  ∀ n, P2357828623780559449.a n = A079946 (n + 1)

end A079946

/-! ## A079946.P14169357976489127937

`lt[xor(n, floor(n/2)), n/(-1)^n]`
-/

namespace A079946.P14169357976489127937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) ⌊(n : ℚ) / 2⌋

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A079946.P14169357976489127937

namespace A079946

/-- `lt[xor(n, floor(n/2)), n/(-1)^n]` -/
def P14169357976489127937.Spec : Prop :=
  ∀ n, (P14169357976489127937.a n : ℤ) = A079946 (n + 1)

end A079946

/-! ## A079946.P411657810185564115

`eq[a(floor(n/2))*2, n%2]` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A079946.P411657810185564115
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1] fun n f1 =>
  f1 ⌊(n : ℚ) / 2⌋.toNat * 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A079946.P411657810185564115

namespace A079946

/-- `eq[a(floor(n/2))*2, n%2]` -/
def P411657810185564115.Spec : Prop :=
  ∀ n, (P411657810185564115.a n : ℤ) = A079946 (n + 1)

end A079946

/-! ## A079946.P8291409609766462221

`lt[xor(floor(n/2), lcm(2, n))-1, n-1]`
-/

namespace A079946.P8291409609766462221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ⌊(n : ℚ) / 2⌋ (Nat.lcm 2 n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A079946.P8291409609766462221

namespace A079946

/-- `lt[xor(floor(n/2), lcm(2, n))-1, n-1]` -/
def P8291409609766462221.Spec : Prop :=
  ∀ n, (P8291409609766462221.a n : ℤ) = A079946 (n + 1)

end A079946

/-! ## A079946.P11726961774167990565

`lt[a(floor(n/2))*2, (-1)^n]` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A079946.P11726961774167990565
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1] fun n f1 =>
  f1 ⌊(n : ℚ) / 2⌋.toNat * 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A079946.P11726961774167990565

namespace A079946

/-- `lt[a(floor(n/2))*2, (-1)^n]` -/
def P11726961774167990565.Spec : Prop :=
  ∀ n, (P11726961774167990565.a n : ℤ) = A079946 (n + 1)

end A079946

/-!
# A079947: Partial sums of A030300.

The programs for A079947, the canonical program `A079947.P1188556193560946699` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079947 has offset 1).

The definition of A079947 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A079947.P2887773787300330868

`n+1-A079954(n+1)`
-/

namespace A079947.P2887773787300330868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A079954 (n + 1)

end

end A079947.P2887773787300330868

namespace A079947

/-- `n+1-A079954(n+1)` -/
def P2887773787300330868.Spec : Prop :=
  ∀ n, P2887773787300330868.a n = A079947 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2887773787300330868.correct : P2887773787300330868.Spec := by
  intro n
  simp only [A079947, Nat.add_sub_cancel, A079947.P2887773787300330868.a, A079947.P1188556193560946699.f1, A079947.P1188556193560946699.a, A079954, A079954.P5014454053966606846.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079947

/-! ## A079947.P3029142429729108193

`∑[ceil(log2(2+n))%2]`
-/

namespace A079947.P3029142429729108193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈Real.logb 2 (2 + n : ℝ)⌉ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079947.P3029142429729108193

namespace A079947

/-- `∑[ceil(log2(2+n))%2]` -/
def P3029142429729108193.Spec : Prop :=
  ∀ n, P3029142429729108193.a n = A079947 (n + 1)

end A079947

/-! ## A079947.P12349573503991940716

`∑[and(1, ceil(log2(2+n)))]`
-/

namespace A079947.P12349573503991940716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 ⌈Real.logb 2 (2 + n : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079947.P12349573503991940716

namespace A079947

/-- `∑[and(1, ceil(log2(2+n)))]` -/
def P12349573503991940716.Spec : Prop :=
  ∀ n, P12349573503991940716.a n = A079947 (n + 1)

end A079947

/-! ## A079947.P1188556193560946699

`∑[1-floor(log2(n+1))%2]`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079947

/-- `∑[1-floor(log2(n+1))%2]` -/
def P1188556193560946699.Spec : Prop :=
  ∀ n, P1188556193560946699.a n = A079947 (n + 1)

theorem P1188556193560946699.correct : P1188556193560946699.Spec := by
  intro n
  simp only [A079947, Nat.add_sub_cancel]

end A079947

/-! ## A079947.P641833483538639030

`∑[gcd(2, floor(log2(n+1)))-1]`
-/

namespace A079947.P641833483538639030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 (Nat.log 2 (n + 1)) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079947.P641833483538639030

namespace A079947

/-- `∑[gcd(2, floor(log2(n+1)))-1]` -/
def P641833483538639030.Spec : Prop :=
  ∀ n, P641833483538639030.a n = A079947 (n + 1)

end A079947

/-! ## A079947.P9001452781992667894

`∑[1-a(floor((n-1)/2))]` with `a(0)=1`
-/

namespace A079947.P9001452781992667894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  1 - f1 ⌊((n : ℤ) - 1 : ℚ) / 2⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079947.P9001452781992667894

namespace A079947

/-- `∑[1-a(floor((n-1)/2))]` -/
def P9001452781992667894.Spec : Prop :=
  ∀ n, P9001452781992667894.a n = A079947 (n + 1)

end A079947

/-! ## A079947.P14897509431174728613

`fp[A053738(n+1)-1]`
-/

namespace A079947.P14897509431174728613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053738 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A079947.P14897509431174728613

namespace A079947

/-- `fp[A053738(n+1)-1]` -/
def P14897509431174728613.Spec : Prop :=
  ∀ n, (P14897509431174728613.a n : ℤ) = A079947 (n + 1)

end A079947

/-! ## A079947.P15163987060810897246

`n+2-A275974(n+2)`
-/

namespace A079947.P15163987060810897246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - A275974 (n + 2)

end

end A079947.P15163987060810897246

namespace A079947

/-- `n+2-A275974(n+2)` -/
def P15163987060810897246.Spec : Prop :=
  ∀ n, P15163987060810897246.a n = A079947 (n + 1)

end A079947

/-! ## A079947.P13954778849599543208

`A030301(2*(n+1))+A079954(2*n+1)/2`
-/

namespace A079947.P13954778849599543208
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A030301 (2 * (n + 1)) : ℚ) + (A079954 (2 * n + 1) : ℚ) / 2

end

end A079947.P13954778849599543208

namespace A079947

/-- `A030301(2*(n+1))+A079954(2*n+1)/2` -/
def P13954778849599543208.Spec : Prop :=
  ∀ n, P13954778849599543208.a n = (A079947 (n + 1) : ℚ)

end A079947

/-! ## A079947.P2886304052429622435

`A079954(2*n+3)/2`
-/

namespace A079947.P2886304052429622435
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A079954 (2 * n + 3) : ℚ) / 2

end

end A079947.P2886304052429622435

namespace A079947

/-- `A079954(2*n+3)/2` -/
def P2886304052429622435.Spec : Prop :=
  ∀ n, P2886304052429622435.a n = (A079947 (n + 1) : ℚ)

end A079947

/-! ## A079947.P3703563925195185810

`fp[A346310(n+1)]+1`
-/

namespace A079947.P3703563925195185810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346310 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A079947.P3703563925195185810

namespace A079947

/-- `fp[A346310(n+1)]+1` -/
def P3703563925195185810.Spec : Prop :=
  ∀ n, (P3703563925195185810.a n : ℤ) = A079947 (n + 1)

end A079947

/-!
# A079948: First differences of A079000.

The programs for A079948, the canonical program `A079948.P13030321842741128819` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079948 has offset 1).

The definition of A079948 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A079948.P13030321842741128819

`a(floor(n/2)-2)` with `a(0)=3, a(1)=2, a(2)=1, a(3)=1, a(4)=1, a(5)=2`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079948

/-- `a(floor(n/2)-2)` -/
def P13030321842741128819.Spec : Prop :=
  ∀ n, (P13030321842741128819.a n : ℤ) = A079948 (n + 1)

theorem P13030321842741128819.correct : P13030321842741128819.Spec := by
  intro n
  simp only [A079948, Nat.add_sub_cancel]

end A079948

/-! ## A079948.P16998228765720912699

`A086138(A103701(n+1))`
-/

namespace A079948.P16998228765720912699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086138 (A103701 (n + 1)).toNat

end

end A079948.P16998228765720912699

namespace A079948

/-- `A086138(A103701(n+1))` -/
def P16998228765720912699.Spec : Prop :=
  ∀ n, P16998228765720912699.a n = A079948 (n + 1)

end A079948

/-! ## A079948.P7369569611582929727

`Δ[A079253(n)]`
-/

namespace A079948.P7369569611582929727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079253 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A079948.P7369569611582929727

namespace A079948

/-- `Δ[A079253(n)]` -/
def P7369569611582929727.Spec : Prop :=
  ∀ n, P7369569611582929727.a n = A079948 (n + 1)

end A079948

/-! ## A079948.P15782770729058542898

`Δ[A079000(1+n)]`
-/

namespace A079948.P15782770729058542898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079000 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A079948.P15782770729058542898

namespace A079948

/-- `Δ[A079000(1+n)]` -/
def P15782770729058542898.Spec : Prop :=
  ∀ n, P15782770729058542898.a n = A079948 (n + 1)

end A079948

/-! ## A079948.P10726779664429396062

`A079253(n+1)-A079253(n)`
-/

namespace A079948.P10726779664429396062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079253 (n + 1) - A079253 n

end

end A079948.P10726779664429396062

namespace A079948

/-- `A079253(n+1)-A079253(n)` -/
def P10726779664429396062.Spec : Prop :=
  ∀ n, P10726779664429396062.a n = A079948 (n + 1)

end A079948

/-! ## A079948.P17722670544429114228

`A079000(n+2)-A079000(n+1)`
-/

namespace A079948.P17722670544429114228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079000 (n + 2) - A079000 (n + 1)

end

end A079948.P17722670544429114228

namespace A079948

/-- `A079000(n+2)-A079000(n+1)` -/
def P17722670544429114228.Spec : Prop :=
  ∀ n, P17722670544429114228.a n = A079948 (n + 1)

end A079948

/-! ## A079948.P1003886669228634875

`A305391(A079000(n+2)%A079000(n+1))`
-/

namespace A079948.P1003886669228634875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305391 (Int.tmod (A079000 (n + 2)) (A079000 (n + 1))).toNat

end

end A079948.P1003886669228634875

namespace A079948

/-- `A305391(A079000(n+2)%A079000(n+1))` -/
def P1003886669228634875.Spec : Prop :=
  ∀ n, P1003886669228634875.a n = A079948 (n + 1)

end A079948

/-! ## A079948.P5605283891132552777

`Δ[A080639(n+2)]`
-/

namespace A079948.P5605283891132552777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A079948.P5605283891132552777

namespace A079948

/-- `Δ[A080639(n+2)]` -/
def P5605283891132552777.Spec : Prop :=
  ∀ n, P5605283891132552777.a n = A079948 (n + 1)

end A079948

/-! ## A079948.P4681449057469547377

`A080639(n+3)-A080639(n+2)`
-/

namespace A079948.P4681449057469547377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080639 (n + 3) - A080639 (n + 2)

end

end A079948.P4681449057469547377

namespace A079948

/-- `A080639(n+3)-A080639(n+2)` -/
def P4681449057469547377.Spec : Prop :=
  ∀ n, P4681449057469547377.a n = A079948 (n + 1)

end A079948

/-! ## A079948.P9480924941886446078

`A028242(Δ[A080587(2*n+1)]+1)`
-/

namespace A079948.P9480924941886446078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080587 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (f1 (n + 1) - f1 n + 1).toNat

end

end A079948.P9480924941886446078

namespace A079948

/-- `A028242(Δ[A080587(2*n+1)]+1)` -/
def P9480924941886446078.Spec : Prop :=
  ∀ n, P9480924941886446078.a n = A079948 (n + 1)

end A079948

/-! ## A079948.P6490033775735944948

`Δ[A025480(A080587(2*n+1)+1)]`
-/

namespace A079948.P6490033775735944948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A080587 (2 * n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A079948.P6490033775735944948

namespace A079948

/-- `Δ[A025480(A080587(2*n+1)+1)]` -/
def P6490033775735944948.Spec : Prop :=
  ∀ n, P6490033775735944948.a n = A079948 (n + 1)

end A079948

/-!
# A079949: Special values of Hermite polynomials.

The programs for A079949, the canonical program `A079949.P13248647545111752909` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079949 has offset 0).

The definition of A079949 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079949.P13248647545111752909

`6*a(n-1)+2*(n-1)*a(n-2)` with `a(0)=1, a(1)=6`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079949

/-- `6*a(n-1)+2*(n-1)*a(n-2)` -/
def P13248647545111752909.Spec : Prop :=
  ∀ n, P13248647545111752909.a n = A079949 n

theorem P13248647545111752909.correct : P13248647545111752909.Spec := by
  intro n
  simp only [A079949]

end A079949

/-! ## A079949.P17869192892296683784

`∏[6-2*(1-n)/a(n-1)]` with `a(0)=1`
-/

namespace A079949.P17869192892296683784
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  6 - (2 * (1 - (n : ℤ)) : ℚ) / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A079949.P17869192892296683784

namespace A079949

/-- `∏[6-2*(1-n)/a(n-1)]` -/
def P17869192892296683784.Spec : Prop :=
  ∀ n, P17869192892296683784.a n = (A079949 n : ℚ)

end A079949

/-! ## A079949.P8836766968407629630

`∑{#}[floor(n/2), n!*6^(n-2*#)/((n-2*#)!*#!)]`
-/

namespace A079949.P8836766968407629630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.factorial n : ℚ) * (6 : ℚ) ^ ((n : ℤ) - (2 * k : ℤ) : ℤ) / (Nat.factorial ((n : ℤ) - (2 * k : ℤ)).toNat * Nat.factorial k : ℚ)

end

end A079949.P8836766968407629630

namespace A079949

/-- `∑{#}[floor(n/2), n!*6^(n-2*#)/((n-2*#)!*#!)]` -/
def P8836766968407629630.Spec : Prop :=
  ∀ n, P8836766968407629630.a n = (A079949 n : ℚ)

end A079949

/-!
# A079950: Triangle of n-th prime modulo twice primes less n-th prime.

The programs for A079950, the canonical program `A079950.P548246858557555309` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079950 has offset 1).

The definition of A079950 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079950.P548246858557555309

`A000040(row(n)+1)%(2*A000040(col(n)+1))`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A079950

/-- `A000040(row(n)+1)%(2*A000040(col(n)+1))` -/
def P548246858557555309.Spec : Prop :=
  ∀ n, P548246858557555309.a n = A079950 (n + 1)

theorem P548246858557555309.correct : P548246858557555309.Spec := by
  intro n
  simp only [A079950, Nat.add_sub_cancel]

end A079950

/-! ## A079950.P16372425283306993831

`A005145(n+1)%(2*A037126(n+1))`
-/

namespace A079950.P16372425283306993831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005145 (n + 1)) (2 * A037126 (n + 1))

end

end A079950.P16372425283306993831

namespace A079950

/-- `A005145(n+1)%(2*A037126(n+1))` -/
def P16372425283306993831.Spec : Prop :=
  ∀ n, P16372425283306993831.a n = A079950 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P16372425283306993831.correct : P16372425283306993831.Spec := by
  sequence_tactic Tactics.offset_window_closers [A079950] [A079950.P16372425283306993831.a, A079950.P548246858557555309.a] []

end A079950

/-! ## A079950.P5282098086143473937

`A005145(n+1)%A100484(A193738(n))`
-/

namespace A079950.P5282098086143473937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005145 (n + 1)) (A100484 (A193738 n).toNat)

end

end A079950.P5282098086143473937

namespace A079950

/-- `A005145(n+1)%A100484(A193738(n))` -/
def P5282098086143473937.Spec : Prop :=
  ∀ n, P5282098086143473937.a n = A079950 (n + 1)

end A079950

/-! ## A079950.P2495958703582782066

`A051599(A057944(n))%A005843(A037126(n+1))`
-/

namespace A079950.P2495958703582782066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A051599 (A057944 n).toNat) (A005843 (A037126 (n + 1)).toNat)

end

end A079950.P2495958703582782066

namespace A079950

/-- `A051599(A057944(n))%A005843(A037126(n+1))` -/
def P2495958703582782066.Spec : Prop :=
  ∀ n, P2495958703582782066.a n = A079950 (n + 1)

end A079950

/-! ## A079950.P4427287945035768166

`A000040(A002024(n+1))%A004277(A037126(n+1))`
-/

namespace A079950.P4427287945035768166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (A002024 (n + 1)).toNat) (A004277 (A037126 (n + 1)).toNat)

end

end A079950.P4427287945035768166

namespace A079950

/-- `A000040(A002024(n+1))%A004277(A037126(n+1))` -/
def P4427287945035768166.Spec : Prop :=
  ∀ n, P4427287945035768166.a n = A079950 (n + 1)

end A079950

/-! ## A079950.P12809100546361141535

`A014963(A005145(n+1))%A100484(A002260(n+1))`
-/

namespace A079950.P12809100546361141535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014963 (A005145 (n + 1)).toNat) (A100484 (A002260 (n + 1)).toNat)

end

end A079950.P12809100546361141535

namespace A079950

/-- `A014963(A005145(n+1))%A100484(A002260(n+1))` -/
def P12809100546361141535.Spec : Prop :=
  ∀ n, P12809100546361141535.a n = A079950 (n + 1)

end A079950

/-! ## A079950.P8835323295337791234

`A000040(A349520(2*(n+1)))%A100484(A002260(n+1))`
-/

namespace A079950.P8835323295337791234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (A349520 (2 * (n + 1))).toNat) (A100484 (A002260 (n + 1)).toNat)

end

end A079950.P8835323295337791234

namespace A079950

/-- `A000040(A349520(2*(n+1)))%A100484(A002260(n+1))` -/
def P8835323295337791234.Spec : Prop :=
  ∀ n, P8835323295337791234.a n = A079950 (n + 1)

end A079950

/-! ## A079950.P6086145810764119547

`A006530(A087112(n+1))%(2*A037126(n+1))`
-/

namespace A079950.P6086145810764119547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006530 (A087112 (n + 1)).toNat) (2 * A037126 (n + 1))

end

end A079950.P6086145810764119547

namespace A079950

/-- `A006530(A087112(n+1))%(2*A037126(n+1))` -/
def P6086145810764119547.Spec : Prop :=
  ∀ n, P6086145810764119547.a n = A079950 (n + 1)

end A079950

/-! ## A079950.P9643182260779354749

`A033677(A087112(n+1))%A005843(A037126(n+1))`
-/

namespace A079950.P9643182260779354749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033677 (A087112 (n + 1)).toNat) (A005843 (A037126 (n + 1)).toNat)

end

end A079950.P9643182260779354749

namespace A079950

/-- `A033677(A087112(n+1))%A005843(A037126(n+1))` -/
def P9643182260779354749.Spec : Prop :=
  ∀ n, P9643182260779354749.a n = A079950 (n + 1)

end A079950

/-!
# A079951: Number of primes p with prime(n) == 1 (modulo 2*p).

The programs for A079951, the canonical program `A079951.P11276586117607300718` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079951 has offset 1).

The definition of A079951 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079951.P11276586117607300718

`A001221(floor(A000040(n+1)/2))`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A079951

/-- `A001221(floor(A000040(n+1)/2))` -/
def P11276586117607300718.Spec : Prop :=
  ∀ n, P11276586117607300718.a n = A079951 (n + 1)

theorem P11276586117607300718.correct : P11276586117607300718.Spec := by
  intro n
  simp only [A079951, Nat.add_sub_cancel]

end A079951

/-! ## A079951.P11402414302983617609

`∑{p}[A102781(n+1), C(#, #)]`
-/

namespace A079951.P11402414302983617609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102781 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.choose p p

end

end A079951.P11402414302983617609

namespace A079951

/-- `∑{p}[A102781(n+1), C(#, #)]` -/
def P11402414302983617609.Spec : Prop :=
  ∀ n, (P11402414302983617609.a n : ℤ) = A079951 (n + 1)

end A079951

/-! ## A079951.P6226420515062768639

`∑{p}[A130290(1+n), ceil(1/#)]`
-/

namespace A079951.P6226420515062768639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130290 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, ⌈1 / (p : ℚ)⌉

end

end A079951.P6226420515062768639

namespace A079951

/-- `∑{p}[A130290(1+n), ceil(1/#)]` -/
def P6226420515062768639.Spec : Prop :=
  ∀ n, P6226420515062768639.a n = A079951 (n + 1)

end A079951

/-! ## A079951.P6304360274573669311

`∑{e}[∏{p}[floor(A000040(n+1)/2), #], #]`
-/

namespace A079951.P6304360274573669311
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000040 (n + 1) : ℚ) / 2⌋

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A079951.P6304360274573669311

namespace A079951

/-- `∑{e}[∏{p}[floor(A000040(n+1)/2), #], #]` -/
def P6304360274573669311.Spec : Prop :=
  ∀ n, (P6304360274573669311.a n : ℤ) = A079951 (n + 1)

end A079951

/-! ## A079951.P16298417164299152629

`A001221(floor((p?[round(8*n/7)]-2)/2)+1)`
-/

namespace A079951.P16298417164299152629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 2 : ℚ) / 2⌋ + 1).toNat

end

end A079951.P16298417164299152629

namespace A079951

/-- `A001221(floor((p?[round(8*n/7)]-2)/2)+1)` -/
def P16298417164299152629.Spec : Prop :=
  ∀ n, P16298417164299152629.a n = A079951 (n + 1)

end A079951

/-! ## A079951.P8433092846012301951

`A001222(∏{p}[A130290(n+1), #])`
-/

namespace A079951.P8433092846012301951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130290 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A079951.P8433092846012301951

namespace A079951

/-- `A001222(∏{p}[A130290(n+1), #])` -/
def P8433092846012301951.Spec : Prop :=
  ∀ n, P8433092846012301951.a n = A079951 (n + 1)

end A079951

/-! ## A079951.P9291277308612051304

`A001221(floor(p?[xor(1, n)]/2))`
-/

namespace A079951.P9291277308612051304
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 ⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℚ) / 2⌋.toNat

end

end A079951.P9291277308612051304

namespace A079951

/-- `A001221(floor(p?[xor(1, n)]/2))` -/
def P9291277308612051304.Spec : Prop :=
  ∀ n, P9291277308612051304.a n = A079951 (n + 1)

end A079951

/-! ## A079951.P12194913088900536695

`∑{e}[lt[n, A006530(2*n+1)], ceil(1/#)]`
-/

namespace A079951.P12194913088900536695
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), ⌈1 / (Nat.factorization (f1 n) p : ℚ)⌉

end

end A079951.P12194913088900536695

namespace A079951

/-- `∑{e}[lt[n, A006530(2*n+1)], ceil(1/#)]` -/
def P12194913088900536695.Spec : Prop :=
  ∀ n, P12194913088900536695.a n = A079951 (n + 1)

end A079951

/-! ## A079951.P12724552742356411755

`A106404(A006093(n+1))`
-/

namespace A079951.P12724552742356411755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106404 (A006093 (n + 1)).toNat

end

end A079951.P12724552742356411755

namespace A079951

/-- `A106404(A006093(n+1))` -/
def P12724552742356411755.Spec : Prop :=
  ∀ n, P12724552742356411755.a n = A079951 (n + 1)

end A079951

/-!
# A079952: Number of primes less than prime(n)/2.

The programs for A079952, the canonical program `A079952.P4380485692026145180` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079952 has offset 1).

The definition of A079952 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 554 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A079952.P16536299603800931395

`fp[A020900(n+1)]`
-/

namespace A079952.P16536299603800931395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020900 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A079952.P16536299603800931395

namespace A079952

/-- `fp[A020900(n+1)]` -/
def P16536299603800931395.Spec : Prop :=
  ∀ n, (P16536299603800931395.a n : ℤ) = A079952 (n + 1)

end A079952

/-! ## A079952.P10163429707507939348

`A242096(p?[comp[n²]])`
-/

namespace A079952.P10163429707507939348
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242096 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A079952.P10163429707507939348

namespace A079952

/-- `A242096(p?[comp[n²]])` -/
def P10163429707507939348.Spec : Prop :=
  ∀ n, P10163429707507939348.a n = A079952 (n + 1)

end A079952

/-! ## A079952.P10114564349291210729

`n-A107347(1+n)`
-/

namespace A079952.P10114564349291210729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A107347 (1 + n)

end

end A079952.P10114564349291210729

namespace A079952

/-- `n-A107347(1+n)` -/
def P10114564349291210729.Spec : Prop :=
  ∀ n, P10114564349291210729.a n = A079952 (n + 1)

end A079952

/-! ## A079952.P11627536760354396234

`A055930(n+1)-char[1]`
-/

namespace A079952.P11627536760354396234
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055930 (n + 1) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A079952.P11627536760354396234

namespace A079952

/-- `A055930(n+1)-char[1]` -/
def P11627536760354396234.Spec : Prop :=
  ∀ n, P11627536760354396234.a n = A079952 (n + 1)

end A079952

/-! ## A079952.P4380485692026145180

`A055679(p?[xor(1, n)]-1)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A079952

/-- `A055679(p?[xor(1, n)]-1)` -/
def P4380485692026145180.Spec : Prop :=
  ∀ n, P4380485692026145180.a n = A079952 (n + 1)

theorem P4380485692026145180.correct : P4380485692026145180.Spec := by
  intro n
  simp only [A079952, Nat.add_sub_cancel]

end A079952

/-! ## A079952.P16088280018416390738

`A298861(n+1)-(1+n)`
-/

namespace A079952.P16088280018416390738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298861 (n + 1) - (1 + n : ℤ)

end

end A079952.P16088280018416390738

namespace A079952

/-- `A298861(n+1)-(1+n)` -/
def P16088280018416390738.Spec : Prop :=
  ∀ n, P16088280018416390738.a n = A079952 (n + 1)

end A079952

/-! ## A079952.P9595473624613604034

`A056172(Δ[A007504(n)])`
-/

namespace A079952.P9595473624613604034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056172 (f1 (n + 1) - f1 n).toNat

end

end A079952.P9595473624613604034

namespace A079952

/-- `A056172(Δ[A007504(n)])` -/
def P9595473624613604034.Spec : Prop :=
  ∀ n, P9595473624613604034.a n = A079952 (n + 1)

end A079952

/-! ## A079952.P5548880286930557503

`A033270(A079953(n+1))`
-/

namespace A079952.P5548880286930557503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033270 (A079953 (n + 1)).toNat

end

end A079952.P5548880286930557503

namespace A079952

/-- `A033270(A079953(n+1))` -/
def P5548880286930557503.Spec : Prop :=
  ∀ n, P5548880286930557503.a n = A079952 (n + 1)

end A079952

/-! ## A079952.P2533265571917272307

`A000720(A130290(n+1))`
-/

namespace A079952.P2533265571917272307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A130290 (n + 1)).toNat

end

end A079952.P2533265571917272307

namespace A079952

/-- `A000720(A130290(n+1))` -/
def P2533265571917272307.Spec : Prop :=
  ∀ n, P2533265571917272307.a n = A079952 (n + 1)

end A079952

/-! ## A079952.P4137164560345466826

`A230980(A102781(n+1))`
-/

namespace A079952.P4137164560345466826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 (A102781 (n + 1)).toNat

end

end A079952.P4137164560345466826

namespace A079952

/-- `A230980(A102781(n+1))` -/
def P4137164560345466826.Spec : Prop :=
  ∀ n, P4137164560345466826.a n = A079952 (n + 1)

end A079952

/-! ## A079952.P17608760896080138524

`A159075(n)+A055930(n+1)`
-/

namespace A079952.P17608760896080138524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159075 n + A055930 (n + 1)

end

end A079952.P17608760896080138524

namespace A079952

/-- `A159075(n)+A055930(n+1)` -/
def P17608760896080138524.Spec : Prop :=
  ∀ n, P17608760896080138524.a n = A079952 (n + 1)

end A079952

/-! ## A079952.P5290296368037000627

`A055930(n+1)*A060576(n)`
-/

namespace A079952.P5290296368037000627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055930 (n + 1) * A060576 n

end

end A079952.P5290296368037000627

namespace A079952

/-- `A055930(n+1)*A060576(n)` -/
def P5290296368037000627.Spec : Prop :=
  ∀ n, P5290296368037000627.a n = A079952 (n + 1)

end A079952

/-! ## A079952.P1243773876199778554

`A055930(n+1)*A157928(n)`
-/

namespace A079952.P1243773876199778554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055930 (n + 1) * A157928 n

end

end A079952.P1243773876199778554

namespace A079952

/-- `A055930(n+1)*A157928(n)` -/
def P1243773876199778554.Spec : Prop :=
  ∀ n, P1243773876199778554.a n = A079952 (n + 1)

end A079952

/-! ## A079952.P658885831371234516

`lcm(A055930(n+1), A105812(n))`
-/

namespace A079952.P658885831371234516
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A055930 (n + 1)) (A105812 n)

end

end A079952.P658885831371234516

namespace A079952

/-- `lcm(A055930(n+1), A105812(n))` -/
def P658885831371234516.Spec : Prop :=
  ∀ n, (P658885831371234516.a n : ℤ) = A079952 (n + 1)

end A079952

/-! ## A079952.P1984066958752577455

`xor(A055930(n+1), A063524(n))`
-/

namespace A079952.P1984066958752577455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A055930 (n + 1)) (A063524 n)

end

end A079952.P1984066958752577455

namespace A079952

/-- `xor(A055930(n+1), A063524(n))` -/
def P1984066958752577455.Spec : Prop :=
  ∀ n, P1984066958752577455.a n = A079952 (n + 1)

end A079952

/-! ## A079952.P13028388700093626908

`n+1-A056171(A000040(n+1))`
-/

namespace A079952.P13028388700093626908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A056171 (A000040 (n + 1)).toNat

end

end A079952.P13028388700093626908

namespace A079952

/-- `n+1-A056171(A000040(n+1))` -/
def P13028388700093626908.Spec : Prop :=
  ∀ n, P13028388700093626908.a n = A079952 (n + 1)

end A079952

/-! ## A079952.P11258316321293025600

`A014689(n+1)-A369610(n+1)`
-/

namespace A079952.P11258316321293025600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014689 (n + 1) - A369610 (n + 1)

end

end A079952.P11258316321293025600

namespace A079952

/-- `A014689(n+1)-A369610(n+1)` -/
def P11258316321293025600.Spec : Prop :=
  ∀ n, P11258316321293025600.a n = A079952 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11258316321293025600.correct : P11258316321293025600.Spec := by
  intro n
  simp only [A079952, Nat.add_sub_cancel, A079952.P11258316321293025600.a, A079952.P4380485692026145180.f1, A079952.P4380485692026145180.a, A014689, A014689.P6286543075765329050.a, A055679, A055679.P10795285082955514772.f2, A055679.P10795285082955514772.f1, A055679.P10795285082955514772.a, A369610, A369610.P10507155967084453302.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A230980, A230980.P7768329975809437652.f2, A230980.P7768329975809437652.f1, A230980.P7768329975809437652.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A079952

/-! ## A079952.P7484050924435103045

`n+1-A056171(A008578(n+2))`
-/

namespace A079952.P7484050924435103045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A056171 (A008578 (n + 2)).toNat

end

end A079952.P7484050924435103045

namespace A079952

/-- `n+1-A056171(A008578(n+2))` -/
def P7484050924435103045.Spec : Prop :=
  ∀ n, P7484050924435103045.a n = A079952 (n + 1)

end A079952

/-! ## A079952.P7669630817949140826

`A298861(n+1)%A000027(n+1)`
-/

namespace A079952.P7669630817949140826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A298861 (n + 1)) (A000027 (n + 1))

end

end A079952.P7669630817949140826

namespace A079952

/-- `A298861(n+1)%A000027(n+1)` -/
def P7669630817949140826.Spec : Prop :=
  ∀ n, P7669630817949140826.a n = A079952 (n + 1)

end A079952

/-! ## A079952.P18014365644134892695

`A095116(n+1)%A338361(n+1)`
-/

namespace A079952.P18014365644134892695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A095116 (n + 1)) (A338361 (n + 1))

end

end A079952.P18014365644134892695

namespace A079952

/-- `A095116(n+1)%A338361(n+1)` -/
def P18014365644134892695.Spec : Prop :=
  ∀ n, P18014365644134892695.a n = A079952 (n + 1)

end A079952

/-!
# A079953: Smallest prime p such that prime(n) mod 2*p = prime(n).

The programs for A079953, the canonical program `A079953.P12791131789649481837` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079953 has offset 1).

The definition of A079953 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A079953.P12791131789649481837

`A039734((2*n)%(n+1)+2)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A079953

/-- `A039734((2*n)%(n+1)+2)` -/
def P12791131789649481837.Spec : Prop :=
  ∀ n, P12791131789649481837.a n = A079953 (n + 1)

theorem P12791131789649481837.correct : P12791131789649481837.Spec := by
  intro n
  simp only [A079953, Nat.add_sub_cancel]

end A079953

/-! ## A079953.P12297654440552141260

`A151800(A102781(n+1))`
-/

namespace A079953.P12297654440552141260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A102781 (n + 1)).toNat

end

end A079953.P12297654440552141260

namespace A079953

/-- `A151800(A102781(n+1))` -/
def P12297654440552141260.Spec : Prop :=
  ∀ n, P12297654440552141260.a n = A079953 (n + 1)

end A079953

/-! ## A079953.P12013501673175750482

`A000040(A298861(n+1)-n)`
-/

namespace A079953.P12013501673175750482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A298861 (n + 1) - (n : ℤ)).toNat

end

end A079953.P12013501673175750482

namespace A079953

/-- `A000040(A298861(n+1)-n)` -/
def P12013501673175750482.Spec : Prop :=
  ∀ n, P12013501673175750482.a n = A079953 (n + 1)

end A079953

/-! ## A079953.P8120173959184559485

`A008578(n+2-A107347(n+1))`
-/

namespace A079953.P8120173959184559485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 ((n + 2 : ℤ) - A107347 (n + 1)).toNat

end

end A079953.P8120173959184559485

namespace A079953

/-- `A008578(n+2-A107347(n+1))` -/
def P8120173959184559485.Spec : Prop :=
  ∀ n, P8120173959184559485.a n = A079953 (n + 1)

end A079953

/-! ## A079953.P17987181976326769854

`A001751(A298861(A298861(n+1)-n))`
-/

namespace A079953.P17987181976326769854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001751 (A298861 (A298861 (n + 1) - (n : ℤ)).toNat).toNat

end

end A079953.P17987181976326769854

namespace A079953

/-- `A001751(A298861(A298861(n+1)-n))` -/
def P17987181976326769854.Spec : Prop :=
  ∀ n, P17987181976326769854.a n = A079953 (n + 1)

end A079953

/-! ## A079953.P6796229178610083621

`A283312(A338361(n+1-A107347(n+1)))`
-/

namespace A079953.P6796229178610083621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283312 (A338361 ((n + 1 : ℤ) - A107347 (n + 1)).toNat).toNat

end

end A079953.P6796229178610083621

namespace A079953

/-- `A283312(A338361(n+1-A107347(n+1)))` -/
def P6796229178610083621.Spec : Prop :=
  ∀ n, P6796229178610083621.a n = A079953 (n + 1)

end A079953

/-! ## A079953.P11915800504250044351

`A280864(A280742(n+1-A107347(n+1)))`
-/

namespace A079953.P11915800504250044351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280864 (A280742 ((n + 1 : ℤ) - A107347 (n + 1)).toNat).toNat

end

end A079953.P11915800504250044351

namespace A079953

/-- `A280864(A280742(n+1-A107347(n+1)))` -/
def P11915800504250044351.Spec : Prop :=
  ∀ n, P11915800504250044351.a n = A079953 (n + 1)

end A079953

/-! ## A079953.P1950651783776538026

`A007918(A111333(n+1))`
-/

namespace A079953.P1950651783776538026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007918 (A111333 (n + 1)).toNat

end

end A079953.P1950651783776538026

namespace A079953

/-- `A007918(A111333(n+1))` -/
def P1950651783776538026.Spec : Prop :=
  ∀ n, P1950651783776538026.a n = A079953 (n + 1)

end A079953

/-! ## A079953.P10443728188032120723

`A308052(A000040(n+1))`
-/

namespace A079953.P10443728188032120723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308052 (A000040 (n + 1)).toNat

end

end A079953.P10443728188032120723

namespace A079953

/-- `A308052(A000040(n+1))` -/
def P10443728188032120723.Spec : Prop :=
  ∀ n, P10443728188032120723.a n = A079953 (n + 1)

end A079953

/-! ## A079953.P183559213014953341

`A126918(A243069(A032742(A006093(n+1))))`
-/

namespace A079953.P183559213014953341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126918 (A243069 (A032742 (A006093 (n + 1)).toNat).toNat).toNat

end

end A079953.P183559213014953341

namespace A079953

/-- `A126918(A243069(A032742(A006093(n+1))))` -/
def P183559213014953341.Spec : Prop :=
  ∀ n, P183559213014953341.a n = A079953 (n + 1)

end A079953

/-! ## A079953.P10462141924123491347

`A000040(A079952(n+1)+1)`
-/

namespace A079953.P10462141924123491347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A079952 (n + 1) + 1).toNat

end

end A079953.P10462141924123491347

namespace A079953

/-- `A000040(A079952(n+1)+1)` -/
def P10462141924123491347.Spec : Prop :=
  ∀ n, P10462141924123491347.a n = A079953 (n + 1)

end A079953

/-! ## A079953.P10291819480707135475

`A159477(A130291(n+1))`
-/

namespace A079953.P10291819480707135475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159477 (A130291 (n + 1)).toNat

end

end A079953.P10291819480707135475

namespace A079953

/-- `A159477(A130291(n+1))` -/
def P10291819480707135475.Spec : Prop :=
  ∀ n, P10291819480707135475.a n = A079953 (n + 1)

end A079953

/-!
# A079954: Partial sums of A030301.

The programs for A079954, the canonical program `A079954.P5014454053966606846` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079954 has offset 1).

The definition of A079954 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A079947, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A079954.P5014454053966606846

`n+1-A079947(n+1)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A079954

/-- `n+1-A079947(n+1)` -/
def P5014454053966606846.Spec : Prop :=
  ∀ n, P5014454053966606846.a n = A079954 (n + 1)

theorem P5014454053966606846.correct : P5014454053966606846.Spec := by
  intro n
  simp only [A079954, Nat.add_sub_cancel]

end A079954

/-! ## A079954.P5511995303477100938

`∑[floor(log2(1+n))%2]`
-/

namespace A079954.P5511995303477100938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (1 + n) % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079954.P5511995303477100938

namespace A079954

/-- `∑[floor(log2(1+n))%2]` -/
def P5511995303477100938.Spec : Prop :=
  ∀ n, (P5511995303477100938.a n : ℤ) = A079954 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5511995303477100938.correct : P5511995303477100938.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079954] [A079954.P5511995303477100938.f1, A079954.P5511995303477100938.a, A079954.P5014454053966606846.a] [A079947, A079947.P1188556193560946699.f1, A079947.P1188556193560946699.a]

end A079954

/-! ## A079954.P4432721538355781612

`∑[and(1, floor(log2(1+n)))]`
-/

namespace A079954.P4432721538355781612
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (Nat.log 2 (1 + n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079954.P4432721538355781612

namespace A079954

/-- `∑[and(1, floor(log2(1+n)))]` -/
def P4432721538355781612.Spec : Prop :=
  ∀ n, (P4432721538355781612.a n : ℤ) = A079954 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4432721538355781612.correct : P4432721538355781612.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079954] [A079954.P4432721538355781612.f1, A079954.P4432721538355781612.a, A079954.P5014454053966606846.a] [A079947, A079947.P1188556193560946699.f1, A079947.P1188556193560946699.a]

end A079954

/-! ## A079954.P14004032357241928412

`∑[1-ceil(log2(n+2))%2]`
-/

namespace A079954.P14004032357241928412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.tmod ⌈Real.logb 2 (n + 2 : ℝ)⌉ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079954.P14004032357241928412

namespace A079954

/-- `∑[1-ceil(log2(n+2))%2]` -/
def P14004032357241928412.Spec : Prop :=
  ∀ n, P14004032357241928412.a n = A079954 (n + 1)

end A079954

/-! ## A079954.P10873926095298695583

`∑[2-gcd(2, floor(log2(n+1)))]`
-/

namespace A079954.P10873926095298695583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (Nat.gcd 2 (Nat.log 2 (n + 1)) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079954.P10873926095298695583

namespace A079954

/-- `∑[2-gcd(2, floor(log2(n+1)))]` -/
def P10873926095298695583.Spec : Prop :=
  ∀ n, P10873926095298695583.a n = A079954 (n + 1)

end A079954

/-! ## A079954.P8278212853569836901

`∑[(∑[char[∑[2^n]]]%2)²]`
-/

namespace A079954.P8278212853569836901
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j) % 2) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079954.P8278212853569836901

namespace A079954

/-- `∑[(∑[char[∑[2^n]]]%2)²]` -/
def P8278212853569836901.Spec : Prop :=
  ∀ n, (P8278212853569836901.a n : ℤ) = A079954 (n + 1)

end A079954

/-! ## A079954.P12402772605619990199

`∑[1-a(floor((n-1)/2))]` with `a(0)=0`
-/

namespace A079954.P12402772605619990199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  1 - f1 ⌊((n : ℤ) - 1 : ℚ) / 2⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079954.P12402772605619990199

namespace A079954

/-- `∑[1-a(floor((n-1)/2))]` -/
def P12402772605619990199.Spec : Prop :=
  ∀ n, P12402772605619990199.a n = A079954 (n + 1)

end A079954

/-! ## A079954.P10038163578557506183

`∑[A030301(n+1)]`
-/

namespace A079954.P10038163578557506183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030301 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079954.P10038163578557506183

namespace A079954

/-- `∑[A030301(n+1)]` -/
def P10038163578557506183.Spec : Prop :=
  ∀ n, P10038163578557506183.a n = A079954 (n + 1)

end A079954

/-! ## A079954.P13510833347264621366

`∑[A275973(n+2)]`
-/

namespace A079954.P13510833347264621366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275973 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079954.P13510833347264621366

namespace A079954

/-- `∑[A275973(n+2)]` -/
def P13510833347264621366.Spec : Prop :=
  ∀ n, P13510833347264621366.a n = A079954 (n + 1)

end A079954

/-! ## A079954.P3249386737765459684

`A275974(n+2)-1`
-/

namespace A079954.P3249386737765459684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275974 (n + 2) - 1

end

end A079954.P3249386737765459684

namespace A079954

/-- `A275974(n+2)-1` -/
def P3249386737765459684.Spec : Prop :=
  ∀ n, P3249386737765459684.a n = A079954 (n + 1)

end A079954

/-! ## A079954.P14133925596113700812

`∑[1-A030300(n+1)]`
-/

namespace A079954.P14133925596113700812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A030300 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079954.P14133925596113700812

namespace A079954

/-- `∑[1-A030300(n+1)]` -/
def P14133925596113700812.Spec : Prop :=
  ∀ n, P14133925596113700812.a n = A079954 (n + 1)

end A079954

/-! ## A079954.P4438045360321318832

`∑[A030300(2*(n+1))]`
-/

namespace A079954.P4438045360321318832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030300 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079954.P4438045360321318832

namespace A079954

/-- `∑[A030300(2*(n+1))]` -/
def P4438045360321318832.Spec : Prop :=
  ∀ n, P4438045360321318832.a n = A079954 (n + 1)

end A079954

/-! ## A079954.P2502633243968057359

`∑[1-and(1, A178063(n))]`
-/

namespace A079954.P2502633243968057359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.land 1 (A178063 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079954.P2502633243968057359

namespace A079954

/-- `∑[1-and(1, A178063(n))]` -/
def P2502633243968057359.Spec : Prop :=
  ∀ n, P2502633243968057359.a n = A079954 (n + 1)

end A079954

/-! ## A079954.P9300588464414937163

`∑[1-∑[A154269(n+1)]]`
-/

namespace A079954.P9300588464414937163
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154269 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079954.P9300588464414937163

namespace A079954

/-- `∑[1-∑[A154269(n+1)]]` -/
def P9300588464414937163.Spec : Prop :=
  ∀ n, P9300588464414937163.a n = A079954 (n + 1)

end A079954

/-! ## A079954.P339569097397828889

`∑[char[A053754(n+1)-1]]`
-/

namespace A079954.P339569097397828889
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053754 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079954.P339569097397828889

namespace A079954

/-- `∑[char[A053754(n+1)-1]]` -/
def P339569097397828889.Spec : Prop :=
  ∀ n, (P339569097397828889.a n : ℤ) = A079954 (n + 1)

end A079954

/-! ## A079954.P14386344373315521190

`∑[∑[A154269(2*(n+1))]+1]`
-/

namespace A079954.P14386344373315521190
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154269 (2 * (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079954.P14386344373315521190

namespace A079954

/-- `∑[∑[A154269(2*(n+1))]+1]` -/
def P14386344373315521190.Spec : Prop :=
  ∀ n, P14386344373315521190.a n = A079954 (n + 1)

end A079954

/-! ## A079954.P10199484997350590665

`∑[(n+1-A333470(n+1))²]`
-/

namespace A079954.P10199484997350590665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) - A333470 (n + 1)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079954.P10199484997350590665

namespace A079954

/-- `∑[(n+1-A333470(n+1))²]` -/
def P10199484997350590665.Spec : Prop :=
  ∀ n, P10199484997350590665.a n = A079954 (n + 1)

end A079954

/-! ## A079954.P14799606388538432827

`∑[A010060(A142151(n))]`
-/

namespace A079954.P14799606388538432827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A142151 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079954.P14799606388538432827

namespace A079954

/-- `∑[A010060(A142151(n))]` -/
def P14799606388538432827.Spec : Prop :=
  ∀ n, P14799606388538432827.a n = A079954 (n + 1)

end A079954

/-! ## A079954.P7733352082963351544

`∑[A000035(A000523(n+1))]`
-/

namespace A079954.P7733352082963351544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A000523 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079954.P7733352082963351544

namespace A079954

/-- `∑[A000035(A000523(n+1))]` -/
def P7733352082963351544.Spec : Prop :=
  ∀ n, P7733352082963351544.a n = A079954 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7733352082963351544.correct : P7733352082963351544.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079954] [A079954.P7733352082963351544.f1, A079954.P7733352082963351544.a, A079954.P5014454053966606846.a] [A000035, A000035.P2023072528413494694.a, A000523, A000523.P3314682526375882520.a, A079947, A079947.P1188556193560946699.f1, A079947.P1188556193560946699.a]

end A079954

/-!
# A079955: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=1, r=5, I={0,2,3}.

The programs for A079955, the canonical program `A079955.P13827416927200649135` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079955 has offset 0).

The definition of A079955 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079955.P15742344551969674736

`ogf(1/(1-x^2-x^5-x^6))`
-/

namespace A079955.P15742344551969674736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 0, -1, 0, 0, -1, -1] n

end

end A079955.P15742344551969674736

namespace A079955

/-- `ogf(1/(1-x^2-x^5-x^6))` -/
def P15742344551969674736.Spec : Prop :=
  ∀ n, P15742344551969674736.a n = A079955 n

/-- Found by the tactic `generating_function`. -/
theorem P15742344551969674736.correct : P15742344551969674736.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079955, Nat.add_sub_cancel, A079955.P15742344551969674736.a, A079955.P13827416927200649135.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079955

/-! ## A079955.P13827416927200649135

`a(n-2)+a(n-5)+a(n-6)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=0, a(4)=1, a(5)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079955

/-- `a(n-2)+a(n-5)+a(n-6)` -/
def P13827416927200649135.Spec : Prop :=
  ∀ n, (P13827416927200649135.a n : ℤ) = A079955 n

theorem P13827416927200649135.correct : P13827416927200649135.Spec := by
  intro n
  simp only [A079955]

end A079955

/-! ## A079955.P4241151675235512004

`A017899(n)+a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A079955.P4241151675235512004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A017899 n + a (n - 2)

end

end A079955.P4241151675235512004

namespace A079955

/-- `A017899(n)+a(n-2)` -/
def P4241151675235512004.Spec : Prop :=
  ∀ n, P4241151675235512004.a n = A079955 n

end A079955

/-! ## A079955.P10633221594703306229

`A182097(n)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A079955.P10633221594703306229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1] fun n a =>
  A182097 n - a (n - 3)

end

end A079955.P10633221594703306229

namespace A079955

/-- `A182097(n)-a(n-3)` -/
def P10633221594703306229.Spec : Prop :=
  ∀ n, P10633221594703306229.a n = A079955 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10633221594703306229.correct : P10633221594703306229.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079955] [A079955.P10633221594703306229.a, A079955.P13827416927200649135.a] [A182097, A182097.P4426029162727447789.a]

end A079955

/-! ## A079955.P3254592995394615854

`A003520(n)-a(n-1)` with `a(0)=1`
-/

namespace A079955.P3254592995394615854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A003520 n - a (n - 1)

end

end A079955.P3254592995394615854

namespace A079955

/-- `A003520(n)-a(n-1)` -/
def P3254592995394615854.Spec : Prop :=
  ∀ n, P3254592995394615854.a n = A079955 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3254592995394615854.correct : P3254592995394615854.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079955] [A079955.P3254592995394615854.a, A079955.P13827416927200649135.a] [A003520, A003520.P12173010453307883111.a]

end A079955

/-! ## A079955.P2203369620640250813

`Δ[A099559(n)]-a(n-1)` with `a(0)=1`
-/

namespace A079955.P2203369620640250813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099559 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  f1 (n + 1) - f1 n - a (n - 1)

end

end A079955.P2203369620640250813

namespace A079955

/-- `Δ[A099559(n)]-a(n-1)` -/
def P2203369620640250813.Spec : Prop :=
  ∀ n, P2203369620640250813.a n = A079955 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2203369620640250813.correct : P2203369620640250813.Spec := by
  sequence_tactic Tactics.window7_closers_references [A079955] [A079955.P2203369620640250813.f1, A079955.P2203369620640250813.a, A079955.P13827416927200649135.a] [A099559, A099559.P6296366592033553394.a, A003520, A003520.P12173010453307883111.a]

end A079955

/-! ## A079955.P8238435565687370467

`A099559(n+1)-A099559(n)-a(n-1)` with `a(0)=1`
-/

namespace A079955.P8238435565687370467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A099559 (n + 1) - A099559 n - a (n - 1)

end

end A079955.P8238435565687370467

namespace A079955

/-- `A099559(n+1)-A099559(n)-a(n-1)` -/
def P8238435565687370467.Spec : Prop :=
  ∀ n, P8238435565687370467.a n = A079955 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P8238435565687370467.correct : P8238435565687370467.Spec := by
  sequence_tactic Tactics.window7_closers_references [A079955] [A079955.P8238435565687370467.a, A079955.P13827416927200649135.a] [A099559, A099559.P6296366592033553394.a, A003520, A003520.P12173010453307883111.a]

end A079955

/-!
# A079956: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=1, r=5, I={0,1,4}.

The programs for A079956, the canonical program `A079956.P4017767142604310218` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079956 has offset 0).

The definition of A079956 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079956.P4017767142604310218

`a(n-3)+a(n-4)+a(n-6)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=1, a(4)=1, a(5)=0`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079956

/-- `a(n-3)+a(n-4)+a(n-6)` -/
def P4017767142604310218.Spec : Prop :=
  ∀ n, (P4017767142604310218.a n : ℤ) = A079956 n

theorem P4017767142604310218.correct : P4017767142604310218.Spec := by
  intro n
  simp only [A079956]

end A079956

/-! ## A079956.P3908155944797547771

`ogf(1/(1-x^3-x^4-x^6))`
-/

namespace A079956.P3908155944797547771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 0, 0, -1, -1, 0, -1] n

end

end A079956.P3908155944797547771

namespace A079956

/-- `ogf(1/(1-x^3-x^4-x^6))` -/
def P3908155944797547771.Spec : Prop :=
  ∀ n, P3908155944797547771.a n = A079956 n

/-- Found by the tactic `generating_function`. -/
theorem P3908155944797547771.correct : P3908155944797547771.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079956, Nat.add_sub_cancel, A079956.P3908155944797547771.a, A079956.P4017767142604310218.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079956

/-! ## A079956.P9933195103464126737

`∑{e}[A000984(A247311(n)), #]`
-/

namespace A079956.P9933195103464126737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 (A247311 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A079956.P9933195103464126737

namespace A079956

/-- `∑{e}[A000984(A247311(n)), #]` -/
def P9933195103464126737.Spec : Prop :=
  ∀ n, (P9933195103464126737.a n : ℤ) = A079956 n

end A079956

/-!
# A079957: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=1, r=5, I={0,1,3}.

The programs for A079957, the canonical program `A079957.P12776707084134722511` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079957 has offset 0).

The definition of A079957 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079957.P12776707084134722511

`a(n-3)+a(n-5)+a(n-6)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=1, a(4)=0, a(5)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079957

/-- `a(n-3)+a(n-5)+a(n-6)` -/
def P12776707084134722511.Spec : Prop :=
  ∀ n, (P12776707084134722511.a n : ℤ) = A079957 n

theorem P12776707084134722511.correct : P12776707084134722511.Spec := by
  intro n
  simp only [A079957]

end A079957

/-! ## A079957.P1379793735897412443

`ogf(1/(1-x^3-x^5-x^6))`
-/

namespace A079957.P1379793735897412443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 0, 0, -1, 0, -1, -1] n

end

end A079957.P1379793735897412443

namespace A079957

/-- `ogf(1/(1-x^3-x^5-x^6))` -/
def P1379793735897412443.Spec : Prop :=
  ∀ n, P1379793735897412443.a n = A079957 n

/-- Found by the tactic `generating_function`. -/
theorem P1379793735897412443.correct : P1379793735897412443.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079957, Nat.add_sub_cancel, A079957.P1379793735897412443.a, A079957.P12776707084134722511.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079957

/-! ## A079957.P9953728365185625730

`A353350(A065199(3*n+2))+A036997(2*(n+2))`
-/

namespace A079957.P9953728365185625730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353350 (A065199 (3 * n + 2)).toNat + A036997 (2 * (n + 2))

end

end A079957.P9953728365185625730

namespace A079957

/-- `A353350(A065199(3*n+2))+A036997(2*(n+2))` -/
def P9953728365185625730.Spec : Prop :=
  ∀ n, P9953728365185625730.a n = A079957 n

end A079957

/-! ## A079957.P6268138293508519108

`∑{d}[A295688(n), A103589(#)]`
-/

namespace A079957.P6268138293508519108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295688 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A103589 d

end

end A079957.P6268138293508519108

namespace A079957

/-- `∑{d}[A295688(n), A103589(#)]` -/
def P6268138293508519108.Spec : Prop :=
  ∀ n, P6268138293508519108.a n = A079957 n

end A079957

/-! ## A079957.P2477838828075165628

`A306276(n)%A001222(A041036(n))`
-/

namespace A079957.P2477838828075165628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A306276 n) (A001222 (A041036 n).toNat)

end

end A079957.P2477838828075165628

namespace A079957

/-- `A306276(n)%A001222(A041036(n))` -/
def P2477838828075165628.Spec : Prop :=
  ∀ n, P2477838828075165628.a n = A079957 n

end A079957

/-!
# A079958: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=1, r=5, I={3,4}.

The programs for A079958, the canonical program `A079958.P3492769120901503803` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079958 has offset 0).

The definition of A079958 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079958.P9794417568173014807

`ogf(1/(1-x-x^2-x^3-x^6))`
-/

namespace A079958.P9794417568173014807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -1, -1, -1, 0, 0, -1] n

end

end A079958.P9794417568173014807

namespace A079958

/-- `ogf(1/(1-x-x^2-x^3-x^6))` -/
def P9794417568173014807.Spec : Prop :=
  ∀ n, P9794417568173014807.a n = A079958 n

/-- Found by the tactic `generating_function`. -/
theorem P9794417568173014807.correct : P9794417568173014807.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079958, Nat.add_sub_cancel, A079958.P9794417568173014807.a, A079958.P3492769120901503803.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079958

/-! ## A079958.P3492769120901503803

`a(n-1)+a(n-2)+a(n-3)+a(n-6)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4, a(4)=7, a(5)=13`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079958

/-- `a(n-1)+a(n-2)+a(n-3)+a(n-6)` -/
def P3492769120901503803.Spec : Prop :=
  ∀ n, (P3492769120901503803.a n : ℤ) = A079958 n

theorem P3492769120901503803.correct : P3492769120901503803.Spec := by
  intro n
  simp only [A079958]

end A079958

/-! ## A079958.P4383013109352932051

`A005833(n+2)-A005833(n)`
-/

namespace A079958.P4383013109352932051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005833 (n + 2) - A005833 n

end

end A079958.P4383013109352932051

namespace A079958

/-- `A005833(n+2)-A005833(n)` -/
def P4383013109352932051.Spec : Prop :=
  ∀ n, P4383013109352932051.a n = A079958 n

end A079958

/-! ## A079958.P4449721078047298244

`record[A005833(abs(1-n))]-A005833(n)`
-/

namespace A079958.P4449721078047298244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005833 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A005833 n

end

end A079958.P4449721078047298244

namespace A079958

/-- `record[A005833(abs(1-n))]-A005833(n)` -/
def P4449721078047298244.Spec : Prop :=
  ∀ n, P4449721078047298244.a n = A079958 n

end A079958

/-! ## A079958.P18234015725776077490

`A059633(n+3)-(a(n-2)+a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A079958.P18234015725776077490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A059633 (n + 3) - (a (n - 2) + a (n - 1))

end

end A079958.P18234015725776077490

namespace A079958

/-- `A059633(n+3)-(a(n-2)+a(n-1))` -/
def P18234015725776077490.Spec : Prop :=
  ∀ n, P18234015725776077490.a n = A079958 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18234015725776077490.correct : P18234015725776077490.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079958] [A079958.P18234015725776077490.a, A079958.P3492769120901503803.a] [A059633, A059633.P3179263404459243636.a]

end A079958

/-! ## A079958.P7663688618595127873

`Δ[A005833(n+1)+A005833(n)]`
-/

namespace A079958.P7663688618595127873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005833 (n + 1) + A005833 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A079958.P7663688618595127873

namespace A079958

/-- `Δ[A005833(n+1)+A005833(n)]` -/
def P7663688618595127873.Spec : Prop :=
  ∀ n, P7663688618595127873.a n = A079958 n

end A079958

/-!
# A079959: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=1, r=5, I={2,4}.

The programs for A079959, the canonical program `A079959.P8870896884843882868` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079959 has offset 0).

The definition of A079959 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079959.P5266357384672125456

`ogf(1/(1-x-x^2-x^4-x^6))`
-/

namespace A079959.P5266357384672125456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -1, -1, 0, -1, 0, -1] n

end

end A079959.P5266357384672125456

namespace A079959

/-- `ogf(1/(1-x-x^2-x^4-x^6))` -/
def P5266357384672125456.Spec : Prop :=
  ∀ n, P5266357384672125456.a n = A079959 n

/-- Found by the tactic `generating_function`. -/
theorem P5266357384672125456.correct : P5266357384672125456.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079959, Nat.add_sub_cancel, A079959.P5266357384672125456.a, A079959.P8870896884843882868.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079959

/-! ## A079959.P8870896884843882868

`a(n-1)+a(n-2)+a(n-4)+a(n-6)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=6, a(5)=10`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079959

/-- `a(n-1)+a(n-2)+a(n-4)+a(n-6)` -/
def P8870896884843882868.Spec : Prop :=
  ∀ n, (P8870896884843882868.a n : ℤ) = A079959 n

theorem P8870896884843882868.correct : P8870896884843882868.Spec := by
  intro n
  simp only [A079959]

end A079959

/-! ## A079959.P5762695890929866964

`A003056(A374747(n)²)`
-/

namespace A079959.P5762695890929866964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A374747 n ^ 2).toNat

end

end A079959.P5762695890929866964

namespace A079959

/-- `A003056(A374747(n)²)` -/
def P5762695890929866964.Spec : Prop :=
  ∀ n, P5762695890929866964.a n = A079959 n

end A079959

/-! ## A079959.P9688166718050841030

`row(A028310(A374747(n)²))`
-/

namespace A079959.P9688166718050841030
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A028310 (A374747 n ^ 2).toNat).toNat

end

end A079959.P9688166718050841030

namespace A079959

/-- `row(A028310(A374747(n)²))` -/
def P9688166718050841030.Spec : Prop :=
  ∀ n, (P9688166718050841030.a n : ℤ) = A079959 n

end A079959

/-!
# A079960: Number of permutations satisfying -k <= p(i) - i <= r and p(i) - i not in I, i=1..n, with k=1, r=5, I={2,3}.

The programs for A079960, the canonical program `A079960.P114863560921554240` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079960 has offset 0).

The definition of A079960 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079960.P15833381500610559222

`ogf(1/(1-x-x^2-x^5-x^6))`
-/

namespace A079960.P15833381500610559222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -1, -1, 0, 0, -1, -1] n

end

end A079960.P15833381500610559222

namespace A079960

/-- `ogf(1/(1-x-x^2-x^5-x^6))` -/
def P15833381500610559222.Spec : Prop :=
  ∀ n, P15833381500610559222.a n = A079960 n

/-- Found by the tactic `generating_function`. -/
theorem P15833381500610559222.correct : P15833381500610559222.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079960, Nat.add_sub_cancel, A079960.P15833381500610559222.a, A079960.P114863560921554240.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079960

/-! ## A079960.P114863560921554240

`a(n-1)+a(n-2)+a(n-5)+a(n-6)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=5, a(5)=9`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079960

/-- `a(n-1)+a(n-2)+a(n-5)+a(n-6)` -/
def P114863560921554240.Spec : Prop :=
  ∀ n, (P114863560921554240.a n : ℤ) = A079960 n

theorem P114863560921554240.correct : P114863560921554240.Spec := by
  intro n
  simp only [A079960]

end A079960

/-! ## A079960.P10059498567888205378

`A100196(A024502(n)+A002525(n))`
-/

namespace A079960.P10059498567888205378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (A024502 n + A002525 n).toNat

end

end A079960.P10059498567888205378

namespace A079960

/-- `A100196(A024502(n)+A002525(n))` -/
def P10059498567888205378.Spec : Prop :=
  ∀ n, P10059498567888205378.a n = A079960 n

end A079960

/-! ## A079960.P6421163147241558568

`A038568(A002529(n))`
-/

namespace A079960.P6421163147241558568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038568 (A002529 n).toNat

end

end A079960.P6421163147241558568

namespace A079960

/-- `A038568(A002529(n))` -/
def P6421163147241558568.Spec : Prop :=
  ∀ n, P6421163147241558568.a n = A079960 n

end A079960

/-! ## A079960.P5267798451601675983

`∑[A003056(Δ[A063026(n)])]`
-/

namespace A079960.P5267798451601675983
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063026 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079960.P5267798451601675983

namespace A079960

/-- `∑[A003056(Δ[A063026(n)])]` -/
def P5267798451601675983.Spec : Prop :=
  ∀ n, P5267798451601675983.a n = A079960 n

end A079960

/-!
# A079961: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=1, r=5, I={1,4}.

The programs for A079961, the canonical program `A079961.P3835888446161640458` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079961 has offset 0).

The definition of A079961 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079961.P14020752371710649386

`ogf(1/(1-x-x^3-x^4-x^6))`
-/

namespace A079961.P14020752371710649386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -1, 0, -1, -1, 0, -1] n

end

end A079961.P14020752371710649386

namespace A079961

/-- `ogf(1/(1-x-x^3-x^4-x^6))` -/
def P14020752371710649386.Spec : Prop :=
  ∀ n, P14020752371710649386.a n = A079961 n

/-- Found by the tactic `generating_function`. -/
theorem P14020752371710649386.correct : P14020752371710649386.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079961, Nat.add_sub_cancel, A079961.P14020752371710649386.a, A079961.P3835888446161640458.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079961

/-! ## A079961.P3835888446161640458

`a(n-1)+a(n-3)+a(n-4)+a(n-6)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2, a(4)=4, a(5)=6`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079961

/-- `a(n-1)+a(n-3)+a(n-4)+a(n-6)` -/
def P3835888446161640458.Spec : Prop :=
  ∀ n, (P3835888446161640458.a n : ℤ) = A079961 n

theorem P3835888446161640458.correct : P3835888446161640458.Spec := by
  intro n
  simp only [A079961]

end A079961

/-! ## A079961.P7517785665914135161

`A003056(A151256(n))`
-/

namespace A079961.P7517785665914135161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A151256 n).toNat

end

end A079961.P7517785665914135161

namespace A079961

/-- `A003056(A151256(n))` -/
def P7517785665914135161.Spec : Prop :=
  ∀ n, P7517785665914135161.a n = A079961 n

end A079961

/-! ## A079961.P11818072105967548119

`row(A359794(A204352(n)))`
-/

namespace A079961.P11818072105967548119
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A359794 (A204352 n).toNat).toNat

end

end A079961.P11818072105967548119

namespace A079961

/-- `row(A359794(A204352(n)))` -/
def P11818072105967548119.Spec : Prop :=
  ∀ n, (P11818072105967548119.a n : ℤ) = A079961 n

end A079961

/-! ## A079961.P3350437563098043226

`A103128(A352176(n+1))`
-/

namespace A079961.P3350437563098043226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103128 (A352176 (n + 1)).toNat

end

end A079961.P3350437563098043226

namespace A079961

/-- `A103128(A352176(n+1))` -/
def P3350437563098043226.Spec : Prop :=
  ∀ n, P3350437563098043226.a n = A079961 n

end A079961

/-!
# A079962: Number of permutations satisfying -k <= p(i) - i <= r and p(i) - i not in I, i=1..n, with k=1, r=5, I={1,3}.

The programs for A079962, the canonical program `A079962.P599459434982274545` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079962 has offset 0).

The definition of A079962 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079962.P113074976594571405

`ogf(1/(1-x-x^3-x^5-x^6))`
-/

namespace A079962.P113074976594571405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -1, 0, -1, 0, -1, -1] n

end

end A079962.P113074976594571405

namespace A079962

/-- `ogf(1/(1-x-x^3-x^5-x^6))` -/
def P113074976594571405.Spec : Prop :=
  ∀ n, P113074976594571405.a n = A079962 n

/-- Found by the tactic `generating_function`. -/
theorem P113074976594571405.correct : P113074976594571405.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079962, Nat.add_sub_cancel, A079962.P113074976594571405.a, A079962.P599459434982274545.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079962

/-! ## A079962.P599459434982274545

`a(n-1)+a(n-3)+a(n-5)+a(n-6)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2, a(4)=3, a(5)=5`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079962

/-- `a(n-1)+a(n-3)+a(n-5)+a(n-6)` -/
def P599459434982274545.Spec : Prop :=
  ∀ n, (P599459434982274545.a n : ℤ) = A079962 n

theorem P599459434982274545.correct : P599459434982274545.Spec := by
  intro n
  simp only [A079962]

end A079962

/-! ## A079962.P10521292463929381754

`round(A000045(n+3)/4)`
-/

namespace A079962.P10521292463929381754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A000045 (n + 3) : ℚ) / 4)

end

end A079962.P10521292463929381754

namespace A079962

/-- `round(A000045(n+3)/4)` -/
def P10521292463929381754.Spec : Prop :=
  ∀ n, P10521292463929381754.a n = A079962 n

end A079962

/-! ## A079962.P3600382195787562706

`A005252(n)+a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A079962.P3600382195787562706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  A005252 n + a (n - 3)

end

end A079962.P3600382195787562706

namespace A079962

/-- `A005252(n)+a(n-3)` -/
def P3600382195787562706.Spec : Prop :=
  ∀ n, P3600382195787562706.a n = A079962 n

end A079962

/-! ## A079962.P5336560652336289001

`A293552(n+1)+A293553(n+1)+A004697(n)`
-/

namespace A079962.P5336560652336289001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293552 (n + 1) + (A293553 (n + 1) + A004697 n)

end

end A079962.P5336560652336289001

namespace A079962

/-- `A293552(n+1)+A293553(n+1)+A004697(n)` -/
def P5336560652336289001.Spec : Prop :=
  ∀ n, P5336560652336289001.a n = A079962 n

end A079962

/-! ## A079962.P17628083160588947982

`ceil(∑[A000045(n+1)/4])`
-/

namespace A079962.P17628083160588947982
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (n + 1) : ℚ) / 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A079962.P17628083160588947982

namespace A079962

/-- `ceil(∑[A000045(n+1)/4])` -/
def P17628083160588947982.Spec : Prop :=
  ∀ n, P17628083160588947982.a n = A079962 n

end A079962

/-! ## A079962.P6140613610952047414

`A093040(n)-a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A079962.P6140613610952047414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  A093040 n - a (n - 3)

end

end A079962.P6140613610952047414

namespace A079962

/-- `A093040(n)-a(n-3)` -/
def P6140613610952047414.Spec : Prop :=
  ∀ n, P6140613610952047414.a n = A079962 n

end A079962

/-! ## A079962.P1185927506257181761

`A000045(n+1)-A227047(n)`
-/

namespace A079962.P1185927506257181761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) - A227047 n

end

end A079962.P1185927506257181761

namespace A079962

/-- `A000045(n+1)-A227047(n)` -/
def P1185927506257181761.Spec : Prop :=
  ∀ n, P1185927506257181761.a n = A079962 n

end A079962

/-! ## A079962.P5513898997804707950

`A131132(n)-A293553(n+2)`
-/

namespace A079962.P5513898997804707950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131132 n - A293553 (n + 2)

end

end A079962.P5513898997804707950

namespace A079962

/-- `A131132(n)-A293553(n+2)` -/
def P5513898997804707950.Spec : Prop :=
  ∀ n, P5513898997804707950.a n = A079962 n

end A079962

/-! ## A079962.P1546914324268836268

`A000045(n+1)+A004697(n)-A004695(n+1)`
-/

namespace A079962.P1546914324268836268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A004697 n - A004695 (n + 1))

end

end A079962.P1546914324268836268

namespace A079962

/-- `A000045(n+1)+A004697(n)-A004695(n+1)` -/
def P1546914324268836268.Spec : Prop :=
  ∀ n, P1546914324268836268.a n = A079962 n

end A079962

/-! ## A079962.P14946201457441775858

`Δ[A004697(n+4)]`
-/

namespace A079962.P14946201457441775858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004697 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A079962.P14946201457441775858

namespace A079962

/-- `Δ[A004697(n+4)]` -/
def P14946201457441775858.Spec : Prop :=
  ∀ n, P14946201457441775858.a n = A079962 n

end A079962

/-! ## A079962.P14545335103609350359

`floor((A099517(n)+1)/2)`
-/

namespace A079962.P14545335103609350359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A099517 n + 1 : ℚ) / 2⌋

end

end A079962.P14545335103609350359

namespace A079962

/-- `floor((A099517(n)+1)/2)` -/
def P14545335103609350359.Spec : Prop :=
  ∀ n, P14545335103609350359.a n = A079962 n

end A079962

/-! ## A079962.P8599457370847047819

`A227047(n+3)-A094686(n+1)`
-/

namespace A079962.P8599457370847047819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227047 (n + 3) - A094686 (n + 1)

end

end A079962.P8599457370847047819

namespace A079962

/-- `A227047(n+3)-A094686(n+1)` -/
def P8599457370847047819.Spec : Prop :=
  ∀ n, P8599457370847047819.a n = A079962 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P8599457370847047819.correct : P8599457370847047819.Spec := by
  sequence_tactic Tactics.window7_closers_references [A079962] [A079962.P8599457370847047819.a, A079962.P599459434982274545.a] [A094686, A094686.P17669754225829605447.a, A227047, A227047.P17445397745482103484.a]

end A079962

/-! ## A079962.P8524390777829169779

`A004695(n+3)-A004697(n+3)`
-/

namespace A079962.P8524390777829169779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004695 (n + 3) - A004697 (n + 3)

end

end A079962.P8524390777829169779

namespace A079962

/-- `A004695(n+3)-A004697(n+3)` -/
def P8524390777829169779.Spec : Prop :=
  ∀ n, P8524390777829169779.a n = A079962 n

end A079962

/-! ## A079962.P15472435255188027120

`ceil(∑[round(ϕ*a(n-1))]/4)` with `a(0)=1, a(1)=1`
-/

namespace A079962.P15472435255188027120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (f1 (n - 1) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 4⌉

end

end A079962.P15472435255188027120

namespace A079962

/-- `ceil(∑[round(ϕ*a(n-1))]/4)` -/
def P15472435255188027120.Spec : Prop :=
  ∀ n, P15472435255188027120.a n = A079962 n

end A079962

/-! ## A079962.P17012930503847711530

`floor(∑[a(n-1)+a(n-2)]/4)` with `a(0)=4, a(1)=1, a(2)=2`
-/

namespace A079962.P17012930503847711530
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 1, 2] fun n f1 =>
  f1 (n - 1) + f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 4⌋

end

end A079962.P17012930503847711530

namespace A079962

/-- `floor(∑[a(n-1)+a(n-2)]/4)` -/
def P17012930503847711530.Spec : Prop :=
  ∀ n, P17012930503847711530.a n = A079962 n

end A079962

/-! ## A079962.P4318643278770409681

`floor(A018910(n)/4)`
-/

namespace A079962.P4318643278770409681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A018910 n : ℚ) / 4⌋

end

end A079962.P4318643278770409681

namespace A079962

/-- `floor(A018910(n)/4)` -/
def P4318643278770409681.Spec : Prop :=
  ∀ n, P4318643278770409681.a n = A079962 n

end A079962

/-! ## A079962.P8782027919314445553

`round(A020695(n)/4)`
-/

namespace A079962.P8782027919314445553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A020695 n : ℚ) / 4)

end

end A079962.P8782027919314445553

namespace A079962

/-- `round(A020695(n)/4)` -/
def P8782027919314445553.Spec : Prop :=
  ∀ n, P8782027919314445553.a n = A079962 n

end A079962

/-! ## A079962.P773093599423779955

`round(A212804(n+4)/4)`
-/

namespace A079962.P773093599423779955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A212804 (n + 4) : ℚ) / 4)

end

end A079962.P773093599423779955

namespace A079962

/-- `round(A212804(n+4)/4)` -/
def P773093599423779955.Spec : Prop :=
  ∀ n, P773093599423779955.a n = A079962 n

end A079962

/-! ## A079962.P4756823969086633918

`ceil(A163227(2*(n+1))/4)`
-/

namespace A079962.P4756823969086633918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A163227 (2 * (n + 1)) : ℚ) / 4⌉

end

end A079962.P4756823969086633918

namespace A079962

/-- `ceil(A163227(2*(n+1))/4)` -/
def P4756823969086633918.Spec : Prop :=
  ∀ n, P4756823969086633918.a n = A079962 n

end A079962

/-!
# A079963: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=1, r=5, I={1,2}.

The programs for A079963, the canonical program `A079963.P10287364520062304060` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079963 has offset 0).

The definition of A079963 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079963.P4100284003203917925

`ogf(1/(1-x-x^4-x^5-x^6))`
-/

namespace A079963.P4100284003203917925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -1, 0, 0, -1, -1, -1] n

end

end A079963.P4100284003203917925

namespace A079963

/-- `ogf(1/(1-x-x^4-x^5-x^6))` -/
def P4100284003203917925.Spec : Prop :=
  ∀ n, P4100284003203917925.a n = A079963 n

/-- Found by the tactic `generating_function`. -/
theorem P4100284003203917925.correct : P4100284003203917925.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079963, Nat.add_sub_cancel, A079963.P4100284003203917925.a, A079963.P10287364520062304060.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079963

/-! ## A079963.P10287364520062304060

`a(n-1)+a(n-4)+a(n-5)+a(n-6)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=2, a(5)=4`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079963

/-- `a(n-1)+a(n-4)+a(n-5)+a(n-6)` -/
def P10287364520062304060.Spec : Prop :=
  ∀ n, (P10287364520062304060.a n : ℤ) = A079963 n

theorem P10287364520062304060.correct : P10287364520062304060.Spec := by
  intro n
  simp only [A079963]

end A079963

/-! ## A079963.P15113107177388931138

`A346131(A052284(n))+floor(n/log(55))`
-/

namespace A079963.P15113107177388931138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346131 (A052284 n).toNat + ⌊(n : ℝ) / Real.log (55 : ℝ)⌋

end

end A079963.P15113107177388931138

namespace A079963

/-- `A346131(A052284(n))+floor(n/log(55))` -/
def P15113107177388931138.Spec : Prop :=
  ∀ n, P15113107177388931138.a n = A079963 n

end A079963

/-! ## A079963.P2885973402026481937

`A251631(A000045(n))+A025776(n)`
-/

namespace A079963.P2885973402026481937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251631 (A000045 n).toNat + A025776 n

end

end A079963.P2885973402026481937

namespace A079963

/-- `A251631(A000045(n))+A025776(n)` -/
def P2885973402026481937.Spec : Prop :=
  ∀ n, P2885973402026481937.a n = A079963 n

end A079963

/-!
# A079964: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=1, r=5, I={0,4}.

The programs for A079964, the canonical program `A079964.P9474738282725151748` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079964 has offset 0).

The definition of A079964 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079964.P16353361513268862146

`ogf(1/(1-x^2-x^3-x^4-x^6))`
-/

namespace A079964.P16353361513268862146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 0, -1, -1, -1, 0, -1] n

end

end A079964.P16353361513268862146

namespace A079964

/-- `ogf(1/(1-x^2-x^3-x^4-x^6))` -/
def P16353361513268862146.Spec : Prop :=
  ∀ n, P16353361513268862146.a n = A079964 n

/-- Found by the tactic `generating_function`. -/
theorem P16353361513268862146.correct : P16353361513268862146.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079964, Nat.add_sub_cancel, A079964.P16353361513268862146.a, A079964.P9474738282725151748.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079964

/-! ## A079964.P9474738282725151748

`a(n-2)+a(n-3)+a(n-4)+a(n-6)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=1, a(4)=2, a(5)=2`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079964

/-- `a(n-2)+a(n-3)+a(n-4)+a(n-6)` -/
def P9474738282725151748.Spec : Prop :=
  ∀ n, (P9474738282725151748.a n : ℤ) = A079964 n

theorem P9474738282725151748.correct : P9474738282725151748.Spec := by
  intro n
  simp only [A079964]

end A079964

/-!
# A079965: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=1, r=5, I={0,3}.

The programs for A079965, the canonical program `A079965.P9584363373642291585` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079965 has offset 0).

The definition of A079965 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079965.P2532698621735332329

`ogf(1/(1-x^2-x^3-x^5-x^6))`
-/

namespace A079965.P2532698621735332329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, -1, -1] n

end

end A079965.P2532698621735332329

namespace A079965

/-- `ogf(1/(1-x^2-x^3-x^5-x^6))` -/
def P2532698621735332329.Spec : Prop :=
  ∀ n, P2532698621735332329.a n = A079965 n

/-- Found by the tactic `generating_function`. -/
theorem P2532698621735332329.correct : P2532698621735332329.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079965, Nat.add_sub_cancel, A079965.P2532698621735332329.a, A079965.P9584363373642291585.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079965

/-! ## A079965.P9584363373642291585

`a(n-2)+a(n-3)+a(n-5)+a(n-6)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=1, a(4)=1, a(5)=3`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079965

/-- `a(n-2)+a(n-3)+a(n-5)+a(n-6)` -/
def P9584363373642291585.Spec : Prop :=
  ∀ n, (P9584363373642291585.a n : ℤ) = A079965 n

theorem P9584363373642291585.correct : P9584363373642291585.Spec := by
  intro n
  simp only [A079965]

end A079965

/-!
# A079966: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=1, r=5, I={0,2}.

The programs for A079966, the canonical program `A079966.P17784048176578293918` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079966 has offset 0).

The definition of A079966 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079966.P17306982922532312043

`ogf(1/(1-x^2-x^4-x^5-x^6))`
-/

namespace A079966.P17306982922532312043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 0, -1, 0, -1, -1, -1] n

end

end A079966.P17306982922532312043

namespace A079966

/-- `ogf(1/(1-x^2-x^4-x^5-x^6))` -/
def P17306982922532312043.Spec : Prop :=
  ∀ n, P17306982922532312043.a n = A079966 n

/-- Found by the tactic `generating_function`. -/
theorem P17306982922532312043.correct : P17306982922532312043.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079966, Nat.add_sub_cancel, A079966.P17306982922532312043.a, A079966.P17784048176578293918.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079966

/-! ## A079966.P17784048176578293918

`a(n-2)+a(n-4)+a(n-5)+a(n-6)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=0, a(4)=2, a(5)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079966

/-- `a(n-2)+a(n-4)+a(n-5)+a(n-6)` -/
def P17784048176578293918.Spec : Prop :=
  ∀ n, (P17784048176578293918.a n : ℤ) = A079966 n

theorem P17784048176578293918.correct : P17784048176578293918.Spec := by
  intro n
  simp only [A079966]

end A079966

/-!
# A079967: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=1, r=5, I={4}.

The programs for A079967, the canonical program `A079967.P1791822246229202549` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079967 has offset 0).

The definition of A079967 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079967.P18187128026882587477

`ogf(1/(1-x-x^2-x^3-x^4-x^6))`
-/

namespace A079967.P18187128026882587477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -1, -1, -1, -1, 0, -1] n

end

end A079967.P18187128026882587477

namespace A079967

/-- `ogf(1/(1-x-x^2-x^3-x^4-x^6))` -/
def P18187128026882587477.Spec : Prop :=
  ∀ n, P18187128026882587477.a n = A079967 n

/-- Found by the tactic `generating_function`. -/
theorem P18187128026882587477.correct : P18187128026882587477.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079967, Nat.add_sub_cancel, A079967.P18187128026882587477.a, A079967.P1791822246229202549.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079967

/-! ## A079967.P1791822246229202549

`a(n-1)+a(n-2)+a(n-3)+a(n-4)+a(n-6)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4, a(4)=8, a(5)=15`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079967

/-- `a(n-1)+a(n-2)+a(n-3)+a(n-4)+a(n-6)` -/
def P1791822246229202549.Spec : Prop :=
  ∀ n, (P1791822246229202549.a n : ℤ) = A079967 n

theorem P1791822246229202549.correct : P1791822246229202549.Spec := by
  intro n
  simp only [A079967]

end A079967

/-!
# A079968: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=1, r=5, I={3}.

The programs for A079968, the canonical program `A079968.P6478493570651845996` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079968 has offset 0).

The definition of A079968 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079968.P2343687550081351405

`ogf(1/(1-x-x^2-x^3-x^5-x^6))`
-/

namespace A079968.P2343687550081351405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -1, -1, -1, 0, -1, -1] n

end

end A079968.P2343687550081351405

namespace A079968

/-- `ogf(1/(1-x-x^2-x^3-x^5-x^6))` -/
def P2343687550081351405.Spec : Prop :=
  ∀ n, P2343687550081351405.a n = A079968 n

/-- Found by the tactic `generating_function`. -/
theorem P2343687550081351405.correct : P2343687550081351405.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079968, Nat.add_sub_cancel, A079968.P2343687550081351405.a, A079968.P6478493570651845996.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079968

/-! ## A079968.P6478493570651845996

`a(n-1)+a(n-2)+a(n-3)+a(n-5)+a(n-6)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4, a(4)=7, a(5)=14`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079968

/-- `a(n-1)+a(n-2)+a(n-3)+a(n-5)+a(n-6)` -/
def P6478493570651845996.Spec : Prop :=
  ∀ n, (P6478493570651845996.a n : ℤ) = A079968 n

theorem P6478493570651845996.correct : P6478493570651845996.Spec := by
  intro n
  simp only [A079968]

end A079968

/-! ## A079968.P15056873020203006402

`A054846(A001906(n)+2)-1`
-/

namespace A079968.P15056873020203006402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054846 (A001906 n + 2).toNat - 1

end

end A079968.P15056873020203006402

namespace A079968

/-- `A054846(A001906(n)+2)-1` -/
def P15056873020203006402.Spec : Prop :=
  ∀ n, P15056873020203006402.a n = A079968 n

end A079968

/-! ## A079968.P3763204519811974085

`A100196(A052925(n)-A143438(n))`
-/

namespace A079968.P3763204519811974085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (A052925 n - A143438 n).toNat

end

end A079968.P3763204519811974085

namespace A079968

/-- `A100196(A052925(n)-A143438(n))` -/
def P3763204519811974085.Spec : Prop :=
  ∀ n, P3763204519811974085.a n = A079968 n

end A079968

/-! ## A079968.P17227956738957909636

`A055086(A036675(n))`
-/

namespace A079968.P17227956738957909636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 (A036675 n).toNat

end

end A079968.P17227956738957909636

namespace A079968

/-- `A055086(A036675(n))` -/
def P17227956738957909636.Spec : Prop :=
  ∀ n, P17227956738957909636.a n = A079968 n

end A079968

/-!
# A079969: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=1, r=5, I={2}.

The programs for A079969, the canonical program `A079969.P9460431413561450755` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079969 has offset 0).

The definition of A079969 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079969.P6172792435698961912

`ogf(1/(1-x-x^2-x^4-x^5-x^6))`
-/

namespace A079969.P6172792435698961912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -1, -1, 0, -1, -1, -1] n

end

end A079969.P6172792435698961912

namespace A079969

/-- `ogf(1/(1-x-x^2-x^4-x^5-x^6))` -/
def P6172792435698961912.Spec : Prop :=
  ∀ n, P6172792435698961912.a n = A079969 n

/-- Found by the tactic `generating_function`. -/
theorem P6172792435698961912.correct : P6172792435698961912.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079969, Nat.add_sub_cancel, A079969.P6172792435698961912.a, A079969.P9460431413561450755.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A079969

/-! ## A079969.P9460431413561450755

`a(n-1)+a(n-2)+a(n-4)+a(n-5)+a(n-6)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=6, a(5)=11`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079969

/-- `a(n-1)+a(n-2)+a(n-4)+a(n-5)+a(n-6)` -/
def P9460431413561450755.Spec : Prop :=
  ∀ n, (P9460431413561450755.a n : ℤ) = A079969 n

theorem P9460431413561450755.correct : P9460431413561450755.Spec := by
  intro n
  simp only [A079969]

end A079969

/-! ## A079969.P229432275473761694

`abs(a(n-3)-A282718(n))` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A079969.P229432275473761694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  |a (n - 3) - A282718 n|

end

end A079969.P229432275473761694

namespace A079969

/-- `abs(a(n-3)-A282718(n))` -/
def P229432275473761694.Spec : Prop :=
  ∀ n, P229432275473761694.a n = A079969 n

end A079969

/-! ## A079969.P3093403549010928872

`A089068(n)+1-a(n-3)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A079969.P3093403549010928872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  A089068 n + (1 - a (n - 3))

end

end A079969.P3093403549010928872

namespace A079969

/-- `A089068(n)+1-a(n-3)` -/
def P3093403549010928872.Spec : Prop :=
  ∀ n, P3093403549010928872.a n = A079969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3093403549010928872.correct : P3093403549010928872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079969] [A079969.P3093403549010928872.a, A079969.P9460431413561450755.a] [A089068, A089068.P5558120928903495532.a]

end A079969

/-! ## A079969.P15126344541407431047

`∑[A001590(n+1)]-a(n-3)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A079969.P15126344541407431047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001590 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 3)

end

end A079969.P15126344541407431047

namespace A079969

/-- `∑[A001590(n+1)]-a(n-3)` -/
def P15126344541407431047.Spec : Prop :=
  ∀ n, P15126344541407431047.a n = A079969 n

end A079969

/-! ## A079969.P2491999626860104633

`Δ[A008937(n)]-a(n-3)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A079969.P2491999626860104633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008937 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  f1 (n + 1) - f1 n - a (n - 3)

end

end A079969.P2491999626860104633

namespace A079969

/-- `Δ[A008937(n)]-a(n-3)` -/
def P2491999626860104633.Spec : Prop :=
  ∀ n, P2491999626860104633.a n = A079969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2491999626860104633.correct : P2491999626860104633.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079969] [A079969.P2491999626860104633.f1, A079969.P2491999626860104633.a, A079969.P9460431413561450755.a] [A008937, A008937.P15076862289702076287.a]

end A079969

/-!
# A079971: Number of compositions (ordered partitions) of n into parts 1, 2, and 5.

The programs for A079971, the canonical program `A079971.P16379624065770846404` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079971 has offset 0).

The definition of A079971 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079971.P8126326782699484436

`ogf(1/(1-x-x^2-x^5))`
-/

namespace A079971.P8126326782699484436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -1, -1, 0, 0, -1] n

end

end A079971.P8126326782699484436

namespace A079971

/-- `ogf(1/(1-x-x^2-x^5))` -/
def P8126326782699484436.Spec : Prop :=
  ∀ n, P8126326782699484436.a n = A079971 n

/-- Found by the tactic `generating_function`. -/
theorem P8126326782699484436.correct : P8126326782699484436.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079971, Nat.add_sub_cancel, A079971.P8126326782699484436.a, A079971.P16379624065770846404.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079971

/-! ## A079971.P16379624065770846404

`a(n-1)+a(n-2)+a(n-5)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=5`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079971

/-- `a(n-1)+a(n-2)+a(n-5)` -/
def P16379624065770846404.Spec : Prop :=
  ∀ n, (P16379624065770846404.a n : ℤ) = A079971 n

theorem P16379624065770846404.correct : P16379624065770846404.Spec := by
  intro n
  simp only [A079971]

end A079971

/-! ## A079971.P1161907167283942637

`A340215(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A079971.P1161907167283942637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A340215 (n + 1) - a (n - 1)

end

end A079971.P1161907167283942637

namespace A079971

/-- `A340215(n+1)-a(n-1)` -/
def P1161907167283942637.Spec : Prop :=
  ∀ n, P1161907167283942637.a n = A079971 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1161907167283942637.correct : P1161907167283942637.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079971] [A079971.P1161907167283942637.a, A079971.P16379624065770846404.a] [A340215, A340215.P8583781060442723777.a]

end A079971

/-! ## A079971.P13410852925987048764

`Δ[A340215(n+3)]-A340217(n+1)`
-/

namespace A079971.P13410852925987048764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340215 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A340217 (n + 1)

end

end A079971.P13410852925987048764

namespace A079971

/-- `Δ[A340215(n+3)]-A340217(n+1)` -/
def P13410852925987048764.Spec : Prop :=
  ∀ n, P13410852925987048764.a n = A079971 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P13410852925987048764.correct : P13410852925987048764.Spec := by
  sequence_tactic Tactics.window7_closers_references [A079971] [A079971.P13410852925987048764.f1, A079971.P13410852925987048764.a, A079971.P16379624065770846404.a] [A340215, A340215.P8583781060442723777.a, A340217, A340217.P2153981731815315490.a]

end A079971

/-! ## A079971.P16593705680517128933

`Δ[A020718(n)-A340215(n+4)]`
-/

namespace A079971.P16593705680517128933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020718 n - A340215 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A079971.P16593705680517128933

namespace A079971

/-- `Δ[A020718(n)-A340215(n+4)]` -/
def P16593705680517128933.Spec : Prop :=
  ∀ n, P16593705680517128933.a n = A079971 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P16593705680517128933.correct : P16593705680517128933.Spec := by
  sequence_tactic Tactics.window7_closers_references [A079971] [A079971.P16593705680517128933.f1, A079971.P16593705680517128933.a, A079971.P16379624065770846404.a] [A020718, A020718.P14910920242116792938.a, A340215, A340215.P8583781060442723777.a]

end A079971

/-! ## A079971.P15385877195561022656

`A340217(n+3)%Δ[A340215(n+4)]`
-/

namespace A079971.P15385877195561022656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340215 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A340217 (n + 3)) (f1 (n + 1) - f1 n)

end

end A079971.P15385877195561022656

namespace A079971

/-- `A340217(n+3)%Δ[A340215(n+4)]` -/
def P15385877195561022656.Spec : Prop :=
  ∀ n, P15385877195561022656.a n = A079971 n

end A079971

/-!
# A079972: Number of permutations satisfying -k <= p(i)-i <= r and p(i)-i not in I, i=1..n, with k=1, r=4, I={1,2}.

The programs for A079972, the canonical program `A079972.P9555136105867358654` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079972 has offset 0).

The definition of A079972 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079972.P7953821432647005984

`ogf(1/(1-x-x^4-x^5))`
-/

namespace A079972.P7953821432647005984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -1, 0, 0, -1, -1] n

end

end A079972.P7953821432647005984

namespace A079972

/-- `ogf(1/(1-x-x^4-x^5))` -/
def P7953821432647005984.Spec : Prop :=
  ∀ n, P7953821432647005984.a n = A079972 n

/-- Found by the tactic `generating_function`. -/
theorem P7953821432647005984.correct : P7953821432647005984.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079972, Nat.add_sub_cancel, A079972.P7953821432647005984.a, A079972.P9555136105867358654.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079972

/-! ## A079972.P9555136105867358654

`a(n-1)+a(n-4)+a(n-5)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=2`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079972

/-- `a(n-1)+a(n-4)+a(n-5)` -/
def P9555136105867358654.Spec : Prop :=
  ∀ n, (P9555136105867358654.a n : ℤ) = A079972 n

theorem P9555136105867358654.correct : P9555136105867358654.Spec := by
  intro n
  simp only [A079972]

end A079972

/-! ## A079972.P13877010821239700741

`A116975(1+n)-a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A079972.P13877010821239700741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  A116975 (1 + n) - a (n - 3)

end

end A079972.P13877010821239700741

namespace A079972

/-- `A116975(1+n)-a(n-3)` -/
def P13877010821239700741.Spec : Prop :=
  ∀ n, P13877010821239700741.a n = A079972 n

end A079972

/-! ## A079972.P18300467522394526321

`A343305(A187829(n+1))+A143283(n)`
-/

namespace A079972.P18300467522394526321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343305 (A187829 (n + 1)).toNat + A143283 n

end

end A079972.P18300467522394526321

namespace A079972

/-- `A343305(A187829(n+1))+A143283(n)` -/
def P18300467522394526321.Spec : Prop :=
  ∀ n, P18300467522394526321.a n = A079972 n

end A079972

/-! ## A079972.P8669392011367674168

`A343305(A077168(n))+A143283(n)`
-/

namespace A079972.P8669392011367674168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343305 (A077168 n).toNat + A143283 n

end

end A079972.P8669392011367674168

namespace A079972

/-- `A343305(A077168(n))+A143283(n)` -/
def P8669392011367674168.Spec : Prop :=
  ∀ n, P8669392011367674168.a n = A079972 n

end A079972

/-!
# A079973: Number of permutations satisfying -k <= p(i) - i <= r and p(i) - i not in I, i=1..n, with k=1, r=4, I={0,3}.

The programs for A079973, the canonical program `A079973.P15178959724728362695` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079973 has offset 0).

The definition of A079973 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079973.P10998926274318419846

`ogf(1/(1-x^2-x^3-x^5))`
-/

namespace A079973.P10998926274318419846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 0, -1, -1, 0, -1] n

end

end A079973.P10998926274318419846

namespace A079973

/-- `ogf(1/(1-x^2-x^3-x^5))` -/
def P10998926274318419846.Spec : Prop :=
  ∀ n, P10998926274318419846.a n = A079973 n

/-- Found by the tactic `generating_function`. -/
theorem P10998926274318419846.correct : P10998926274318419846.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079973, Nat.add_sub_cancel, A079973.P10998926274318419846.a, A079973.P15178959724728362695.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079973

/-! ## A079973.P15178959724728362695

`a(n-2)+a(n-3)+a(n-5)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=1, a(4)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079973

/-- `a(n-2)+a(n-3)+a(n-5)` -/
def P15178959724728362695.Spec : Prop :=
  ∀ n, (P15178959724728362695.a n : ℤ) = A079973 n

theorem P15178959724728362695.correct : P15178959724728362695.Spec := by
  intro n
  simp only [A079973]

end A079973

/-! ## A079973.P15699821561072026527

`Δ[A176513(n+5)/2]`
-/

namespace A079973.P15699821561072026527
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A176513 (n + 5) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A079973.P15699821561072026527

namespace A079973

/-- `Δ[A176513(n+5)/2]` -/
def P15699821561072026527.Spec : Prop :=
  ∀ n, P15699821561072026527.a n = (A079973 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P15699821561072026527.correct : P15699821561072026527.Spec := by
  sequence_tactic Tactics.window7_closers_references [A079973] [A079973.P15699821561072026527.f1, A079973.P15699821561072026527.a, A079973.P15178959724728362695.a] [A176513, A176513.P3930565845232458741.a]

end A079973

/-! ## A079973.P15394660555773267982

`(A176513(n+6)-A176513(n+5))/2`
-/

namespace A079973.P15394660555773267982
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A176513 (n + 6) - A176513 (n + 5) : ℚ) / 2

end

end A079973.P15394660555773267982

namespace A079973

/-- `(A176513(n+6)-A176513(n+5))/2` -/
def P15394660555773267982.Spec : Prop :=
  ∀ n, P15394660555773267982.a n = (A079973 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P15394660555773267982.correct : P15394660555773267982.Spec := by
  sequence_tactic Tactics.window7_closers_references [A079973] [A079973.P15394660555773267982.a, A079973.P15178959724728362695.a] [A176513, A176513.P3930565845232458741.a]

end A079973

/-! ## A079973.P7233020844798656839

`A014682(Δ[A176513(n+5)])`
-/

namespace A079973.P7233020844798656839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176513 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (f1 (n + 1) - f1 n).toNat

end

end A079973.P7233020844798656839

namespace A079973

/-- `A014682(Δ[A176513(n+5)])` -/
def P7233020844798656839.Spec : Prop :=
  ∀ n, P7233020844798656839.a n = A079973 n

end A079973

/-!
# A079974: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=1, r=4, I={0,2}.

The programs for A079974, the canonical program `A079974.P10582196304377272659` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079974 has offset 0).

The definition of A079974 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079974.P5066426935815607461

`ogf(1/(1-x^2-x^4-x^5))`
-/

namespace A079974.P5066426935815607461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 0, -1, 0, -1, -1] n

end

end A079974.P5066426935815607461

namespace A079974

/-- `ogf(1/(1-x^2-x^4-x^5))` -/
def P5066426935815607461.Spec : Prop :=
  ∀ n, P5066426935815607461.a n = A079974 n

/-- Found by the tactic `generating_function`. -/
theorem P5066426935815607461.correct : P5066426935815607461.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079974, Nat.add_sub_cancel, A079974.P5066426935815607461.a, A079974.P10582196304377272659.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079974

/-! ## A079974.P10582196304377272659

`a(n-2)+a(n-4)+a(n-5)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=0, a(4)=2`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079974

/-- `a(n-2)+a(n-4)+a(n-5)` -/
def P10582196304377272659.Spec : Prop :=
  ∀ n, (P10582196304377272659.a n : ℤ) = A079974 n

theorem P10582196304377272659.correct : P10582196304377272659.Spec := by
  intro n
  simp only [A079974]

end A079974

/-! ## A079974.P18185588499461399942

`A017898(n)+a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A079974.P18185588499461399942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A017898 n + a (n - 2)

end

end A079974.P18185588499461399942

namespace A079974

/-- `A017898(n)+a(n-2)` -/
def P18185588499461399942.Spec : Prop :=
  ∀ n, P18185588499461399942.a n = A079974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18185588499461399942.correct : P18185588499461399942.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079974] [A079974.P18185588499461399942.a, A079974.P10582196304377272659.a] [A017898, A017898.P10310695555956368774.a]

end A079974

/-! ## A079974.P5580377313279484644

`A103632(n)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A079974.P5580377313279484644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1] fun n a =>
  A103632 n - a (n - 3)

end

end A079974.P5580377313279484644

namespace A079974

/-- `A103632(n)-a(n-3)` -/
def P5580377313279484644.Spec : Prop :=
  ∀ n, P5580377313279484644.a n = A079974 n

end A079974

/-! ## A079974.P9895745941034974072

`A003269(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A079974.P9895745941034974072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A003269 (n + 1) - a (n - 1)

end

end A079974.P9895745941034974072

namespace A079974

/-- `A003269(n+1)-a(n-1)` -/
def P9895745941034974072.Spec : Prop :=
  ∀ n, P9895745941034974072.a n = A079974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9895745941034974072.correct : P9895745941034974072.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079974] [A079974.P9895745941034974072.a, A079974.P10582196304377272659.a] [A003269, A003269.P4495864576817426483.a]

end A079974

/-! ## A079974.P14105325886040136663

`∑[Δ[A003269(n)]-a(n-1)]` with `a(0)=1`
-/

namespace A079974.P14105325886040136663
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003269 n

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f2 (n + 1) - f2 n - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A079974.P14105325886040136663

namespace A079974

/-- `∑[Δ[A003269(n)]-a(n-1)]` -/
def P14105325886040136663.Spec : Prop :=
  ∀ n, P14105325886040136663.a n = A079974 n

end A079974

/-! ## A079974.P13517107846196846954

`Δ[A098578(n)]-a(n-1)` with `a(0)=1`
-/

namespace A079974.P13517107846196846954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098578 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  f1 (n + 1) - f1 n - a (n - 1)

end

end A079974.P13517107846196846954

namespace A079974

/-- `Δ[A098578(n)]-a(n-1)` -/
def P13517107846196846954.Spec : Prop :=
  ∀ n, P13517107846196846954.a n = A079974 n

end A079974

/-!
# A079975: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=1, r=4, I={3}.

The programs for A079975, the canonical program `A079975.P3410767544258537462` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079975 has offset 0).

The definition of A079975 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079975.P15071343748103038621

`ogf(1/(1-x-x^2-x^3-x^5))`
-/

namespace A079975.P15071343748103038621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -1, -1, -1, 0, -1] n

end

end A079975.P15071343748103038621

namespace A079975

/-- `ogf(1/(1-x-x^2-x^3-x^5))` -/
def P15071343748103038621.Spec : Prop :=
  ∀ n, P15071343748103038621.a n = A079975 n

/-- Found by the tactic `generating_function`. -/
theorem P15071343748103038621.correct : P15071343748103038621.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079975, Nat.add_sub_cancel, A079975.P15071343748103038621.a, A079975.P3410767544258537462.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079975

/-! ## A079975.P3410767544258537462

`a(n-1)+a(n-2)+a(n-3)+a(n-5)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4, a(4)=7`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079975

/-- `a(n-1)+a(n-2)+a(n-3)+a(n-5)` -/
def P3410767544258537462.Spec : Prop :=
  ∀ n, (P3410767544258537462.a n : ℤ) = A079975 n

theorem P3410767544258537462.correct : P3410767544258537462.Spec := by
  intro n
  simp only [A079975]

end A079975

/-! ## A079975.P6430492432706734718

`or(A037800(A185335(n)), A257792(n))`
-/

namespace A079975.P6430492432706734718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A037800 (A185335 n).toNat) (A257792 n)

end

end A079975.P6430492432706734718

namespace A079975

/-- `or(A037800(A185335(n)), A257792(n))` -/
def P6430492432706734718.Spec : Prop :=
  ∀ n, P6430492432706734718.a n = A079975 n

end A079975

/-! ## A079975.P14326150336645008304

`or(A257792(n), A266003(A165653(n)))`
-/

namespace A079975.P14326150336645008304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A257792 n) (A266003 (A165653 n).toNat)

end

end A079975.P14326150336645008304

namespace A079975

/-- `or(A257792(n), A266003(A165653(n)))` -/
def P14326150336645008304.Spec : Prop :=
  ∀ n, P14326150336645008304.a n = A079975 n

end A079975

/-! ## A079975.P125276846095304920

`A080595(A148298(n))`
-/

namespace A079975.P125276846095304920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080595 (A148298 n).toNat

end

end A079975.P125276846095304920

namespace A079975

/-- `A080595(A148298(n))` -/
def P125276846095304920.Spec : Prop :=
  ∀ n, P125276846095304920.a n = A079975 n

end A079975

/-!
# A079976: Expansion of g.f. 1/(1-x-x^2-x^4-x^5).

The programs for A079976, the canonical program `A079976.P11669340783606746827` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079976 has offset 0).

The definition of A079976 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x-x^2-x^4-x^5))` (program `A079976.P11669340783606746827`, by `A079976.P11669340783606746827.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A079976.P11669340783606746827

`ogf(1/(1-x-x^2-x^4-x^5))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079976

/-- `ogf(1/(1-x-x^2-x^4-x^5))` -/
def P11669340783606746827.Spec : Prop :=
  ∀ n, P11669340783606746827.a n = A079976 n

theorem P11669340783606746827.correct : P11669340783606746827.Spec := by
  intro n
  simp only [A079976]

end A079976

/-! ## A079976.P3761758599368980312

`a(n-1)+a(n-2)+a(n-4)+a(n-5)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=6`
-/

namespace A079976.P3761758599368980312
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 3, 6] fun n a =>
  a (n - 1) + a (n - 2) + a (n - 4) + a (n - 5)

end

end A079976.P3761758599368980312

namespace A079976

/-- `a(n-1)+a(n-2)+a(n-4)+a(n-5)` -/
def P3761758599368980312.Spec : Prop :=
  ∀ n, (P3761758599368980312.a n : ℤ) = A079976 n

/-- Found by the tactic `generating_function`. -/
theorem P3761758599368980312.correct : P3761758599368980312.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079976, Nat.add_sub_cancel, A079976.P3761758599368980312.a, A079976.P11669340783606746827.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079976

/-! ## A079976.P9121253593838035204

`A188223(n-2)+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A079976.P9121253593838035204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A188223 (n - 2) + a (n - 1)

end

end A079976.P9121253593838035204

namespace A079976

/-- `A188223(n-2)+a(n-1)` -/
def P9121253593838035204.Spec : Prop :=
  ∀ n, P9121253593838035204.a n = A079976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9121253593838035204.correct : P9121253593838035204.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079976] [A079976.P9121253593838035204.a, A079976.P11669340783606746827.a] [A188223, A188223.P11687469787873118712.a]

end A079976

/-! ## A079976.P9405710217543018950

`A164387(n-2)+a(n-2)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A079976.P9405710217543018950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  A164387 (n - 2) + a (n - 2)

end

end A079976.P9405710217543018950

namespace A079976

/-- `A164387(n-2)+a(n-2)` -/
def P9405710217543018950.Spec : Prop :=
  ∀ n, P9405710217543018950.a n = A079976 n

end A079976

/-! ## A079976.P4929281790406465903

`A014743(n)-a(n-1)` with `a(0)=1`
-/

namespace A079976.P4929281790406465903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A014743 n - a (n - 1)

end

end A079976.P4929281790406465903

namespace A079976

/-- `A014743(n)-a(n-1)` -/
def P4929281790406465903.Spec : Prop :=
  ∀ n, P4929281790406465903.a n = A079976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4929281790406465903.correct : P4929281790406465903.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079976] [A079976.P4929281790406465903.a, A079976.P11669340783606746827.a] [A014743, A014743.P3301962396233097745.a]

end A079976

/-! ## A079976.P3115157019876080733

`∑[A164387(A289207(n))]-a(n-1)` with `a(0)=1`
-/

namespace A079976.P3115157019876080733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164387 (A289207 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 1)

end

end A079976.P3115157019876080733

namespace A079976

/-- `∑[A164387(A289207(n))]-a(n-1)` -/
def P3115157019876080733.Spec : Prop :=
  ∀ n, P3115157019876080733.a n = A079976 n

end A079976

/-! ## A079976.P2976693283196062808

`∑[A164387(A004275(n)-n)]-a(n-1)` with `a(0)=1`
-/

namespace A079976.P2976693283196062808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164387 (A004275 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 1)

end

end A079976.P2976693283196062808

namespace A079976

/-- `∑[A164387(A004275(n)-n)]-a(n-1)` -/
def P2976693283196062808.Spec : Prop :=
  ∀ n, P2976693283196062808.a n = A079976 n

end A079976

/-!
# A079977: Fibonacci numbers interspersed with zeros.

The programs for A079977, the canonical program `A079977.P5176003512458126171` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079977 has offset 0).

The definition of A079977 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079977.P4351371152675356054

`ogf(1/(1-x^2-x^4))`
-/

namespace A079977.P4351371152675356054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 0, -1, 0, -1] n

end

end A079977.P4351371152675356054

namespace A079977

/-- `ogf(1/(1-x^2-x^4))` -/
def P4351371152675356054.Spec : Prop :=
  ∀ n, P4351371152675356054.a n = A079977 n

/-- Found by the tactic `generating_function`. -/
theorem P4351371152675356054.correct : P4351371152675356054.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079977, Nat.add_sub_cancel, A079977.P4351371152675356054.a, A079977.P5176003512458126171.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A079977

/-! ## A079977.P5176003512458126171

`a(n-2)+a(n-4)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=0`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079977

/-- `a(n-2)+a(n-4)` -/
def P5176003512458126171.Spec : Prop :=
  ∀ n, (P5176003512458126171.a n : ℤ) = A079977 n

theorem P5176003512458126171.correct : P5176003512458126171.Spec := by
  intro n
  simp only [A079977]

end A079977

/-! ## A079977.P13936455640944610301

`(1+(-1)^n)*A000045(floor((n+2)/2))/2`
-/

namespace A079977.P13936455640944610301
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 + (-1) ^ n) * A000045 ⌊(n + 2 : ℚ) / 2⌋.toNat : ℚ) / 2

end

end A079977.P13936455640944610301

namespace A079977

/-- `(1+(-1)^n)*A000045(floor((n+2)/2))/2` -/
def P13936455640944610301.Spec : Prop :=
  ∀ n, P13936455640944610301.a n = (A079977 n : ℚ)

end A079977

/-! ## A079977.P4484992800113035293

`round(ϕ*a(n-2))` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A079977.P4484992800113035293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1] fun n a =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (a (n - 2) : ℝ))

end

end A079977.P4484992800113035293

namespace A079977

/-- `round(ϕ*a(n-2))` -/
def P4484992800113035293.Spec : Prop :=
  ∀ n, P4484992800113035293.a n = A079977 n

end A079977

/-! ## A079977.P2745542996613123357

`abs(Δ[a(n-4)-a(n-2)])` with `a(0)=-1, a(1)=0, a(2)=0, a(3)=-1`
-/

namespace A079977.P2745542996613123357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1, 0, 0, -1] fun n f1 =>
  f1 (n - 4) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A079977.P2745542996613123357

namespace A079977

/-- `abs(Δ[a(n-4)-a(n-2)])` -/
def P2745542996613123357.Spec : Prop :=
  ∀ n, P2745542996613123357.a n = A079977 n

end A079977

/-! ## A079977.P15560371774514405270

`A000045(∑[n+1]%(2+n))`
-/

namespace A079977.P15560371774514405270
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 ((∑ j ∈ Finset.range (n + 1), f1 j) % (2 + n))

end

end A079977.P15560371774514405270

namespace A079977

/-- `A000045(∑[n+1]%(2+n))` -/
def P15560371774514405270.Spec : Prop :=
  ∀ n, P15560371774514405270.a n = A079977 n

end A079977

/-! ## A079977.P4369189747146671771

`A103609(n+2)-a(n-1)` with `a(0)=1`
-/

namespace A079977.P4369189747146671771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A103609 (n + 2) - a (n - 1)

end

end A079977.P4369189747146671771

namespace A079977

/-- `A103609(n+2)-a(n-1)` -/
def P4369189747146671771.Spec : Prop :=
  ∀ n, P4369189747146671771.a n = A079977 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4369189747146671771.correct : P4369189747146671771.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079977] [A079977.P4369189747146671771.a, A079977.P5176003512458126171.a] [A103609, A103609.P15544429394990847361.a]

end A079977

/-! ## A079977.P3287494060932823946

`(n+1)%2*A000045(floor((n+2)/2))`
-/

namespace A079977.P3287494060932823946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) % 2 : ℕ) : ℤ) * A000045 ⌊(n + 2 : ℚ) / 2⌋.toNat

end

end A079977.P3287494060932823946

namespace A079977

/-- `(n+1)%2*A000045(floor((n+2)/2))` -/
def P3287494060932823946.Spec : Prop :=
  ∀ n, P3287494060932823946.a n = A079977 n

end A079977

/-! ## A079977.P14596066524850643197

`A000045(∑[1-a(n-1)])-a(n-1)` with `a(0)=1`
-/

namespace A079977.P14596066524850643197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  1 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000045 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - a (n - 1)

end

end A079977.P14596066524850643197

namespace A079977

/-- `A000045(∑[1-a(n-1)])-a(n-1)` -/
def P14596066524850643197.Spec : Prop :=
  ∀ n, P14596066524850643197.a n = A079977 n

end A079977

/-! ## A079977.P3946258745272885548

`A212804(A179820(n))`
-/

namespace A079977.P3946258745272885548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (A179820 n).toNat

end

end A079977.P3946258745272885548

namespace A079977

/-- `A212804(A179820(n))` -/
def P3946258745272885548.Spec : Prop :=
  ∀ n, P3946258745272885548.a n = A079977 n

end A079977

/-! ## A079977.P5649775471574952263

`A103610(A019427(n+1))`
-/

namespace A079977.P5649775471574952263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103610 (A019427 (n + 1)).toNat

end

end A079977.P5649775471574952263

namespace A079977

/-- `A103610(A019427(n+1))` -/
def P5649775471574952263.Spec : Prop :=
  ∀ n, P5649775471574952263.a n = A079977 n

end A079977

/-! ## A079977.P10548304334432483841

`A103609(A330602(n+1))`
-/

namespace A079977.P10548304334432483841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (A330602 (n + 1)).toNat

end

end A079977.P10548304334432483841

namespace A079977

/-- `A103609(A330602(n+1))` -/
def P10548304334432483841.Spec : Prop :=
  ∀ n, P10548304334432483841.a n = A079977 n

end A079977

/-! ## A079977.P17689296330364324374

`A059841(n)*A272912(n+1)`
-/

namespace A079977.P17689296330364324374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n * A272912 (n + 1)

end

end A079977.P17689296330364324374

namespace A079977

/-- `A059841(n)*A272912(n+1)` -/
def P17689296330364324374.Spec : Prop :=
  ∀ n, P17689296330364324374.a n = A079977 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17689296330364324374.correct : P17689296330364324374.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079977] [A079977.P17689296330364324374.a, A079977.P5176003512458126171.a] [A059841, A059841.P7264174615531153985.a, A272912, A272912.P10942650761914702579.a]

end A079977

/-! ## A079977.P2756802981159951589

`A059841(n)*A105800(n+2)`
-/

namespace A079977.P2756802981159951589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n * A105800 (n + 2)

end

end A079977.P2756802981159951589

namespace A079977

/-- `A059841(n)*A105800(n+2)` -/
def P2756802981159951589.Spec : Prop :=
  ∀ n, P2756802981159951589.a n = A079977 n

end A079977

/-! ## A079977.P1526720471144615097

`A000035(n+1)*A272912(n+1)`
-/

namespace A079977.P1526720471144615097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (n + 1) * A272912 (n + 1)

end

end A079977.P1526720471144615097

namespace A079977

/-- `A000035(n+1)*A272912(n+1)` -/
def P1526720471144615097.Spec : Prop :=
  ∀ n, P1526720471144615097.a n = A079977 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1526720471144615097.correct : P1526720471144615097.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079977] [A079977.P1526720471144615097.a, A079977.P5176003512458126171.a] [A000035, A000035.P2023072528413494694.a, A272912, A272912.P10942650761914702579.a]

end A079977

/-! ## A079977.P17564490618932170056

`A059841(n)*A174619(n+1)`
-/

namespace A079977.P17564490618932170056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n * A174619 (n + 1)

end

end A079977.P17564490618932170056

namespace A079977

/-- `A059841(n)*A174619(n+1)` -/
def P17564490618932170056.Spec : Prop :=
  ∀ n, P17564490618932170056.a n = A079977 n

end A079977

/-! ## A079977.P10136020905644720897

`A053602(n+1)-A103609(n+1)`
-/

namespace A079977.P10136020905644720897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 (n + 1) - A103609 (n + 1)

end

end A079977.P10136020905644720897

namespace A079977

/-- `A053602(n+1)-A103609(n+1)` -/
def P10136020905644720897.Spec : Prop :=
  ∀ n, P10136020905644720897.a n = A079977 n

end A079977

/-! ## A079977.P16927696624769423767

`A059841(n)*A123231(n+1)`
-/

namespace A079977.P16927696624769423767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n * A123231 (n + 1)

end

end A079977.P16927696624769423767

namespace A079977

/-- `A059841(n)*A123231(n+1)` -/
def P16927696624769423767.Spec : Prop :=
  ∀ n, P16927696624769423767.a n = A079977 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16927696624769423767.correct : P16927696624769423767.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079977] [A079977.P16927696624769423767.a, A079977.P5176003512458126171.a] [A059841, A059841.P7264174615531153985.a, A123231, A123231.P9037956020649098209.a]

end A079977

/-! ## A079977.P4691932522256760568

`A059841(n)*A163227(n+1)`
-/

namespace A079977.P4691932522256760568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n * A163227 (n + 1)

end

end A079977.P4691932522256760568

namespace A079977

/-- `A059841(n)*A163227(n+1)` -/
def P4691932522256760568.Spec : Prop :=
  ∀ n, P4691932522256760568.a n = A079977 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4691932522256760568.correct : P4691932522256760568.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A079977] [A079977.P4691932522256760568.a, A079977.P5176003512458126171.a] [A059841, A059841.P7264174615531153985.a, A163227, A163227.P1385844630762421150.a]

end A079977

/-! ## A079977.P3313934314154196393

`lcm(A056594(n), A123231(n+1))`
-/

namespace A079977.P3313934314154196393
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A056594 n) (A123231 (n + 1))

end

end A079977.P3313934314154196393

namespace A079977

/-- `lcm(A056594(n), A123231(n+1))` -/
def P3313934314154196393.Spec : Prop :=
  ∀ n, (P3313934314154196393.a n : ℤ) = A079977 n

end A079977

/-!
# A079978: Characteristic function of multiples of three.

The programs for A079978, the canonical program `A079978.P10382542118278163374` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079978 has offset 0).

The definition of A079978 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079978.P10382542118278163374

`a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079978

/-- `a(n-3)` -/
def P10382542118278163374.Spec : Prop :=
  ∀ n, (P10382542118278163374.a n : ℤ) = A079978 n

theorem P10382542118278163374.correct : P10382542118278163374.Spec := by
  intro n
  simp only [A079978]

end A079978

/-!
# A079979: Characteristic function of multiples of six.

The programs for A079979, the canonical program `A079979.P15116196827675478457` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079979 has offset 0).

The definition of A079979 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079979.P15116196827675478457

`a(n-6)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0, a(4)=0, a(5)=0`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079979

/-- `a(n-6)` -/
def P15116196827675478457.Spec : Prop :=
  ∀ n, (P15116196827675478457.a n : ℤ) = A079979 n

theorem P15116196827675478457.correct : P15116196827675478457.Spec := by
  intro n
  simp only [A079979]

end A079979

/-!
# A079980: Number of permutations of length 2n satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..2n, with k=3, r=3, I={-2,0,1,2}. There is no one such permutation of length 2n+1.

The programs for A079980, the canonical program `A079980.P13220173517186216752` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079980 has offset 0).

The definition of A079980 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079980.P13220173517186216752

`ogf((1-2x^3+x^6)/(1-x^2-4x^3-2x^4-2x^5+2x^6-x^7-x^9))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079980

/-- `ogf((1-2x^3+x^6)/(1-x^2-4x^3-2x^4-2x^5+2x^6-x^7-x^9))` -/
def P13220173517186216752.Spec : Prop :=
  ∀ n, P13220173517186216752.a n = A079980 n

theorem P13220173517186216752.correct : P13220173517186216752.Spec := by
  intro n
  simp only [A079980]

end A079980

/-! ## A079980.P14423190337426351793

`A079981(2*n)`
-/

namespace A079980.P14423190337426351793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079981 (2 * n)

end

end A079980.P14423190337426351793

namespace A079980

/-- `A079981(2*n)` -/
def P14423190337426351793.Spec : Prop :=
  ∀ n, P14423190337426351793.a n = A079980 n

end A079980

/-! ## A079980.P7549614995282751113

`A000930(n)*A182097(n)`
-/

namespace A079980.P7549614995282751113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000930 n * A182097 n

end

end A079980.P7549614995282751113

namespace A079980

/-- `A000930(n)*A182097(n)` -/
def P7549614995282751113.Spec : Prop :=
  ∀ n, P7549614995282751113.a n = A079980 n

end A079980

/-! ## A079980.P16380681640930991932

`abs(A199804(n))*A182097(n)`
-/

namespace A079980.P16380681640930991932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A199804 n| * A182097 n

end

end A079980.P16380681640930991932

namespace A079980

/-- `abs(A199804(n))*A182097(n)` -/
def P16380681640930991932.Spec : Prop :=
  ∀ n, P16380681640930991932.a n = A079980 n

end A079980

/-! ## A079980.P3233462212179099727

`∑[A078027(n)]*A000930(n)`
-/

namespace A079980.P3233462212179099727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078027 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000930 n

end

end A079980.P3233462212179099727

namespace A079980

/-- `∑[A078027(n)]*A000930(n)` -/
def P3233462212179099727.Spec : Prop :=
  ∀ n, P3233462212179099727.a n = A079980 n

end A079980

/-! ## A079980.P17399601587967520634

`Δ[A023434(n)]*A000930(n)`
-/

namespace A079980.P17399601587967520634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023434 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000930 n

end

end A079980.P17399601587967520634

namespace A079980

/-- `Δ[A023434(n)]*A000930(n)` -/
def P17399601587967520634.Spec : Prop :=
  ∀ n, P17399601587967520634.a n = A079980 n

end A079980

/-! ## A079980.P15480684475936511502

`(A052954(n)-1)*A000930(n)`
-/

namespace A079980.P15480684475936511502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A052954 n - 1) * A000930 n

end

end A079980.P15480684475936511502

namespace A079980

/-- `(A052954(n)-1)*A000930(n)` -/
def P15480684475936511502.Spec : Prop :=
  ∀ n, P15480684475936511502.a n = A079980 n

end A079980

/-! ## A079980.P14986889428893447493

`A000930(n)*A000931(n+3)`
-/

namespace A079980.P14986889428893447493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000930 n * A000931 (n + 3)

end

end A079980.P14986889428893447493

namespace A079980

/-- `A000930(n)*A000931(n+3)` -/
def P14986889428893447493.Spec : Prop :=
  ∀ n, P14986889428893447493.a n = A079980 n

end A079980

/-! ## A079980.P10970161027153228729

`A000930(n)*A078027(n+5)`
-/

namespace A079980.P10970161027153228729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000930 n * A078027 (n + 5)

end

end A079980.P10970161027153228729

namespace A079980

/-- `A000930(n)*A078027(n+5)` -/
def P10970161027153228729.Spec : Prop :=
  ∀ n, P10970161027153228729.a n = A079980 n

end A079980

/-! ## A079980.P13224328976945519722

`(A023434(n+1)-A023434(n))*A000930(n)`
-/

namespace A079980.P13224328976945519722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A023434 (n + 1) - A023434 n) * A000930 n

end

end A079980.P13224328976945519722

namespace A079980

/-- `(A023434(n+1)-A023434(n))*A000930(n)` -/
def P13224328976945519722.Spec : Prop :=
  ∀ n, P13224328976945519722.a n = A079980 n

end A079980

/-!
# A079981: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=3, r=3, I={-2,0,1,2}.

The programs for A079981, the canonical program `A079981.P8037523521985273605` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079981 has offset 0).

The definition of A079981 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 700 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A079981.P8037523521985273605

`A079980(A057979(1+n))`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A079981

/-- `A079980(A057979(1+n))` -/
def P8037523521985273605.Spec : Prop :=
  ∀ n, P8037523521985273605.a n = A079981 n

theorem P8037523521985273605.correct : P8037523521985273605.Spec := by
  intro n
  simp only [A079981]

end A079981

/-!
# A079983: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=3, r=3, I={-2,1,2}.

The programs for A079983, there is no canonical definition to state claims against.
-/

/-! ## A079983.P11392700990580071252

`A259899(abs(3-A000682(n+1)))`
-/

namespace A079983.P11392700990580071252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259899 |3 - A000682 (n + 1)|.toNat

end

end A079983.P11392700990580071252

/-! ## A079983.P2909551714613375934

`A356841(a(n-1)+n)-A049419(n+1)` with `a(0)=1, a(1)=1`
-/

namespace A079983.P2909551714613375934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A356841 (a (n - 1) + (n : ℤ)).toNat - A049419 (n + 1)

end

end A079983.P2909551714613375934

/-! ## A079983.P6033899755707461433

`A000196(A122367(n))-A230980(n)`
-/

namespace A079983.P6033899755707461433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A122367 n).toNat - A230980 n

end

end A079983.P6033899755707461433

/-! ## A079983.P13206276142218574171

`A000194(A271896(n))-A230980(n)`
-/

namespace A079983.P13206276142218574171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A271896 n).toNat - A230980 n

end

end A079983.P13206276142218574171

/-! ## A079983.P10869454926190852546

`A273190(A399662(n))`
-/

namespace A079983.P10869454926190852546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273190 (A399662 n).toNat

end

end A079983.P10869454926190852546

/-!
# A079984: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=3, r=3, I={-1,1,2}.

The programs for A079984, there is no canonical definition to state claims against.
-/

/-! ## A079984.P14410318023090599138

`A010846(∏[A327718(n)])`
-/

namespace A079984.P14410318023090599138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327718 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010846 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A079984.P14410318023090599138

/-! ## A079984.P16521138730015667016

`A109401(2*(A076968(n+1)-n))`
-/

namespace A079984.P16521138730015667016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109401 (2 * (A076968 (n + 1) - (n : ℤ))).toNat

end

end A079984.P16521138730015667016

/-! ## A079984.P1773231375366810121

`A115871(A144700(n))-A000607(A212365(n))`
-/

namespace A079984.P1773231375366810121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115871 (A144700 n).toNat - A000607 (A212365 n).toNat

end

end A079984.P1773231375366810121

/-!
# A079985: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=3, r=3, I={-1,0,1}.

The programs for A079985, the canonical program `A079985.P5814816791906511383` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079985 has offset 0).

The definition of A079985 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079985.P5814816791906511383

`ogf((1-x-x^2+x^3-2x^4-x^5-x^6+x^7+x^8)/(1-x-x^2+x^3-3x^4-2x^5-2x^6+6x^7+2x^8-2x^9+3x^10+x^11+x^12-x^13-x^14))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079985

/-- `ogf((1-x-x^2+x^3-2x^4-x^5-x^6+x^7+x^8)/(1-x-x^2+x^3-3x^4-2x^5-2x^6+6x^7+2x^8-2x^9+3x^10+x^11+x^12-x^13-x^14))` -/
def P5814816791906511383.Spec : Prop :=
  ∀ n, P5814816791906511383.a n = A079985 n

theorem P5814816791906511383.correct : P5814816791906511383.Spec := by
  intro n
  simp only [A079985]

end A079985

/-!
# A079986: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=3, r=3, I={-2,0,2}.

The programs for A079986, the canonical program `A079986.P14088755236618029727` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079986 has offset 0).

The definition of A079986 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079986.P14088755236618029727

`ogf((1-x^2-x^4-x^6)/(1-2x^2-3x^4-6x^6+x^8+x^12))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079986

/-- `ogf((1-x^2-x^4-x^6)/(1-2x^2-3x^4-6x^6+x^8+x^12))` -/
def P14088755236618029727.Spec : Prop :=
  ∀ n, P14088755236618029727.a n = A079986 n

theorem P14088755236618029727.correct : P14088755236618029727.Spec := by
  intro n
  simp only [A079986]

end A079986

/-! ## A079986.P17315729591086980002

`Δ[A008937(ceil(n/2))]²`
-/

namespace A079986.P17315729591086980002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008937 ⌈(n : ℚ) / 2⌉.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A079986.P17315729591086980002

namespace A079986

/-- `Δ[A008937(ceil(n/2))]²` -/
def P17315729591086980002.Spec : Prop :=
  ∀ n, P17315729591086980002.a n = A079986 n

end A079986

/-! ## A079986.P12237359799019832020

`Δ[A107239(1+ceil(n/2))]`
-/

namespace A079986.P12237359799019832020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107239 (1 + ⌈(n : ℚ) / 2⌉).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A079986.P12237359799019832020

namespace A079986

/-- `Δ[A107239(1+ceil(n/2))]` -/
def P12237359799019832020.Spec : Prop :=
  ∀ n, P12237359799019832020.a n = A079986 n

end A079986

/-! ## A079986.P944264437975085133

`((n+1)%2*A213816(n+1))²`
-/

namespace A079986.P944264437975085133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((((n + 1) % 2 : ℕ) : ℤ) * A213816 (n + 1)) ^ 2

end

end A079986.P944264437975085133

namespace A079986

/-- `((n+1)%2*A213816(n+1))²` -/
def P944264437975085133.Spec : Prop :=
  ∀ n, P944264437975085133.a n = A079986 n

end A079986

/-! ## A079986.P11024920955641676526

`A085697(A133622(n+2))`
-/

namespace A079986.P11024920955641676526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085697 (A133622 (n + 2)).toNat

end

end A079986.P11024920955641676526

namespace A079986

/-- `A085697(A133622(n+2))` -/
def P11024920955641676526.Spec : Prop :=
  ∀ n, P11024920955641676526.a n = A079986 n

end A079986

/-! ## A079986.P4898538738014620351

`A000073(A027656(n)+1)²`
-/

namespace A079986.P4898538738014620351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 (A027656 n + 1).toNat ^ 2

end

end A079986.P4898538738014620351

namespace A079986

/-- `A000073(A027656(n)+1)²` -/
def P4898538738014620351.Spec : Prop :=
  ∀ n, P4898538738014620351.a n = A079986 n

end A079986

/-! ## A079986.P5673127725713272035

`A000073(A057979(n+5))²`
-/

namespace A079986.P5673127725713272035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 (A057979 (n + 5)).toNat ^ 2

end

end A079986.P5673127725713272035

namespace A079986

/-- `A000073(A057979(n+5))²` -/
def P5673127725713272035.Spec : Prop :=
  ∀ n, P5673127725713272035.a n = A079986 n

end A079986

/-! ## A079986.P7287280053205502740

`A000073(∑[A001057(n+3)])²`
-/

namespace A079986.P7287280053205502740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 (∑ j ∈ Finset.range (n + 1), f1 j).toNat ^ 2

end

end A079986.P7287280053205502740

namespace A079986

/-- `A000073(∑[A001057(n+3)])²` -/
def P7287280053205502740.Spec : Prop :=
  ∀ n, P7287280053205502740.a n = A079986 n

end A079986

/-! ## A079986.P16110330630834100385

`A000073(A027656(n)+1)^A020639(n+2)`
-/

namespace A079986.P16110330630834100385
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000073 (A027656 n + 1).toNat : ℚ) ^ (A020639 (n + 2) : ℤ)

end

end A079986.P16110330630834100385

namespace A079986

/-- `A000073(A027656(n)+1)^A020639(n+2)` -/
def P16110330630834100385.Spec : Prop :=
  ∀ n, P16110330630834100385.a n = (A079986 n : ℚ)

end A079986

/-!
# A079989: Number of permutations satisfying -k <= p(i) - i <= r and p(i) - i not in I, i=1..n, with k=3, r=3, I={1,2}.

The programs for A079989, there is no canonical definition to state claims against.
-/

/-! ## A079989.P740662379492223104

`A161957(A098482(n))`
-/

namespace A079989.P740662379492223104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161957 (A098482 n).toNat

end

end A079989.P740662379492223104

/-! ## A079989.P2084057864601684527

`A175679(A068032(n+1))`
-/

namespace A079989.P2084057864601684527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175679 (A068032 (n + 1)).toNat

end

end A079989.P2084057864601684527

/-! ## A079989.P4966668783775195181

`A151991(A293411(n)-n)`
-/

namespace A079989.P4966668783775195181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151991 (A293411 n - (n : ℤ)).toNat

end

end A079989.P4966668783775195181

/-! ## A079989.P12652656125366225158

`A316355(abs(A003101(n)-(n+1)-n))`
-/

namespace A079989.P12652656125366225158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316355 |A003101 n - (n + 1 : ℤ) - (n : ℤ)|.toNat

end

end A079989.P12652656125366225158

/-!
# A079991: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=3, r=3, I={-1,1}.

The programs for A079991, the canonical program `A079991.P4007756756374511188` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079991 has offset 0).

The definition of A079991 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079991.P4007756756374511188

`ogf((1-x-x^2-2x^4-x^6+x^7+x^8)/(1-2x-3x^4-x^6+8x^7+x^8+3x^10-2x^13-x^14))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079991

/-- `ogf((1-x-x^2-2x^4-x^6+x^7+x^8)/(1-2x-3x^4-x^6+8x^7+x^8+3x^10-2x^13-x^14))` -/
def P4007756756374511188.Spec : Prop :=
  ∀ n, P4007756756374511188.a n = A079991 n

theorem P4007756756374511188.correct : P4007756756374511188.Spec := by
  intro n
  simp only [A079991]

end A079991

/-! ## A079991.P18153286498711605765

`A345917(A365243(n))+A136444(n)`
-/

namespace A079991.P18153286498711605765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345917 (A365243 n).toNat + A136444 n

end

end A079991.P18153286498711605765

namespace A079991

/-- `A345917(A365243(n))+A136444(n)` -/
def P18153286498711605765.Spec : Prop :=
  ∀ n, P18153286498711605765.a n = A079991 n

end A079991

/-! ## A079991.P1893244694386535425

`A011782(n)-A336469(A047154(n+2))`
-/

namespace A079991.P1893244694386535425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n - A336469 (A047154 (n + 2)).toNat

end

end A079991.P1893244694386535425

namespace A079991

/-- `A011782(n)-A336469(A047154(n+2))` -/
def P1893244694386535425.Spec : Prop :=
  ∀ n, P1893244694386535425.a n = A079991 n

end A079991

/-!
# A079992: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=3, r=3, I={-2,2}.

The programs for A079992, the canonical program `A079992.P16376316967943159121` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079992 has offset 0).

The definition of A079992 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079992.P16376316967943159121

`ogf((1-2x^2-x^3+x^5+x^8)/(1-x-3x^2+x^3-x^4-x^5-3x^6+5x^7+9x^8-x^9-x^10-x^11+x^12-x^13-x^14))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079992

/-- `ogf((1-2x^2-x^3+x^5+x^8)/(1-x-3x^2+x^3-x^4-x^5-3x^6+5x^7+9x^8-x^9-x^10-x^11+x^12-x^13-x^14))` -/
def P16376316967943159121.Spec : Prop :=
  ∀ n, P16376316967943159121.a n = A079992 n

theorem P16376316967943159121.correct : P16376316967943159121.Spec := by
  intro n
  simp only [A079992]

end A079992

/-!
# A079995: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=3, r=3, I={2}.

The programs for A079995, there is no canonical definition to state claims against.
-/

/-! ## A079995.P12019826654891231198

`A289831(A325668(2*n+1)+n)`
-/

namespace A079995.P12019826654891231198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289831 (A325668 (2 * n + 1) + (n : ℤ)).toNat

end

end A079995.P12019826654891231198

/-! ## A079995.P2367700200520771730

`A237883(a(n-1)+3)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4`
-/

namespace A079995.P2367700200520771730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 4] fun n a =>
  A237883 (a (n - 1) + 3).toNat

end

end A079995.P2367700200520771730

/-! ## A079995.P16129539352138757844

`A134003(A239075(n))`
-/

namespace A079995.P16129539352138757844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134003 (A239075 n).toNat

end

end A079995.P16129539352138757844

/-!
# A079996: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=3, r=3, I={1}.

The programs for A079996, there is no canonical definition to state claims against.
-/

/-! ## A079996.P1580130916076316041

`A051742(∑[A026558(n)]+1)-n`
-/

namespace A079996.P1580130916076316041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026558 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051742 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat - (n : ℤ)

end

end A079996.P1580130916076316041

/-! ## A079996.P4736413593318162873

`abs(A002473(n+1)-A090168(A126874(n+5)))`
-/

namespace A079996.P4736413593318162873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A002473 (n + 1) - A090168 (A126874 (n + 5)).toNat|

end

end A079996.P4736413593318162873

/-!
# A079997: Number of permutations satisfying -k<=p(i)-i<=r and p(i)-i not in I, i=1..n, with k=3, r=3, I={0}.

The programs for A079997, the canonical program `A079997.P3085367601685844792` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079997 has offset 0).

The definition of A079997 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079997.P3085367601685844792

`ogf((1-x-2x^2+x^3-2x^4-x^5+x^7+x^8)/(1-x-3x^2-6x^4-10x^5+12x^7+10x^8+2x^9+x^12-x^13-x^14))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079997

/-- `ogf((1-x-2x^2+x^3-2x^4-x^5+x^7+x^8)/(1-x-3x^2-6x^4-10x^5+12x^7+10x^8+2x^9+x^12-x^13-x^14))` -/
def P3085367601685844792.Spec : Prop :=
  ∀ n, P3085367601685844792.a n = A079997 n

theorem P3085367601685844792.correct : P3085367601685844792.Spec := by
  intro n
  simp only [A079997]

end A079997

/-! ## A079997.P6426664148908999813

`A259776(∑[n+4]+2)`
-/

namespace A079997.P6426664148908999813
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259776 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A079997.P6426664148908999813

namespace A079997

/-- `A259776(∑[n+4]+2)` -/
def P6426664148908999813.Spec : Prop :=
  ∀ n, P6426664148908999813.a n = A079997 n

end A079997

/-! ## A079997.P13468582206269990112

`A188966(A152947(n+1)+A000007(n))`
-/

namespace A079997.P13468582206269990112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188966 (A152947 (n + 1) + A000007 n).toNat

end

end A079997.P13468582206269990112

namespace A079997

/-- `A188966(A152947(n+1)+A000007(n))` -/
def P13468582206269990112.Spec : Prop :=
  ∀ n, P13468582206269990112.a n = A079997 n

end A079997

/-!
# A079998: The characteristic function of the multiples of five.

The programs for A079998, the canonical program `A079998.P5984370107414098605` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079998 has offset 0).

The definition of A079998 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079998.P5984370107414098605

`a(n-5)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0, a(4)=0`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079998

/-- `a(n-5)` -/
def P5984370107414098605.Spec : Prop :=
  ∀ n, (P5984370107414098605.a n : ℤ) = A079998 n

theorem P5984370107414098605.correct : P5984370107414098605.Spec := by
  intro n
  simp only [A079998]

end A079998

/-!
# A079999: Number of permutations (p(1),p(2),...,p(n)) of (1,2,...,n) such that p(i)-i is in {-2,-1,3} for all i=1,...,n.

The programs for A079999, the canonical program `A079999.P16946339001785581743` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A079999 has offset 0).

The definition of A079999 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A079999.P16946339001785581743

`a(n-3)+a(n-4)+2*a(n-5)+a(n-6)-a(n-8)-a(n-10)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0, a(4)=1, a(5)=1, a(6)=1, a(7)=1, a(8)=1, a(9)=4`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A079999

/-- `a(n-3)+a(n-4)+2*a(n-5)+a(n-6)-a(n-8)-a(n-10)` -/
def P16946339001785581743.Spec : Prop :=
  ∀ n, P16946339001785581743.a n = A079999 n

theorem P16946339001785581743.correct : P16946339001785581743.Spec := by
  intro n
  simp only [A079999]

end A079999

/-! ## A079999.P15705602149857157745

`ogf((1-x^3-x^5)/(1-x^3-x^4-2x^5-x^6+x^8+x^10))`
-/

namespace A079999.P15705602149857157745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, -1, 0, -1] [1, 0, 0, -1, -1, -2, -1, 0, 1, 0, 1] n

end

end A079999.P15705602149857157745

namespace A079999

/-- `ogf((1-x^3-x^5)/(1-x^3-x^4-2x^5-x^6+x^8+x^10))` -/
def P15705602149857157745.Spec : Prop :=
  ∀ n, P15705602149857157745.a n = A079999 n

/-- Found by the tactic `generating_function`. -/
theorem P15705602149857157745.correct : P15705602149857157745.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A079999, Nat.add_sub_cancel, A079999.P15705602149857157745.a, A079999.P16946339001785581743.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A079999

