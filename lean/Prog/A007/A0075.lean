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
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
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
import Seq.B000.C052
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
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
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
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B008.C000
import Seq.B009.C000
import Seq.B010.C000
import Seq.B011.C000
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A007500: Primes whose reversal in base 10 is also prime (called "palindromic primes" by David Wells, although that name usually refers to A002385). Also called reversible primes.

The programs for A007500, there is no canonical definition to state claims against.
-/

/-! ## A007500.P3093736710376735449

`A095180(A388056(1+n))`
-/

namespace A007500.P3093736710376735449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095180 (A388056 (1 + n)).toNat

end

end A007500.P3093736710376735449

/-! ## A007500.P12121191220162064708

`∪[A002385(n+1), A006567(n+1)]`
-/

namespace A007500.P12121191220162064708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002385 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006567 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A007500.P12121191220162064708

/-! ## A007500.P3140350090206261327

`p?[A085869(n+1)]`
-/

namespace A007500.P3140350090206261327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085869 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A007500.P3140350090206261327

/-! ## A007500.P15124108692372741758

`∩[A000040(n+1), A085869(n+1)]`
-/

namespace A007500.P15124108692372741758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085869 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007500.P15124108692372741758

/-! ## A007500.P14056380290557811723

`p?[A095179(n+1)]`
-/

namespace A007500.P14056380290557811723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095179 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A007500.P14056380290557811723

/-! ## A007500.P4667533084154747204

`record[A006530(A085869(n+2))]`
-/

namespace A007500.P4667533084154747204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A085869 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A007500.P4667533084154747204

/-! ## A007500.P9925921420020550583

`filter[A085869(n+1), A010051(#)]`
-/

namespace A007500.P9925921420020550583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085869 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A007500.P9925921420020550583

/-! ## A007500.P10364077713014258434

`filter[A095179(n+1), A010051(#)]`
-/

namespace A007500.P10364077713014258434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095179 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A007500.P10364077713014258434

/-! ## A007500.P13677975119116243268

`∩[A000040(n+1), A095179(n+1)]`
-/

namespace A007500.P13677975119116243268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095179 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007500.P13677975119116243268

/-! ## A007500.P6087321977529990845

`∩[A008578(n+1), A095179(n+1)]`
-/

namespace A007500.P6087321977529990845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095179 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007500.P6087321977529990845

/-! ## A007500.P14122688796511407903

`∩[A033946(n+1), A095179(n+1)]`
-/

namespace A007500.P14122688796511407903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095179 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007500.P14122688796511407903

/-! ## A007500.P16004108432690559578

`∩[A046022(n+1), A095179(n+1)]`
-/

namespace A007500.P16004108432690559578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095179 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007500.P16004108432690559578

/-! ## A007500.P8607205292210674094

`∩[A051948(n+1), A095179(n+1)]`
-/

namespace A007500.P8607205292210674094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095179 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007500.P8607205292210674094

/-! ## A007500.P12631616731494474004

`∩[A053813(n+1), A095179(n+1)]`
-/

namespace A007500.P12631616731494474004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095179 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007500.P12631616731494474004

/-! ## A007500.P4697197155724659968

`∩[A062972(n+1), A095179(n+1)]`
-/

namespace A007500.P4697197155724659968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062972 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095179 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007500.P4697197155724659968

/-! ## A007500.P9391270569921381609

`∩[A066050(n+1), A095179(n+1)]`
-/

namespace A007500.P9391270569921381609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066050 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095179 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007500.P9391270569921381609

/-! ## A007500.P3770450213484199902

`∩[A067126(n+1), A095179(n+1)]`
-/

namespace A007500.P3770450213484199902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095179 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007500.P3770450213484199902

/-! ## A007500.P9890993830562284342

`∩[A085869(n+1), A095179(n+1)]`
-/

namespace A007500.P9890993830562284342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085869 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095179 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007500.P9890993830562284342

/-! ## A007500.P2385254950449378553

`∩[A095179(n+1), A116974(n+1)]`
-/

namespace A007500.P2385254950449378553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007500.P2385254950449378553

/-! ## A007500.P17719044675369959651

`∩[A095179(n+1), A158611(n+1)]`
-/

namespace A007500.P17719044675369959651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007500.P17719044675369959651

/-!
# A007501: a(0) = 2; for n >= 0, a(n+1) = a(n)*(a(n)+1)/2.

The programs for A007501, the canonical program `A007501.P14834799772468796310` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007501 has offset 0).

The definition of A007501 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A007501.P16977992665847638052

`a(n-1)*(1+a(n-1))/2` with `a(0)=2`
-/

namespace A007501.P16977992665847638052
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) * (1 + a (n - 1)) / 2

end

end A007501.P16977992665847638052

namespace A007501

/-- `a(n-1)*(1+a(n-1))/2` -/
def P16977992665847638052.Spec : Prop :=
  ∀ n, P16977992665847638052.a n = (A007501 n : ℚ)

end A007501

/-! ## A007501.P14834799772468796310

`A006893(n+1)+1`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A007501

/-- `A006893(n+1)+1` -/
def P14834799772468796310.Spec : Prop :=
  ∀ n, P14834799772468796310.a n = A007501 n

theorem P14834799772468796310.correct : P14834799772468796310.Spec := by
  intro n
  simp only [A007501]

end A007501

/-! ## A007501.P6388365364530762779

`A145272(n)+a(n-1)` with `a(0)=2`
-/

namespace A007501.P6388365364530762779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A145272 n + a (n - 1)

end

end A007501.P6388365364530762779

namespace A007501

/-- `A145272(n)+a(n-1)` -/
def P6388365364530762779.Spec : Prop :=
  ∀ n, P6388365364530762779.a n = A007501 n

end A007501

/-! ## A007501.P14367375651751290017

`record[C(1+T(n-1,k), 2)]` with `a(0)=2`
-/

namespace A007501.P14367375651751290017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  Nat.choose (1 + SequenceMachineLib.triUp f1 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A007501.P14367375651751290017

namespace A007501

/-- `record[C(1+T(n-1,k), 2)]` -/
def P14367375651751290017.Spec : Prop :=
  ∀ n, (P14367375651751290017.a n : ℤ) = A007501 n

end A007501

/-! ## A007501.P2990896583068971527

`record[C(1+T(n-1,k-1), 2)]` with `a(0)=2`
-/

namespace A007501.P2990896583068971527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  Nat.choose (1 + SequenceMachineLib.triUpLeft f1 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A007501.P2990896583068971527

namespace A007501

/-- `record[C(1+T(n-1,k-1), 2)]` -/
def P2990896583068971527.Spec : Prop :=
  ∀ n, (P2990896583068971527.a n : ℤ) = A007501 n

end A007501

/-!
# A007502: Les Marvin sequence: a(n) = F(n) + (n-1)*F(n-1), F() = Fibonacci numbers.

The programs for A007502, the canonical program `A007502.P10849111920373228728` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007502 has offset 1).

The definition of A007502 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(n+1)+n*A000045(n)` (program `A007502.P10849111920373228728`, by `A007502.P10849111920373228728.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A007502.P15264036136577111

`ogf((1-x^2+x^3)/(1-2x-x^2+2x^3+x^4))`
-/

namespace A007502.P15264036136577111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1, 1] [1, -2, -1, 2, 1] n

end

end A007502.P15264036136577111

namespace A007502

/-- `ogf((1-x^2+x^3)/(1-2x-x^2+2x^3+x^4))` -/
def P15264036136577111.Spec : Prop :=
  ∀ n, P15264036136577111.a n = A007502 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15264036136577111.correct : P15264036136577111.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007502] [A007502.P15264036136577111.a, A007502.P10849111920373228728.a] [A000045, A000045.P11838749114346432762.a]

end A007502

/-! ## A007502.P10849111920373228728

`A000045(n+1)+n*A000045(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A007502

/-- `A000045(n+1)+n*A000045(n)` -/
def P10849111920373228728.Spec : Prop :=
  ∀ n, P10849111920373228728.a n = A007502 (n + 1)

theorem P10849111920373228728.correct : P10849111920373228728.Spec := by
  intro n
  simp only [A007502, Nat.add_sub_cancel]

end A007502

/-! ## A007502.P4288765862239000825

`2*a(n-1)+a(n-2)-2*a(n-3)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=9`
-/

namespace A007502.P4288765862239000825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4, 9] fun n a =>
  2 * a (n - 1) + a (n - 2) - 2 * a (n - 3) - a (n - 4)

end

end A007502.P4288765862239000825

namespace A007502

/-- `2*a(n-1)+a(n-2)-2*a(n-3)-a(n-4)` -/
def P4288765862239000825.Spec : Prop :=
  ∀ n, P4288765862239000825.a n = A007502 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4288765862239000825.correct : P4288765862239000825.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007502] [A007502.P4288765862239000825.a, A007502.P10849111920373228728.a] [A000045, A000045.P11838749114346432762.a]

end A007502

/-! ## A007502.P11903812049211842215

`Δ[A000032(n)]+a(n-2)+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A007502.P11903812049211842215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  f1 (n + 1) - f1 n + (a (n - 2) + a (n - 1))

end

end A007502.P11903812049211842215

namespace A007502

/-- `Δ[A000032(n)]+a(n-2)+a(n-1)` -/
def P11903812049211842215.Spec : Prop :=
  ∀ n, P11903812049211842215.a n = A007502 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P11903812049211842215.correct : P11903812049211842215.Spec := by
  sequence_tactic Tactics.window7_closers_references [A007502] [A007502.P11903812049211842215.f1, A007502.P11903812049211842215.a, A007502.P10849111920373228728.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A007502

/-! ## A007502.P16821575690617704694

`a(n-1)+A000032(n-1)+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A007502.P16821575690617704694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) + (A000032 (n - 1) + a (n - 2))

end

end A007502.P16821575690617704694

namespace A007502

/-- `a(n-1)+A000032(n-1)+a(n-2)` -/
def P16821575690617704694.Spec : Prop :=
  ∀ n, P16821575690617704694.a n = A007502 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16821575690617704694.correct : P16821575690617704694.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007502] [A007502.P16821575690617704694.a, A007502.P10849111920373228728.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A007502

/-! ## A007502.P12118282108976060307

`A055244(n)+A010049(n)`
-/

namespace A007502.P12118282108976060307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055244 n + A010049 n

end

end A007502.P12118282108976060307

namespace A007502

/-- `A055244(n)+A010049(n)` -/
def P12118282108976060307.Spec : Prop :=
  ∀ n, P12118282108976060307.a n = A007502 (n + 1)

end A007502

/-! ## A007502.P6529149668995731861

`A190062(n)+A001595(n)`
-/

namespace A007502.P6529149668995731861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190062 n + A001595 n

end

end A007502.P6529149668995731861

namespace A007502

/-- `A190062(n)+A001595(n)` -/
def P6529149668995731861.Spec : Prop :=
  ∀ n, P6529149668995731861.a n = A007502 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6529149668995731861.correct : P6529149668995731861.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007502] [A007502.P6529149668995731861.a, A007502.P10849111920373228728.a] [A000045, A000045.P11838749114346432762.a, A001595, A001595.P7415644279485961533.a, A190062, A190062.P16595495950276087387.a, A000071, A000071.P17543778731970887199.a, A045925, A045925.P2609971174242523106.a]

end A007502

/-! ## A007502.P5493203802893407193

`A212804(n)+A099920(n)`
-/

namespace A007502.P5493203802893407193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n + A099920 n

end

end A007502.P5493203802893407193

namespace A007502

/-- `A212804(n)+A099920(n)` -/
def P5493203802893407193.Spec : Prop :=
  ∀ n, P5493203802893407193.a n = A007502 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5493203802893407193.correct : P5493203802893407193.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007502] [A007502.P5493203802893407193.a, A007502.P10849111920373228728.a] [A000045, A000045.P11838749114346432762.a, A099920, A099920.P14828643535484264746.a, A212804, A212804.P11720252403142705008.a]

end A007502

/-! ## A007502.P6939424590662418019

`A324129(n)+A074331(n)`
-/

namespace A007502.P6939424590662418019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324129 n + A074331 n

end

end A007502.P6939424590662418019

namespace A007502

/-- `A324129(n)+A074331(n)` -/
def P6939424590662418019.Spec : Prop :=
  ∀ n, P6939424590662418019.a n = A007502 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6939424590662418019.correct : P6939424590662418019.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007502] [A007502.P6939424590662418019.a, A007502.P10849111920373228728.a] [A000045, A000045.P11838749114346432762.a, A074331, A074331.P15331780069514350859.a, A324129, A324129.P6253269447407329022.a, A136376, A136376.P9344148242282904408.a]

end A007502

/-! ## A007502.P8125329168845229659

`A208354(n)+∑[A010049(n)]`
-/

namespace A007502.P8125329168845229659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010049 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208354 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007502.P8125329168845229659

namespace A007502

/-- `A208354(n)+∑[A010049(n)]` -/
def P8125329168845229659.Spec : Prop :=
  ∀ n, P8125329168845229659.a n = A007502 (n + 1)

end A007502

/-! ## A007502.P2107701418037873411

`A045925(n)+∑[A212804(n)]`
-/

namespace A007502.P2107701418037873411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045925 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007502.P2107701418037873411

namespace A007502

/-- `A045925(n)+∑[A212804(n)]` -/
def P2107701418037873411.Spec : Prop :=
  ∀ n, P2107701418037873411.a n = A007502 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2107701418037873411.correct : P2107701418037873411.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007502] [A007502.P2107701418037873411.f1, A007502.P2107701418037873411.a, A007502.P10849111920373228728.a] [A000045, A000045.P11838749114346432762.a, A045925, A045925.P2609971174242523106.a, A212804, A212804.P11720252403142705008.a]

end A007502

/-! ## A007502.P1153892885597598694

`A055244(n)+Δ[A001629(n)]`
-/

namespace A007502.P1153892885597598694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001629 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055244 n + (f1 (n + 1) - f1 n)

end

end A007502.P1153892885597598694

namespace A007502

/-- `A055244(n)+Δ[A001629(n)]` -/
def P1153892885597598694.Spec : Prop :=
  ∀ n, P1153892885597598694.a n = A007502 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1153892885597598694.correct : P1153892885597598694.Spec := by
  sequence_tactic Tactics.window7_closers_references [A007502] [A007502.P1153892885597598694.f1, A007502.P1153892885597598694.a, A007502.P10849111920373228728.a] [A000045, A000045.P11838749114346432762.a, A001629, A001629.P5625967319348901745.a, A055244, A055244.P11683237438383247767.a, A001611, A001611.P16593652898942925329.a]

end A007502

/-! ## A007502.P6986412044334883122

`A045925(n)+A000045(n+1)`
-/

namespace A007502.P6986412044334883122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045925 n + A000045 (n + 1)

end

end A007502.P6986412044334883122

namespace A007502

/-- `A045925(n)+A000045(n+1)` -/
def P6986412044334883122.Spec : Prop :=
  ∀ n, P6986412044334883122.a n = A007502 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6986412044334883122.correct : P6986412044334883122.Spec := by
  intro n
  simp only [A007502, Nat.add_sub_cancel, A007502.P6986412044334883122.a, A007502.P10849111920373228728.a, A000045, A000045.P11838749114346432762.a, A045925, A045925.P2609971174242523106.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007502

/-! ## A007502.P8575825482113054505

`A120940(n)+A066983(n+1)`
-/

namespace A007502.P8575825482113054505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120940 n + A066983 (n + 1)

end

end A007502.P8575825482113054505

namespace A007502

/-- `A120940(n)+A066983(n+1)` -/
def P8575825482113054505.Spec : Prop :=
  ∀ n, P8575825482113054505.a n = A007502 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8575825482113054505.correct : P8575825482113054505.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007502] [A007502.P8575825482113054505.a, A007502.P10849111920373228728.a] [A000045, A000045.P11838749114346432762.a, A066983, A066983.P9158293881669286122.a, A120940, A120940.P9873021802625221295.a]

end A007502

/-! ## A007502.P17564277855130322181

`A208354(n)+A001629(n+1)`
-/

namespace A007502.P17564277855130322181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208354 n + A001629 (n + 1)

end

end A007502.P17564277855130322181

namespace A007502

/-- `A208354(n)+A001629(n+1)` -/
def P17564277855130322181.Spec : Prop :=
  ∀ n, P17564277855130322181.a n = A007502 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17564277855130322181.correct : P17564277855130322181.Spec := by
  sequence_tactic Tactics.window7_closers_references [A007502] [A007502.P17564277855130322181.a, A007502.P10849111920373228728.a] [A000045, A000045.P11838749114346432762.a, A001629, A001629.P5625967319348901745.a, A208354, A208354.P5959759392319825009.a]

end A007502

/-! ## A007502.P13391429637513424393

`A264147(n+1)+A000032(n)`
-/

namespace A007502.P13391429637513424393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264147 (n + 1) + A000032 n

end

end A007502.P13391429637513424393

namespace A007502

/-- `A264147(n+1)+A000032(n)` -/
def P13391429637513424393.Spec : Prop :=
  ∀ n, P13391429637513424393.a n = A007502 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13391429637513424393.correct : P13391429637513424393.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007502] [A007502.P13391429637513424393.a, A007502.P10849111920373228728.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A264147, A264147.P9936490276008260745.a]

end A007502

/-! ## A007502.P4678756855479372971

`A094588(n+1)-A000045(n)`
-/

namespace A007502.P4678756855479372971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094588 (n + 1) - A000045 n

end

end A007502.P4678756855479372971

namespace A007502

/-- `A094588(n+1)-A000045(n)` -/
def P4678756855479372971.Spec : Prop :=
  ∀ n, P4678756855479372971.a n = A007502 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4678756855479372971.correct : P4678756855479372971.Spec := by
  sequence_tactic Tactics.window7_closers_references [A007502] [A007502.P4678756855479372971.a, A007502.P10849111920373228728.a] [A000045, A000045.P11838749114346432762.a, A094588, A094588.P7499974636102139960.a]

end A007502

/-! ## A007502.P16748721875815045275

`A152163(n)+A006490(n+2)`
-/

namespace A007502.P16748721875815045275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152163 n + A006490 (n + 2)

end

end A007502.P16748721875815045275

namespace A007502

/-- `A152163(n)+A006490(n+2)` -/
def P16748721875815045275.Spec : Prop :=
  ∀ n, P16748721875815045275.a n = A007502 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16748721875815045275.correct : P16748721875815045275.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007502] [A007502.P16748721875815045275.a, A007502.P10849111920373228728.a] [A000045, A000045.P11838749114346432762.a, A006490, A006490.P10224100167950449829.a, A152163, A152163.P15912959983015136417.a]

end A007502

/-! ## A007502.P11916888959744989098

`A212804(n+2)+A045925(n)`
-/

namespace A007502.P11916888959744989098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (n + 2) + A045925 n

end

end A007502.P11916888959744989098

namespace A007502

/-- `A212804(n+2)+A045925(n)` -/
def P11916888959744989098.Spec : Prop :=
  ∀ n, P11916888959744989098.a n = A007502 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11916888959744989098.correct : P11916888959744989098.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007502] [A007502.P11916888959744989098.a, A007502.P10849111920373228728.a] [A000045, A000045.P11838749114346432762.a, A045925, A045925.P2609971174242523106.a, A212804, A212804.P11720252403142705008.a]

end A007502

/-!
# A007503: Number of subgroups of dihedral group: sigma(n) + d(n).

The programs for A007503, the canonical program `A007503.P13484425310514315912` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007503 has offset 1).

The definition of A007503 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A007503.P13484425310514315912

`A000005(n+1)+A000203(n+1)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A007503

/-- `A000005(n+1)+A000203(n+1)` -/
def P13484425310514315912.Spec : Prop :=
  ∀ n, P13484425310514315912.a n = A007503 (n + 1)

theorem P13484425310514315912.correct : P13484425310514315912.Spec := by
  intro n
  simp only [A007503, Nat.add_sub_cancel]

end A007503

/-! ## A007503.P16114003381835571984

`A348219(n+1)+A386438(n+1)`
-/

namespace A007503.P16114003381835571984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348219 (n + 1) + A386438 (n + 1)

end

end A007503.P16114003381835571984

namespace A007503

/-- `A348219(n+1)+A386438(n+1)` -/
def P16114003381835571984.Spec : Prop :=
  ∀ n, P16114003381835571984.a n = A007503 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16114003381835571984.correct : P16114003381835571984.Spec := by
  intro n
  simp only [A007503, Nat.add_sub_cancel, A007503.P16114003381835571984.a, A007503.P13484425310514315912.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A348219, A348219.P15428353027639764716.a, A386438, A386438.P6678444631215707728.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A069359, A069359.P17776763206282082862.f1, A069359.P17776763206282082862.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A007503

/-! ## A007503.P9328763406512485891

`∑{d}[1+n, 1+#]`
-/

namespace A007503.P9328763406512485891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (1 + d)

end

end A007503.P9328763406512485891

namespace A007503

/-- `∑{d}[1+n, 1+#]` -/
def P9328763406512485891.Spec : Prop :=
  ∀ n, (P9328763406512485891.a n : ℤ) = A007503 (n + 1)

end A007503

/-! ## A007503.P10528652339719465888

`Δ[A257644(n)]`
-/

namespace A007503.P10528652339719465888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257644 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A007503.P10528652339719465888

namespace A007503

/-- `Δ[A257644(n)]` -/
def P10528652339719465888.Spec : Prop :=
  ∀ n, P10528652339719465888.a n = A007503 (n + 1)

end A007503

/-! ## A007503.P8844884775921348587

`A163163(n+1)+1+n`
-/

namespace A007503.P8844884775921348587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163163 (n + 1) + 1 + (n : ℤ)

end

end A007503.P8844884775921348587

namespace A007503

/-- `A163163(n+1)+1+n` -/
def P8844884775921348587.Spec : Prop :=
  ∀ n, P8844884775921348587.a n = A007503 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8844884775921348587.correct : P8844884775921348587.Spec := by
  intro n
  simp only [A007503, Nat.add_sub_cancel, A007503.P8844884775921348587.a, A007503.P13484425310514315912.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A163163, A163163.P5673829929796067677.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A007503

/-! ## A007503.P12530795018216109182

`2/(n+1)*A309731(n+1)`
-/

namespace A007503.P12530795018216109182
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (n + 1 : ℚ) * (A309731 (n + 1) : ℚ)

end

end A007503.P12530795018216109182

namespace A007503

/-- `2/(n+1)*A309731(n+1)` -/
def P12530795018216109182.Spec : Prop :=
  ∀ n, P12530795018216109182.a n = (A007503 (n + 1) : ℚ)

end A007503

/-! ## A007503.P13225467149527518005

`Δ[A160664(n)+A006218(n)]`
-/

namespace A007503.P13225467149527518005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n + A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A007503.P13225467149527518005

namespace A007503

/-- `Δ[A160664(n)+A006218(n)]` -/
def P13225467149527518005.Spec : Prop :=
  ∀ n, P13225467149527518005.a n = A007503 (n + 1)

end A007503

/-! ## A007503.P15221500287714553318

`A257644(n+1)-A257644(n)`
-/

namespace A007503.P15221500287714553318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257644 (n + 1) - A257644 n

end

end A007503.P15221500287714553318

namespace A007503

/-- `A257644(n+1)-A257644(n)` -/
def P15221500287714553318.Spec : Prop :=
  ∀ n, P15221500287714553318.a n = A007503 (n + 1)

end A007503

/-! ## A007503.P10784083029767119772

`A000203(n+1)+Δ[A006218(n)]`
-/

namespace A007503.P10784083029767119772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + (f1 (n + 1) - f1 n)

end

end A007503.P10784083029767119772

namespace A007503

/-- `A000203(n+1)+Δ[A006218(n)]` -/
def P10784083029767119772.Spec : Prop :=
  ∀ n, P10784083029767119772.a n = A007503 (n + 1)

end A007503

/-! ## A007503.P10207789511617416648

`A000203(n+1)+Δ[A054519(n)]`
-/

namespace A007503.P10207789511617416648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + (f1 (n + 1) - f1 n)

end

end A007503.P10207789511617416648

namespace A007503

/-- `A000203(n+1)+Δ[A054519(n)]` -/
def P10207789511617416648.Spec : Prop :=
  ∀ n, P10207789511617416648.a n = A007503 (n + 1)

end A007503

/-! ## A007503.P6992424946608735270

`A000005(n+1)+Δ[A160664(n)]`
-/

namespace A007503.P6992424946608735270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) + (f1 (n + 1) - f1 n)

end

end A007503.P6992424946608735270

namespace A007503

/-- `A000005(n+1)+Δ[A160664(n)]` -/
def P6992424946608735270.Spec : Prop :=
  ∀ n, P6992424946608735270.a n = A007503 (n + 1)

end A007503

/-! ## A007503.P4937276235313713238

`A062249(n+1)+A001065(n+1)`
-/

namespace A007503.P4937276235313713238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062249 (n + 1) + A001065 (n + 1)

end

end A007503.P4937276235313713238

namespace A007503

/-- `A062249(n+1)+A001065(n+1)` -/
def P4937276235313713238.Spec : Prop :=
  ∀ n, P4937276235313713238.a n = A007503 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4937276235313713238.correct : P4937276235313713238.Spec := by
  intro n
  simp only [A007503, Nat.add_sub_cancel, A007503.P4937276235313713238.a, A007503.P13484425310514315912.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a, A062249, A062249.P5473932307129171226.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A007503

/-! ## A007503.P2707934987969294124

`A061468(n+1)+A051612(n+1)`
-/

namespace A007503.P2707934987969294124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061468 (n + 1) + A051612 (n + 1)

end

end A007503.P2707934987969294124

namespace A007503

/-- `A061468(n+1)+A051612(n+1)` -/
def P2707934987969294124.Spec : Prop :=
  ∀ n, P2707934987969294124.a n = A007503 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2707934987969294124.correct : P2707934987969294124.Spec := by
  intro n
  simp only [A007503, Nat.add_sub_cancel, A007503.P2707934987969294124.a, A007503.P13484425310514315912.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A051612, A051612.P4135239823752248514.a, A061468, A061468.P5735709615131522244.a, A000010, A000010.P4673923239450215316.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A003557, A003557.P6364735403900941810.a, A051731, A051731.P11318043630102858095.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A000007, A000007.P6599383543502402472.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A007503

/-! ## A007503.P6419488314672381530

`A065608(n+1)+A062011(n+1)`
-/

namespace A007503.P6419488314672381530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065608 (n + 1) + A062011 (n + 1)

end

end A007503.P6419488314672381530

namespace A007503

/-- `A065608(n+1)+A062011(n+1)` -/
def P6419488314672381530.Spec : Prop :=
  ∀ n, P6419488314672381530.a n = A007503 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6419488314672381530.correct : P6419488314672381530.Spec := by
  intro n
  simp only [A007503, Nat.add_sub_cancel, A007503.P6419488314672381530.a, A007503.P13484425310514315912.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A062011, A062011.P17525320077853469406.a, A065608, A065608.P12445239359989980431.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A007503

/-! ## A007503.P13160675943845905002

`A079247(n+1)+A069734(n+1)`
-/

namespace A007503.P13160675943845905002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079247 (n + 1) + A069734 (n + 1)

end

end A007503.P13160675943845905002

namespace A007503

/-- `A079247(n+1)+A069734(n+1)` -/
def P13160675943845905002.Spec : Prop :=
  ∀ n, P13160675943845905002.a n = A007503 (n + 1)

end A007503

/-! ## A007503.P10691526722449004066

`A140482(n+1)+A033880(n+1)`
-/

namespace A007503.P10691526722449004066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140482 (n + 1) + A033880 (n + 1)

end

end A007503.P10691526722449004066

namespace A007503

/-- `A140482(n+1)+A033880(n+1)` -/
def P10691526722449004066.Spec : Prop :=
  ∀ n, P10691526722449004066.a n = A007503 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10691526722449004066.correct : P10691526722449004066.Spec := by
  intro n
  simp only [A007503, Nat.add_sub_cancel, A007503.P10691526722449004066.a, A007503.P13484425310514315912.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A033880, A033880.P6005875780263802708.a, A140482, A140482.P11303161972345714232.a, A001065, A001065.P4097147489331274860.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A007503

/-! ## A007503.P13065904612467910671

`A152991(n+1)+A082514(n+1)`
-/

namespace A007503.P13065904612467910671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152991 (n + 1) + A082514 (n + 1)

end

end A007503.P13065904612467910671

namespace A007503

/-- `A152991(n+1)+A082514(n+1)` -/
def P13065904612467910671.Spec : Prop :=
  ∀ n, P13065904612467910671.a n = A007503 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13065904612467910671.correct : P13065904612467910671.Spec := by
  intro n
  simp only [A007503, Nat.add_sub_cancel, A007503.P13065904612467910671.a, A007503.P13484425310514315912.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A082514, A082514.P13229630575248176506.a, A152991, A152991.P96755729766492902.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A007503

/-! ## A007503.P1623584631868752782

`A380449(n+1)+A001221(n+1)`
-/

namespace A007503.P1623584631868752782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380449 (n + 1) + A001221 (n + 1)

end

end A007503.P1623584631868752782

namespace A007503

/-- `A380449(n+1)+A001221(n+1)` -/
def P1623584631868752782.Spec : Prop :=
  ∀ n, P1623584631868752782.a n = A007503 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1623584631868752782.correct : P1623584631868752782.Spec := by
  intro n
  simp only [A007503, Nat.add_sub_cancel, A007503.P1623584631868752782.a, A007503.P13484425310514315912.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A380449, A380449.P8792025045371275510.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A033273, A033273.P18420659424697249895.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A007503

/-! ## A007503.P14847736056352986968

`A349211(n+1)+A348915(n+1)`
-/

namespace A007503.P14847736056352986968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349211 (n + 1) + A348915 (n + 1)

end

end A007503.P14847736056352986968

namespace A007503

/-- `A349211(n+1)+A348915(n+1)` -/
def P14847736056352986968.Spec : Prop :=
  ∀ n, P14847736056352986968.a n = A007503 (n + 1)

end A007503

/-! ## A007503.P119970498818049571

`A394651(n+1)+A394085(n+1)`
-/

namespace A007503.P119970498818049571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394651 (n + 1) + A394085 (n + 1)

end

end A007503.P119970498818049571

namespace A007503

/-- `A394651(n+1)+A394085(n+1)` -/
def P119970498818049571.Spec : Prop :=
  ∀ n, P119970498818049571.a n = A007503 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P119970498818049571.correct : P119970498818049571.Spec := by
  intro n
  simp only [A007503, Nat.add_sub_cancel, A007503.P119970498818049571.a, A007503.P13484425310514315912.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A394085, A394085.P10152136709517601280.a, A394651, A394651.P12518876512393771500.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A056169, A056169.P17430176249366647977.a, A063956, A063956.P10696679261973728554.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A051731, A051731.P11318043630102858095.a, A055231, A055231.P8962300905713718501.a, A063958, A063958.P11394189410281115173.a, A000007, A000007.P6599383543502402472.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A048158, A048158.P1757030368331788429.a, A071773, A071773.P10551485978970375506.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A007503

/-!
# A007504: Sum of the first n primes.

The programs for A007504, the canonical program `A007504.P14310834286015847203` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007504 has offset 0).

The definition of A007504 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A007504.anchor (n : ℕ) : A007504 n = ∑ i ∈ Finset.range n, (Nat.nth Nat.Prime i : ℤ)` in `Proof.A007.A007504`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A007504.P14310834286015847203

`A014284(n+1)-1`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A007504

/-- `A014284(n+1)-1` -/
def P14310834286015847203.Spec : Prop :=
  ∀ n, P14310834286015847203.a n = A007504 n

theorem P14310834286015847203.correct : P14310834286015847203.Spec := by
  intro n
  simp only [A007504]

end A007504

/-! ## A007504.P15658163070931978545

`∑[A182986(1+n)]`
-/

namespace A007504.P15658163070931978545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007504.P15658163070931978545

namespace A007504

/-- `∑[A182986(1+n)]` -/
def P15658163070931978545.Spec : Prop :=
  ∀ n, P15658163070931978545.a n = A007504 n

end A007504

/-! ## A007504.P14609132221005997454

`∑[∑{d}[n, A007444(#)]]`
-/

namespace A007504.P14609132221005997454
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A007444 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007504.P14609132221005997454

namespace A007504

/-- `∑[∑{d}[n, A007444(#)]]` -/
def P14609132221005997454.Spec : Prop :=
  ∀ n, P14609132221005997454.a n = A007504 n

end A007504

/-! ## A007504.P15279898308713293629

`A036439(1+n)-2`
-/

namespace A007504.P15279898308713293629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036439 (1 + n) - 2

end

end A007504.P15279898308713293629

namespace A007504

/-- `A036439(1+n)-2` -/
def P15279898308713293629.Spec : Prop :=
  ∀ n, P15279898308713293629.a n = A007504 n

end A007504

/-! ## A007504.P5475654598772356158

`A227547(n+1)-3`
-/

namespace A007504.P5475654598772356158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227547 (n + 1) - 3

end

end A007504.P5475654598772356158

namespace A007504

/-- `A227547(n+1)-3` -/
def P5475654598772356158.Spec : Prop :=
  ∀ n, P5475654598772356158.a n = A007504 n

end A007504

/-! ## A007504.P15001896320202016881

`∑[A008578(n+1)]-1`
-/

namespace A007504.P15001896320202016881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A007504.P15001896320202016881

namespace A007504

/-- `∑[A008578(n+1)]-1` -/
def P15001896320202016881.Spec : Prop :=
  ∀ n, P15001896320202016881.a n = A007504 n

end A007504

/-! ## A007504.P10227059078162883633

`∑[A299763(n+1)-1]`
-/

namespace A007504.P10227059078162883633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299763 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007504.P10227059078162883633

namespace A007504

/-- `∑[A299763(n+1)-1]` -/
def P10227059078162883633.Spec : Prop :=
  ∀ n, P10227059078162883633.a n = A007504 n

end A007504

/-! ## A007504.P16511398202508291255

`∑[A028815(n)-1]-1`
-/

namespace A007504.P16511398202508291255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028815 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A007504.P16511398202508291255

namespace A007504

/-- `∑[A028815(n)-1]-1` -/
def P16511398202508291255.Spec : Prop :=
  ∀ n, P16511398202508291255.a n = A007504 n

end A007504

/-! ## A007504.P16408079166867087249

`A110895(n+1)-(n+1)`
-/

namespace A007504.P16408079166867087249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110895 (n + 1) - (n + 1 : ℤ)

end

end A007504.P16408079166867087249

namespace A007504

/-- `A110895(n+1)-(n+1)` -/
def P16408079166867087249.Spec : Prop :=
  ∀ n, P16408079166867087249.a n = A007504 n

end A007504

/-! ## A007504.P6645039631599239035

`a(n-1)+A000040(n)` with `a(0)=0`
-/

namespace A007504.P6645039631599239035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + A000040 n

end

end A007504.P6645039631599239035

namespace A007504

/-- `a(n-1)+A000040(n)` -/
def P6645039631599239035.Spec : Prop :=
  ∀ n, P6645039631599239035.a n = A007504 n

end A007504

/-! ## A007504.P16971047072973574212

`∑[A001747(n+1)/2]-1`
-/

namespace A007504.P16971047072973574212
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001747 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A007504.P16971047072973574212

namespace A007504

/-- `∑[A001747(n+1)/2]-1` -/
def P16971047072973574212.Spec : Prop :=
  ∀ n, P16971047072973574212.a n = (A007504 n : ℚ)

end A007504

/-! ## A007504.P11841059532402255911

`∑[A000040(gcd(n, n*a(n-1)))]` with `a(0)=0`
-/

namespace A007504.P11841059532402255911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A000040 (Int.gcd (n : ℤ) ((n : ℤ) * f1 (n - 1)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007504.P11841059532402255911

namespace A007504

/-- `∑[A000040(gcd(n, n*a(n-1)))]` -/
def P11841059532402255911.Spec : Prop :=
  ∀ n, P11841059532402255911.a n = A007504 n

end A007504

/-! ## A007504.P6185312567291850662

`∑[A000040(n-and(2, a(n-1)²))]` with `a(0)=0`
-/

namespace A007504.P6185312567291850662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A000040 ((n : ℤ) - Int.land 2 (f1 (n - 1) ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007504.P6185312567291850662

namespace A007504

/-- `∑[A000040(n-and(2, a(n-1)²))]` -/
def P6185312567291850662.Spec : Prop :=
  ∀ n, P6185312567291850662.a n = A007504 n

end A007504

/-! ## A007504.P11112896760124542324

`A262392(n)-A010693(n)`
-/

namespace A007504.P11112896760124542324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262392 n - A010693 n

end

end A007504.P11112896760124542324

namespace A007504

/-- `A262392(n)-A010693(n)` -/
def P11112896760124542324.Spec : Prop :=
  ∀ n, P11112896760124542324.a n = A007504 n

/-- Found by the tactic `unfold_references`. -/
theorem P11112896760124542324.correct : P11112896760124542324.Spec := by
  intro n
  simp only [A007504, Nat.add_sub_cancel, A007504.P11112896760124542324.a, A007504.P14310834286015847203.a, A010693, A010693.P9719559114122647880.a, A014284, A014284.P18183547548072881472.a, A262392, A262392.P17406529640943534344.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007504

/-! ## A007504.P12468807120375354521

`∪[A109722(n), A109723(n)]`
-/

namespace A007504.P12468807120375354521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109722 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109723 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A007504.P12468807120375354521

namespace A007504

/-- `∪[A109722(n), A109723(n)]` -/
def P12468807120375354521.Spec : Prop :=
  ∀ n, (P12468807120375354521.a n : ℤ) = A007504 n

end A007504

/-! ## A007504.P3540583807550634273

`∑[A000040(A028310(n))]-2`
-/

namespace A007504.P3540583807550634273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A007504.P3540583807550634273

namespace A007504

/-- `∑[A000040(A028310(n))]-2` -/
def P3540583807550634273.Spec : Prop :=
  ∀ n, P3540583807550634273.a n = A007504 n

end A007504

/-! ## A007504.P497548300573302940

`A355726(n+1)+A355726(n)`
-/

namespace A007504.P497548300573302940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355726 (n + 1) + A355726 n

end

end A007504.P497548300573302940

namespace A007504

/-- `A355726(n+1)+A355726(n)` -/
def P497548300573302940.Spec : Prop :=
  ∀ n, P497548300573302940.a n = A007504 n

end A007504

/-! ## A007504.P11806557042698010347

`A166448(n+1)+A001223(n+1)`
-/

namespace A007504.P11806557042698010347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166448 (n + 1) + A001223 (n + 1)

end

end A007504.P11806557042698010347

namespace A007504

/-- `A166448(n+1)+A001223(n+1)` -/
def P11806557042698010347.Spec : Prop :=
  ∀ n, P11806557042698010347.a n = A007504 n

end A007504

/-! ## A007504.P9694035597760997076

`A108754(n+1)+A073497(n+1)`
-/

namespace A007504.P9694035597760997076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108754 (n + 1) + A073497 (n + 1)

end

end A007504.P9694035597760997076

namespace A007504

/-- `A108754(n+1)+A073497(n+1)` -/
def P9694035597760997076.Spec : Prop :=
  ∀ n, P9694035597760997076.a n = A007504 n

end A007504

/-! ## A007504.P1039011304331876495

`A239731(n+1)+A168152(n+1)`
-/

namespace A007504.P1039011304331876495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239731 (n + 1) + A168152 (n + 1)

end

end A007504.P1039011304331876495

namespace A007504

/-- `A239731(n+1)+A168152(n+1)` -/
def P1039011304331876495.Spec : Prop :=
  ∀ n, P1039011304331876495.a n = A007504 n

end A007504

/-! ## A007504.P1257428713095898517

`∑[record[∑{p}[n, #]]]`
-/

namespace A007504.P1257428713095898517
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), p

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007504.P1257428713095898517

namespace A007504

/-- `∑[record[∑{p}[n, #]]]` -/
def P1257428713095898517.Spec : Prop :=
  ∀ n, (P1257428713095898517.a n : ℤ) = A007504 n

end A007504

/-!
# A007505: Primes of form 3*2^k - 1.

The programs for A007505, there is no canonical definition to state claims against.
-/

/-! ## A007505.P9014990579555975290

`3*2^A002235(n+1)-1`
-/

namespace A007505.P9014990579555975290
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 * (2 : ℚ) ^ (A002235 (n + 1) : ℤ) - 1

end

end A007505.P9014990579555975290

/-! ## A007505.P15147631366179191984

`∩[or(1, 2*a(n-1)), A128898(n+1)]` with `a(0)=2`
-/

namespace A007505.P15147631366179191984
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  Nat.lor 1 (2 * f1 (n - 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128898 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007505.P15147631366179191984

/-! ## A007505.P3483590437378732843

`A055010(A091997(n+1))`
-/

namespace A007505.P3483590437378732843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055010 (A091997 (n + 1)).toNat

end

end A007505.P3483590437378732843

/-! ## A007505.P4216834863923282730

`A153893(A002235(n+1))`
-/

namespace A007505.P4216834863923282730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153893 (A002235 (n + 1)).toNat

end

end A007505.P4216834863923282730

/-! ## A007505.P13022495031289121550

`∩[A005105(n+1), A055010(n)]`
-/

namespace A007505.P13022495031289121550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005105 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055010 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007505.P13022495031289121550

/-!
# A007506: Primes p with property that p divides the sum of all primes <= p.

The programs for A007506, there is no canonical definition to state claims against.
-/

/-! ## A007506.P12081667942884136991

`A028582(n+1)/A028581(n+1)`
-/

namespace A007506.P12081667942884136991
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028582 (n + 1) : ℚ) / (A028581 (n + 1) : ℚ)

end

end A007506.P12081667942884136991

/-!
# A007508: Number of twin prime pairs below 10^n.

The programs for A007508, there is no canonical definition to state claims against.
-/

/-! ## A007508.P8577253070037851202

`ceil(A167874(n+1)/2)`
-/

namespace A007508.P8577253070037851202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A167874 (n + 1) : ℚ) / 2⌉

end

end A007508.P8577253070037851202

/-! ## A007508.P9208281297565291974

`∑[A070076(n+1)]`
-/

namespace A007508.P9208281297565291974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070076 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007508.P9208281297565291974

/-! ## A007508.P8864525068065089632

`∑[record[A070076(A028920(n))]]`
-/

namespace A007508.P8864525068065089632
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070076 (A028920 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007508.P8864525068065089632

/-! ## A007508.P8818718166018430880

`∑[record[A070076(A033930(n))]]`
-/

namespace A007508.P8818718166018430880
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070076 (A033930 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007508.P8818718166018430880

/-! ## A007508.P4294881004230224113

`∑[record[A070076(A051340(n))]]`
-/

namespace A007508.P4294881004230224113
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070076 (A051340 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007508.P4294881004230224113

/-!
# A007509: Numerator of Sum_{k=0..n} (-1)^k/(2*k+1).

The programs for A007509, there is no canonical definition to state claims against.
-/

/-! ## A007509.P10695125802600995753

`A215746(n)/4`
-/

namespace A007509.P10695125802600995753
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A215746 n : ℚ) / 4

end

end A007509.P10695125802600995753

/-! ## A007509.P16004894345275383317

`gcd(record[A167584(n+1)], A215746(n))`
-/

namespace A007509.P16004894345275383317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167584 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A215746 n)

end

end A007509.P16004894345275383317

/-! ## A007509.P9665134428025813274

`gcd(A167584(A000124(n)), A215746(n))`
-/

namespace A007509.P9665134428025813274
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A167584 (A000124 n).toNat) (A215746 n)

end

end A007509.P9665134428025813274

/-! ## A007509.P3606051613078585175

`A024199(n+1)/gcd(A024199(2*n+1), A024199(n+1))`
-/

namespace A007509.P3606051613078585175
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024199 (n + 1) : ℚ) / (Int.gcd (A024199 (2 * n + 1)) (A024199 (n + 1)) : ℚ)

end

end A007509.P3606051613078585175

/-!
# A007510: Single (or isolated or non-twin) primes: Primes p such that neither p-2 nor p+2 is prime.

The programs for A007510, the canonical program `A007510.P12699692636498883418` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007510 has offset 1).

The definition of A007510 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A176656, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A007510.P12699692636498883418

`A000040(A176656(n+1))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A007510

/-- `A000040(A176656(n+1))` -/
def P12699692636498883418.Spec : Prop :=
  ∀ n, P12699692636498883418.a n = A007510 (n + 1)

theorem P12699692636498883418.correct : P12699692636498883418.Spec := by
  intro n
  simp only [A007510, Nat.add_sub_cancel]

end A007510

/-! ## A007510.P3434457248511845491

`A167277(1+n)+1`
-/

namespace A007510.P3434457248511845491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167277 (1 + n) + 1

end

end A007510.P3434457248511845491

namespace A007510

/-- `A167277(1+n)+1` -/
def P3434457248511845491.Spec : Prop :=
  ∀ n, P3434457248511845491.a n = A007510 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3434457248511845491.correct : P3434457248511845491.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007510] [A007510.P3434457248511845491.a, A007510.P12699692636498883418.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A167277, A167277.P12308341413257393222.a, A176656, A176656.P13726643682834785047.f1, A176656.P13726643682834785047.a, A334142, A334142.P15450815124474884519.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001097, A001097.P4407188800978097637.a, A171821, A171821.P6124203405807324285.a]

end A007510

/-! ## A007510.P16586242734100569155

`A167397(1+n)+1+n`
-/

namespace A007510.P16586242734100569155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167397 (1 + n) + (1 + n : ℤ)

end

end A007510.P16586242734100569155

namespace A007510

/-- `A167397(1+n)+1+n` -/
def P16586242734100569155.Spec : Prop :=
  ∀ n, P16586242734100569155.a n = A007510 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16586242734100569155.correct : P16586242734100569155.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007510] [A007510.P16586242734100569155.a, A007510.P12699692636498883418.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A167397, A167397.P6695962093421447498.a, A176656, A176656.P13726643682834785047.f1, A176656.P13726643682834785047.a, A334142, A334142.P15450815124474884519.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001097, A001097.P4407188800978097637.a, A171821, A171821.P6124203405807324285.a]

end A007510

/-! ## A007510.P13208621945963613781

`A068015(n)+a(n-1)` with `a(0)=2`
-/

namespace A007510.P13208621945963613781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A068015 n + a (n - 1)

end

end A007510.P13208621945963613781

namespace A007510

/-- `A068015(n)+a(n-1)` -/
def P13208621945963613781.Spec : Prop :=
  ∀ n, P13208621945963613781.a n = A007510 (n + 1)

end A007510

/-! ## A007510.P13059158358681112632

`A163654(n)-a(n-1)` with `a(0)=2`
-/

namespace A007510.P13059158358681112632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A163654 n - a (n - 1)

end

end A007510.P13059158358681112632

namespace A007510

/-- `A163654(n)-a(n-1)` -/
def P13059158358681112632.Spec : Prop :=
  ∀ n, P13059158358681112632.a n = A007510 (n + 1)

end A007510

/-! ## A007510.P11916972700409076549

`A134797(gcd(n, lcm(n, a(n-1))))` with `a(0)=2`
-/

namespace A007510.P11916972700409076549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A134797 (Nat.gcd n (Int.lcm (n : ℤ) (a (n - 1))))

end

end A007510.P11916972700409076549

namespace A007510

/-- `A134797(gcd(n, lcm(n, a(n-1))))` -/
def P11916972700409076549.Spec : Prop :=
  ∀ n, P11916972700409076549.a n = A007510 (n + 1)

end A007510

/-! ## A007510.P18044426307423778392

`A164534(n+1)-A158388(n)`
-/

namespace A007510.P18044426307423778392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164534 (n + 1) - A158388 n

end

end A007510.P18044426307423778392

namespace A007510

/-- `A164534(n+1)-A158388(n)` -/
def P18044426307423778392.Spec : Prop :=
  ∀ n, P18044426307423778392.a n = A007510 (n + 1)

end A007510

/-! ## A007510.P15462218390101852905

`A164534(n+1)+A153881(n+1)`
-/

namespace A007510.P15462218390101852905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164534 (n + 1) + A153881 (n + 1)

end

end A007510.P15462218390101852905

namespace A007510

/-- `A164534(n+1)+A153881(n+1)` -/
def P15462218390101852905.Spec : Prop :=
  ∀ n, P15462218390101852905.a n = A007510 (n + 1)

end A007510

/-! ## A007510.P11491875307968272560

`A161165(n+1)-A001097(n+1)`
-/

namespace A007510.P11491875307968272560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161165 (n + 1) - A001097 (n + 1)

end

end A007510.P11491875307968272560

namespace A007510

/-- `A161165(n+1)-A001097(n+1)` -/
def P11491875307968272560.Spec : Prop :=
  ∀ n, P11491875307968272560.a n = A007510 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11491875307968272560.correct : P11491875307968272560.Spec := by
  intro n
  simp only [A007510, Nat.add_sub_cancel, A007510.P11491875307968272560.a, A007510.P12699692636498883418.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001097, A001097.P4407188800978097637.a, A161165, A161165.P7740314374936360020.a, A176656, A176656.P13726643682834785047.f1, A176656.P13726643682834785047.a, A171821, A171821.P6124203405807324285.a, A334142, A334142.P15450815124474884519.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A077800, A077800.P16009445446139691322.a, A130706, A130706.P6943270999618007984.a, A096281, A096281.P9870488552655544131.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A007510

/-! ## A007510.P17815844978149370454

`A164274(n+1)-A014574(n+1)`
-/

namespace A007510.P17815844978149370454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164274 (n + 1) - A014574 (n + 1)

end

end A007510.P17815844978149370454

namespace A007510

/-- `A164274(n+1)-A014574(n+1)` -/
def P17815844978149370454.Spec : Prop :=
  ∀ n, P17815844978149370454.a n = A007510 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17815844978149370454.correct : P17815844978149370454.Spec := by
  intro n
  simp only [A007510, Nat.add_sub_cancel, A007510.P17815844978149370454.a, A007510.P12699692636498883418.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A014574, A014574.P4587706211531852143.a, A164274, A164274.P11426709217476400918.a, A176656, A176656.P13726643682834785047.f1, A176656.P13726643682834785047.a, A129297, A129297.P6596998359982084627.f1, A129297.P6596998359982084627.f2, A129297.P6596998359982084627.a, A334142, A334142.P15450815124474884519.a, A000010, A000010.P4673923239450215316.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001097, A001097.P4407188800978097637.a, A063919, A063919.P11181265949704613022.a, A166597, A166597.P946268539703227290.a, A000007, A000007.P6599383543502402472.a, A001223, A001223.P5034056745985311719.a, A003557, A003557.P6364735403900941810.a, A034460, A034460.P1958235575820581513.a, A171821, A171821.P6124203405807324285.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A007510

/-! ## A007510.P16188685555968730747

`A134797(n+1)-A068015(n+1)`
-/

namespace A007510.P16188685555968730747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134797 (n + 1) - A068015 (n + 1)

end

end A007510.P16188685555968730747

namespace A007510

/-- `A134797(n+1)-A068015(n+1)` -/
def P16188685555968730747.Spec : Prop :=
  ∀ n, P16188685555968730747.a n = A007510 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16188685555968730747.correct : P16188685555968730747.Spec := by
  intro n
  simp only [A007510, Nat.add_sub_cancel, A007510.P16188685555968730747.a, A007510.P12699692636498883418.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A068015, A068015.P16167893793263978770.a, A134797, A134797.P10926386183801791278.a, A176656, A176656.P13726643682834785047.f1, A176656.P13726643682834785047.a, A334142, A334142.P15450815124474884519.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001097, A001097.P4407188800978097637.a, A171821, A171821.P6124203405807324285.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A007510

/-! ## A007510.P11460728161179415687

`A163654(n+1)-A134797(n+1)`
-/

namespace A007510.P11460728161179415687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163654 (n + 1) - A134797 (n + 1)

end

end A007510.P11460728161179415687

namespace A007510

/-- `A163654(n+1)-A134797(n+1)` -/
def P11460728161179415687.Spec : Prop :=
  ∀ n, P11460728161179415687.a n = A007510 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11460728161179415687.correct : P11460728161179415687.Spec := by
  intro n
  simp only [A007510, Nat.add_sub_cancel, A007510.P11460728161179415687.a, A007510.P12699692636498883418.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A134797, A134797.P10926386183801791278.a, A163654, A163654.P17404434252909917711.a, A176656, A176656.P13726643682834785047.f1, A176656.P13726643682834785047.a, A334142, A334142.P15450815124474884519.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001097, A001097.P4407188800978097637.a, A171821, A171821.P6124203405807324285.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A007510

/-! ## A007510.P7337897314097586067

`A164274(n+1)+1-A006512(n+1)`
-/

namespace A007510.P7337897314097586067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164274 (n + 1) + (1 - A006512 (n + 1))

end

end A007510.P7337897314097586067

namespace A007510

/-- `A164274(n+1)+1-A006512(n+1)` -/
def P7337897314097586067.Spec : Prop :=
  ∀ n, P7337897314097586067.a n = A007510 (n + 1)

end A007510

/-! ## A007510.P17450715483402561502

`A164274(n+1)-A054735(n+1)/2`
-/

namespace A007510.P17450715483402561502
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A164274 (n + 1) : ℚ) - (A054735 (n + 1) : ℚ) / 2

end

end A007510.P17450715483402561502

namespace A007510

/-- `A164274(n+1)-A054735(n+1)/2` -/
def P17450715483402561502.Spec : Prop :=
  ∀ n, P17450715483402561502.a n = (A007510 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17450715483402561502.correct : P17450715483402561502.Spec := by
  intro n
  simp only [A007510, Nat.add_sub_cancel, A007510.P17450715483402561502.a, A007510.P12699692636498883418.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A054735, A054735.P17392456198016609014.a, A164274, A164274.P11426709217476400918.a, A176656, A176656.P13726643682834785047.f1, A176656.P13726643682834785047.a, A014574, A014574.P4587706211531852143.a, A334142, A334142.P15450815124474884519.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001097, A001097.P4407188800978097637.a, A129297, A129297.P6596998359982084627.f1, A129297.P6596998359982084627.f2, A129297.P6596998359982084627.a, A000010, A000010.P4673923239450215316.a, A063919, A063919.P11181265949704613022.a, A166597, A166597.P946268539703227290.a, A171821, A171821.P6124203405807324285.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A007510

/-! ## A007510.P9655898748526012835

`∩[A025584(n+1), A067774(n+1)]`
-/

namespace A007510.P9655898748526012835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025584 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067774 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007510.P9655898748526012835

namespace A007510

/-- `∩[A025584(n+1), A067774(n+1)]` -/
def P9655898748526012835.Spec : Prop :=
  ∀ n, (P9655898748526012835.a n : ℤ) = A007510 (n + 1)

end A007510

/-! ## A007510.P15960151066796034160

`p?[A167706(n+1)]`
-/

namespace A007510.P15960151066796034160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167706 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A007510.P15960151066796034160

namespace A007510

/-- `p?[A167706(n+1)]` -/
def P15960151066796034160.Spec : Prop :=
  ∀ n, P15960151066796034160.a n = A007510 (n + 1)

end A007510

/-! ## A007510.P260552068156003290

`∩[A015919(n+1), A167706(n+1)]`
-/

namespace A007510.P260552068156003290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015919 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167706 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007510.P260552068156003290

namespace A007510

/-- `∩[A015919(n+1), A167706(n+1)]` -/
def P260552068156003290.Spec : Prop :=
  ∀ n, (P260552068156003290.a n : ℤ) = A007510 (n + 1)

end A007510

/-! ## A007510.P7697908173212578010

`∩[A045319(n+1), A167706(n+1)]`
-/

namespace A007510.P7697908173212578010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167706 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007510.P7697908173212578010

namespace A007510

/-- `∩[A045319(n+1), A167706(n+1)]` -/
def P7697908173212578010.Spec : Prop :=
  ∀ n, (P7697908173212578010.a n : ℤ) = A007510 (n + 1)

end A007510

/-! ## A007510.P13132910785250706812

`∩[A000040(n+1), A167706(n+1)]`
-/

namespace A007510.P13132910785250706812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167706 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007510.P13132910785250706812

namespace A007510

/-- `∩[A000040(n+1), A167706(n+1)]` -/
def P13132910785250706812.Spec : Prop :=
  ∀ n, (P13132910785250706812.a n : ℤ) = A007510 (n + 1)

end A007510

/-! ## A007510.P12226436768414923010

`A151800(A167277(n+1))`
-/

namespace A007510.P12226436768414923010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A167277 (n + 1)).toNat

end

end A007510.P12226436768414923010

namespace A007510

/-- `A151800(A167277(n+1))` -/
def P12226436768414923010.Spec : Prop :=
  ∀ n, P12226436768414923010.a n = A007510 (n + 1)

end A007510

/-!
# A007511: a(n) is the smallest number greater than a(n-1) that is expressible as the sum of two squares in more ways than a(n-1).

The programs for A007511, there is no canonical definition to state claims against.
-/

/-! ## A007511.P15609321914728187195

`record[A048610(n+1)-char[5]]`
-/

namespace A007511.P15609321914728187195
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048610 (n + 1) - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A007511.P15609321914728187195

/-! ## A007511.P16030990756732082109

`record[A048610(∑[n]%(n+1)+1)]`
-/

namespace A007511.P16030990756732082109
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048610 ((∑ j ∈ Finset.range (n + 1), f2 j) % (n + 1) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A007511.P16030990756732082109

/-! ## A007511.P1908852067643346985

`record[A048610(A053261(n))]`
-/

namespace A007511.P1908852067643346985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048610 (A053261 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A007511.P1908852067643346985

/-! ## A007511.P12853686582055597294

`A016032(A060306(n+2))`
-/

namespace A007511.P12853686582055597294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016032 (A060306 (n + 2)).toNat

end

end A007511.P12853686582055597294

/-!
# A007514: Pi = Sum_{n >= 0} a(n)/n!.

The programs for A007514, there is no canonical definition to state claims against.
-/

/-! ## A007514.P2554292261403887937

`A075874(char[1-n²]+n)`
-/

namespace A007514.P2554292261403887937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (n ^ 2 : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075874 ((if ∃ j, f1 j = (n : ℤ) then 1 else 0) + n)

end

end A007514.P2554292261403887937

/-! ## A007514.P2157189537821111122

`A075874(n)-a((n+1)%n)` with `a(0)=3`
-/

namespace A007514.P2157189537821111122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A075874 n - a ((n + 1) % n)

end

end A007514.P2157189537821111122

/-! ## A007514.P5019552114764752107

`(1-char[1])*A075874(A028310(n))`
-/

namespace A007514.P5019552114764752107
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) * A075874 (A028310 n).toNat

end

end A007514.P5019552114764752107

/-! ## A007514.P4096812842511682078

`A075874(A028310(n))%(A000038(n)+n)²`
-/

namespace A007514.P4096812842511682078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A075874 (A028310 n).toNat) ((A000038 n + (n : ℤ)) ^ 2)

end

end A007514.P4096812842511682078

/-! ## A007514.P10764796913340433833

`A075874(A028310(n))%Δ[A006370(n)]`
-/

namespace A007514.P10764796913340433833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A075874 (A028310 n).toNat) (f1 (n + 1) - f1 n)

end

end A007514.P10764796913340433833

/-! ## A007514.P1583024280678940023

`A075874(A000007(n)+n)%A000040(A006370(n+1)+n)`
-/

namespace A007514.P1583024280678940023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A075874 (A000007 n + (n : ℤ)).toNat) (A000040 (A006370 (n + 1) + (n : ℤ)).toNat)

end

end A007514.P1583024280678940023

/-! ## A007514.P14702613204912098145

`A075874(A028310(n))%A001254(n)`
-/

namespace A007514.P14702613204912098145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A075874 (A028310 n).toNat) (A001254 n)

end

end A007514.P14702613204912098145

/-!
# A007516: (2^2^...^2) (n times) + 1.

The programs for A007516, there is no canonical definition to state claims against.
-/

/-! ## A007516.P6494057558276103065

`or(1, record[2^T(n-1,k+1)])` with `a(0)=1`
-/

namespace A007516.P6494057558276103065
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 ^ SequenceMachineLib.triUpRight f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A007516.P6494057558276103065

/-!
# A007517: a(n) = phi(n) * (sigma(n) - n).

The programs for A007517, the canonical program `A007517.P15231311022357601297` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007517 has offset 1).

The definition of A007517 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000010(n+1)*(A000203(n+1)-(n+1))` (program `A007517.P15231311022357601297`, by `A007517.P15231311022357601297.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A007517.P418508232218383814

`A000010(n+1)*A001065(n+1)`
-/

namespace A007517.P418508232218383814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) * A001065 (n + 1)

end

end A007517.P418508232218383814

namespace A007517

/-- `A000010(n+1)*A001065(n+1)` -/
def P418508232218383814.Spec : Prop :=
  ∀ n, P418508232218383814.a n = A007517 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P418508232218383814.correct : P418508232218383814.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007517] [A007517.P418508232218383814.a, A007517.P15231311022357601297.a] [A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A007517

/-! ## A007517.P15231311022357601297

`A000010(n+1)*(A000203(n+1)-(n+1))`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A007517

/-- `A000010(n+1)*(A000203(n+1)-(n+1))` -/
def P15231311022357601297.Spec : Prop :=
  ∀ n, P15231311022357601297.a n = A007517 (n + 1)

theorem P15231311022357601297.correct : P15231311022357601297.Spec := by
  intro n
  simp only [A007517, Nat.add_sub_cancel]

end A007517

/-! ## A007517.P12187849220081906279

`(∑{d}[n+1, #]-(n+1))*(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]`
-/

namespace A007517.P12187849220081906279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - (n + 1 : ℤ) : ℚ) * ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f3 n), ((p : ℤ) - 1) : ℤ) : ℚ))

end

end A007517.P12187849220081906279

namespace A007517

/-- `(∑{d}[n+1, #]-(n+1))*(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]` -/
def P12187849220081906279.Spec : Prop :=
  ∀ n, P12187849220081906279.a n = (A007517 (n + 1) : ℚ)

end A007517

/-! ## A007517.P12095287073374802853

`∑[Δ[∑{d}[n, #]]-1]*A000010(n+1)`
-/

namespace A007517.P12095287073374802853
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), d

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000010 (n + 1)

end

end A007517.P12095287073374802853

namespace A007517

/-- `∑[Δ[∑{d}[n, #]]-1]*A000010(n+1)` -/
def P12095287073374802853.Spec : Prop :=
  ∀ n, P12095287073374802853.a n = A007517 (n + 1)

end A007517

/-! ## A007517.P11197812103527341945

`(∑{d}[n+1, #]-(1+n))*Δ[A002088(n)]`
-/

namespace A007517.P11197812103527341945
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - (1 + n : ℤ)) * (f2 (n + 1) - f2 n)

end

end A007517.P11197812103527341945

namespace A007517

/-- `(∑{d}[n+1, #]-(1+n))*Δ[A002088(n)]` -/
def P11197812103527341945.Spec : Prop :=
  ∀ n, P11197812103527341945.a n = A007517 (n + 1)

end A007517

/-! ## A007517.P3222290069598520147

`Δ[A002088(n)]*A001065(n+1)`
-/

namespace A007517.P3222290069598520147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A001065 (n + 1)

end

end A007517.P3222290069598520147

namespace A007517

/-- `Δ[A002088(n)]*A001065(n+1)` -/
def P3222290069598520147.Spec : Prop :=
  ∀ n, P3222290069598520147.a n = A007517 (n + 1)

end A007517

/-! ## A007517.P18319420874637827754

`Δ[A005728(n)]*A001065(n+1)`
-/

namespace A007517.P18319420874637827754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A001065 (n + 1)

end

end A007517.P18319420874637827754

namespace A007517

/-- `Δ[A005728(n)]*A001065(n+1)` -/
def P18319420874637827754.Spec : Prop :=
  ∀ n, P18319420874637827754.a n = A007517 (n + 1)

end A007517

/-! ## A007517.P15866759114162688112

`A062354(n+1)-A002618(n+1)`
-/

namespace A007517.P15866759114162688112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062354 (n + 1) - A002618 (n + 1)

end

end A007517.P15866759114162688112

namespace A007517

/-- `A062354(n+1)-A002618(n+1)` -/
def P15866759114162688112.Spec : Prop :=
  ∀ n, P15866759114162688112.a n = A007517 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15866759114162688112.correct : P15866759114162688112.Spec := by
  intro n
  simp only [A007517, Nat.add_sub_cancel, A007517.P15866759114162688112.a, A007517.P15231311022357601297.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A002618, A002618.P8397693677428532773.a, A062354, A062354.P12090896162141185075.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007517

/-! ## A007517.P9796381716470141941

`A053650(n+1)-A069249(n+1)`
-/

namespace A007517.P9796381716470141941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053650 (n + 1) - A069249 (n + 1)

end

end A007517.P9796381716470141941

namespace A007517

/-- `A053650(n+1)-A069249(n+1)` -/
def P9796381716470141941.Spec : Prop :=
  ∀ n, P9796381716470141941.a n = A007517 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9796381716470141941.correct : P9796381716470141941.Spec := by
  intro n
  simp only [A007517, Nat.add_sub_cancel, A007517.P9796381716470141941.a, A007517.P15231311022357601297.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A053650, A053650.P6469571087341810863.a, A069249, A069249.P7873536691773802356.a, A003557, A003557.P6364735403900941810.a, A051953, A051953.P11179276897610979764.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007517

/-! ## A007517.P612443076630095702

`(A109606(n+1)+1)*A001065(n+1)`
-/

namespace A007517.P612443076630095702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A109606 (n + 1) + 1) * A001065 (n + 1)

end

end A007517.P612443076630095702

namespace A007517

/-- `(A109606(n+1)+1)*A001065(n+1)` -/
def P612443076630095702.Spec : Prop :=
  ∀ n, P612443076630095702.a n = A007517 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P612443076630095702.correct : P612443076630095702.Spec := by
  intro n
  simp only [A007517, Nat.add_sub_cancel, A007517.P612443076630095702.a, A007517.P15231311022357601297.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a, A109606, A109606.P2415810041766612210.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007517

/-! ## A007517.P1389288496292588822

`(A039649(n+1)-1)*A001065(n+1)`
-/

namespace A007517.P1389288496292588822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A039649 (n + 1) - 1) * A001065 (n + 1)

end

end A007517.P1389288496292588822

namespace A007517

/-- `(A039649(n+1)-1)*A001065(n+1)` -/
def P1389288496292588822.Spec : Prop :=
  ∀ n, P1389288496292588822.a n = A007517 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1389288496292588822.correct : P1389288496292588822.Spec := by
  intro n
  simp only [A007517, Nat.add_sub_cancel, A007517.P1389288496292588822.a, A007517.P15231311022357601297.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a, A039649, A039649.P16717312505280968063.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007517

/-! ## A007517.P5985508101776727046

`(A237588(n+1)+n)*A000010(n+1)`
-/

namespace A007517.P5985508101776727046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A237588 (n + 1) + (n : ℤ)) * A000010 (n + 1)

end

end A007517.P5985508101776727046

namespace A007517

/-- `(A237588(n+1)+n)*A000010(n+1)` -/
def P5985508101776727046.Spec : Prop :=
  ∀ n, P5985508101776727046.a n = A007517 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5985508101776727046.correct : P5985508101776727046.Spec := by
  intro n
  simp only [A007517, Nat.add_sub_cancel, A007517.P5985508101776727046.a, A007517.P15231311022357601297.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A237588, A237588.P10590847318200798620.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007517

/-! ## A007517.P1369076059491184835

`(n-A016035(n+1))*A001065(n+1)`
-/

namespace A007517.P1369076059491184835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - A016035 (n + 1)) * A001065 (n + 1)

end

end A007517.P1369076059491184835

namespace A007517

/-- `(n-A016035(n+1))*A001065(n+1)` -/
def P1369076059491184835.Spec : Prop :=
  ∀ n, P1369076059491184835.a n = A007517 (n + 1)

end A007517

/-! ## A007517.P8080244696281335544

`(n-A219428(n+1))*A001065(n+1)`
-/

namespace A007517.P8080244696281335544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - A219428 (n + 1)) * A001065 (n + 1)

end

end A007517.P8080244696281335544

namespace A007517

/-- `(n-A219428(n+1))*A001065(n+1)` -/
def P8080244696281335544.Spec : Prop :=
  ∀ n, P8080244696281335544.a n = A007517 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8080244696281335544.correct : P8080244696281335544.Spec := by
  intro n
  simp only [A007517, Nat.add_sub_cancel, A007517.P8080244696281335544.a, A007517.P15231311022357601297.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a, A219428, A219428.P9184341513320465947.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007517

/-! ## A007517.P8437034446528834497

`(n-A235796(n+1))*A000010(n+1)`
-/

namespace A007517.P8437034446528834497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - A235796 (n + 1)) * A000010 (n + 1)

end

end A007517.P8437034446528834497

namespace A007517

/-- `(n-A235796(n+1))*A000010(n+1)` -/
def P8437034446528834497.Spec : Prop :=
  ∀ n, P8437034446528834497.a n = A007517 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8437034446528834497.correct : P8437034446528834497.Spec := by
  intro n
  simp only [A007517, Nat.add_sub_cancel, A007517.P8437034446528834497.a, A007517.P15231311022357601297.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A235796, A235796.P5769590272751401819.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007517

/-! ## A007517.P3660929120785843549

`A000010(n+1)*∑[A340793(n+1)-1]`
-/

namespace A007517.P3660929120785843549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340793 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A007517.P3660929120785843549

namespace A007517

/-- `A000010(n+1)*∑[A340793(n+1)-1]` -/
def P3660929120785843549.Spec : Prop :=
  ∀ n, P3660929120785843549.a n = A007517 (n + 1)

end A007517

/-! ## A007517.P16747062019620643100

`(∑[n]-A024816(n+1))*A000010(n+1)`
-/

namespace A007517.P16747062019620643100
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A024816 (n + 1)) * A000010 (n + 1)

end

end A007517.P16747062019620643100

namespace A007517

/-- `(∑[n]-A024816(n+1))*A000010(n+1)` -/
def P16747062019620643100.Spec : Prop :=
  ∀ n, P16747062019620643100.a n = A007517 (n + 1)

end A007517

/-! ## A007517.P254629655311630287

`(n+1-A033879(n+1))*A000010(n+1)`
-/

namespace A007517.P254629655311630287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) - A033879 (n + 1)) * A000010 (n + 1)

end

end A007517.P254629655311630287

namespace A007517

/-- `(n+1-A033879(n+1))*A000010(n+1)` -/
def P254629655311630287.Spec : Prop :=
  ∀ n, P254629655311630287.a n = A007517 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P254629655311630287.correct : P254629655311630287.Spec := by
  intro n
  simp only [A007517, Nat.add_sub_cancel, A007517.P254629655311630287.a, A007517.P15231311022357601297.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A033879, A033879.P5965131822542929609.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007517

/-! ## A007517.P16043396144782446045

`(n+1-A051953(n+1))*A001065(n+1)`
-/

namespace A007517.P16043396144782446045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) - A051953 (n + 1)) * A001065 (n + 1)

end

end A007517.P16043396144782446045

namespace A007517

/-- `(n+1-A051953(n+1))*A001065(n+1)` -/
def P16043396144782446045.Spec : Prop :=
  ∀ n, P16043396144782446045.a n = A007517 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16043396144782446045.correct : P16043396144782446045.Spec := by
  intro n
  simp only [A007517, Nat.add_sub_cancel, A007517.P16043396144782446045.a, A007517.P15231311022357601297.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a, A051953, A051953.P11179276897610979764.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007517

/-! ## A007517.P9327837800320164363

`(A000203(n+1)-(n+1))*(A039649(n+1)-1)`
-/

namespace A007517.P9327837800320164363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) - (n + 1 : ℤ)) * (A039649 (n + 1) - 1)

end

end A007517.P9327837800320164363

namespace A007517

/-- `(A000203(n+1)-(n+1))*(A039649(n+1)-1)` -/
def P9327837800320164363.Spec : Prop :=
  ∀ n, P9327837800320164363.a n = A007517 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9327837800320164363.correct : P9327837800320164363.Spec := by
  intro n
  simp only [A007517, Nat.add_sub_cancel, A007517.P9327837800320164363.a, A007517.P15231311022357601297.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A039649, A039649.P16717312505280968063.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007517

/-!
# A007518: a(n) = floor(n*(n+2)*(2*n-1)/8).

The programs for A007518, the canonical program `A007518.P9415130451087838578` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007518 has offset 1).

The definition of A007518 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor((n+1)*(n+3)*(2*(n+1)-1)/8)` (program `A007518.P9415130451087838578`, by `A007518.P9415130451087838578.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A007518.P3836233492146889281

`ogf(3x/(1-3x+2x^2+2x^3-3x^4+x^5))`
-/

namespace A007518.P3836233492146889281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3] [1, -3, 2, 2, -3, 1] n

end

end A007518.P3836233492146889281

namespace A007518

/-- `ogf(3x/(1-3x+2x^2+2x^3-3x^4+x^5))` -/
def P3836233492146889281.Spec : Prop :=
  ∀ n, P3836233492146889281.a n = A007518 (n + 1)

end A007518

/-! ## A007518.P9415130451087838578

`floor((n+1)*(n+3)*(2*(n+1)-1)/8)`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007518

/-- `floor((n+1)*(n+3)*(2*(n+1)-1)/8)` -/
def P9415130451087838578.Spec : Prop :=
  ∀ n, P9415130451087838578.a n = A007518 (n + 1)

theorem P9415130451087838578.correct : P9415130451087838578.Spec := by
  intro n
  simp only [A007518, Nat.add_sub_cancel]

end A007518

/-! ## A007518.P15953285997924428760

`3*a(n-1)-2*a(n-2)-2*a(n-3)+3*a(n-4)-a(n-5)` with `a(0)=0, a(1)=3, a(2)=9, a(3)=21, a(4)=39`
-/

namespace A007518.P15953285997924428760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 9, 21, 39] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2) - 2 * a (n - 3) + 3 * a (n - 4) - a (n - 5)

end

end A007518.P15953285997924428760

namespace A007518

/-- `3*a(n-1)-2*a(n-2)-2*a(n-3)+3*a(n-4)-a(n-5)` -/
def P15953285997924428760.Spec : Prop :=
  ∀ n, P15953285997924428760.a n = A007518 (n + 1)

end A007518

/-! ## A007518.P9480373187080463040

`∑[∑[∑[3*n%2]]]`
-/

namespace A007518.P9480373187080463040
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (n % 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007518.P9480373187080463040

namespace A007518

/-- `∑[∑[∑[3*n%2]]]` -/
def P9480373187080463040.Spec : Prop :=
  ∀ n, (P9480373187080463040.a n : ℤ) = A007518 (n + 1)

end A007518

/-! ## A007518.P14427220396662507189

`∑[∑[∑[3*and(1, n)]]]`
-/

namespace A007518.P14427220396662507189
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * Nat.land 1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007518.P14427220396662507189

namespace A007518

/-- `∑[∑[∑[3*and(1, n)]]]` -/
def P14427220396662507189.Spec : Prop :=
  ∀ n, (P14427220396662507189.a n : ℤ) = A007518 (n + 1)

end A007518

/-! ## A007518.P2496052679448130356

`∑[∑[∑[lcm(3, and(1, n))]]]`
-/

namespace A007518.P2496052679448130356
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 3 (Nat.land 1 n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007518.P2496052679448130356

namespace A007518

/-- `∑[∑[∑[lcm(3, and(1, n))]]]` -/
def P2496052679448130356.Spec : Prop :=
  ∀ n, (P2496052679448130356.a n : ℤ) = A007518 (n + 1)

end A007518

/-! ## A007518.P8026414238994537381

`∑[∑[∑[xor(2, gcd(2, n))]]]`
-/

namespace A007518.P8026414238994537381
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (Nat.gcd 2 n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007518.P8026414238994537381

namespace A007518

/-- `∑[∑[∑[xor(2, gcd(2, n))]]]` -/
def P8026414238994537381.Spec : Prop :=
  ∀ n, (P8026414238994537381.a n : ℤ) = A007518 (n + 1)

end A007518

/-! ## A007518.P7030171468848432644

`∑[∑[∑[and(3, -n²)]]]`
-/

namespace A007518.P7030171468848432644
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 3 (-(n ^ 2 : ℤ))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007518.P7030171468848432644

namespace A007518

/-- `∑[∑[∑[and(3, -n²)]]]` -/
def P7030171468848432644.Spec : Prop :=
  ∀ n, P7030171468848432644.a n = A007518 (n + 1)

end A007518

/-! ## A007518.P3959053424813751228

`∑[∑[a(n-2)+3]]` with `a(0)=0, a(1)=3`
-/

namespace A007518.P3959053424813751228
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 3] fun n f2 =>
  f2 (n - 2) + 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007518.P3959053424813751228

namespace A007518

/-- `∑[∑[a(n-2)+3]]` -/
def P3959053424813751228.Spec : Prop :=
  ∀ n, (P3959053424813751228.a n : ℤ) = A007518 (n + 1)

end A007518

/-! ## A007518.P8039551590570535288

`∑[∑[∑[3-a(n-1)]]]` with `a(0)=0`
-/

namespace A007518.P8039551590570535288
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f3 =>
  3 - f3 (n - 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007518.P8039551590570535288

namespace A007518

/-- `∑[∑[∑[3-a(n-1)]]]` -/
def P8039551590570535288.Spec : Prop :=
  ∀ n, P8039551590570535288.a n = A007518 (n + 1)

end A007518

/-! ## A007518.P14040721708102956578

`3*∑[∪[∑[2*n], n²]]`
-/

namespace A007518.P14040721708102956578
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f4 j = x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A007518.P14040721708102956578

namespace A007518

/-- `3*∑[∪[∑[2*n], n²]]` -/
def P14040721708102956578.Spec : Prop :=
  ∀ n, (P14040721708102956578.a n : ℤ) = A007518 (n + 1)

end A007518

/-! ## A007518.P6297107507917022836

`∑[∑[∑[∑[ogf(3x/(1+x))]]]]`
-/

namespace A007518.P6297107507917022836
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3] [1, 1] n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007518.P6297107507917022836

namespace A007518

/-- `∑[∑[∑[∑[ogf(3x/(1+x))]]]]` -/
def P6297107507917022836.Spec : Prop :=
  ∀ n, P6297107507917022836.a n = A007518 (n + 1)

end A007518

/-! ## A007518.P5326764410198023736

`∑[∑[3*Δ[or(1, n²)]]]/4`
-/

namespace A007518.P5326764410198023736
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (n ^ 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ((f3 (n + 1) : ℤ) - (f3 n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 4

end

end A007518.P5326764410198023736

namespace A007518

/-- `∑[∑[3*Δ[or(1, n²)]]]/4` -/
def P5326764410198023736.Spec : Prop :=
  ∀ n, P5326764410198023736.a n = (A007518 (n + 1) : ℚ)

end A007518

/-! ## A007518.P8740511452003522826

`3*∑[floor(cosh(log((n+1)²))/2)]`
-/

namespace A007518.P8740511452003522826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cosh (Real.log ((n + 1) ^ 2 : ℝ)) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A007518.P8740511452003522826

namespace A007518

/-- `3*∑[floor(cosh(log((n+1)²))/2)]` -/
def P8740511452003522826.Spec : Prop :=
  ∀ n, P8740511452003522826.a n = A007518 (n + 1)

end A007518

/-! ## A007518.P15546758406820484407

`3*C(n+2, 3)-a(n-1)` with `a(0)=0`
-/

namespace A007518.P15546758406820484407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (3 * Nat.choose (n + 2) 3 : ℤ) - a (n - 1)

end

end A007518.P15546758406820484407

namespace A007518

/-- `3*C(n+2, 3)-a(n-1)` -/
def P15546758406820484407.Spec : Prop :=
  ∀ n, P15546758406820484407.a n = A007518 (n + 1)

end A007518

/-! ## A007518.P1448522405567540117

`floor(a(n-1)+3*((n+1)/2)²)` with `a(0)=0`
-/

namespace A007518.P1448522405567540117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(a (n - 1) : ℚ) + 3 * ((n + 1 : ℚ) / 2) ^ 2⌋

end

end A007518.P1448522405567540117

namespace A007518

/-- `floor(a(n-1)+3*((n+1)/2)²)` -/
def P1448522405567540117.Spec : Prop :=
  ∀ n, P1448522405567540117.a n = A007518 (n + 1)

end A007518

/-! ## A007518.P11389509747628787939

`C((n+1)², 2)/(n+1)-a(n-1)` with `a(0)=0`
-/

namespace A007518.P11389509747628787939
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  (Nat.choose ((n + 1) ^ 2) 2 : ℚ) / (n + 1 : ℚ) - a (n - 1)

end

end A007518.P11389509747628787939

namespace A007518

/-- `C((n+1)², 2)/(n+1)-a(n-1)` -/
def P11389509747628787939.Spec : Prop :=
  ∀ n, P11389509747628787939.a n = (A007518 (n + 1) : ℚ)

end A007518

/-! ## A007518.P5862041157532657281

`((n+1)^3-(n+1))/2-a(n-1)` with `a(0)=0`
-/

namespace A007518.P5862041157532657281
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  (((n + 1) ^ 3 : ℤ) - (n + 1 : ℤ) : ℚ) / 2 - a (n - 1)

end

end A007518.P5862041157532657281

namespace A007518

/-- `((n+1)^3-(n+1))/2-a(n-1)` -/
def P5862041157532657281.Spec : Prop :=
  ∀ n, P5862041157532657281.a n = (A007518 (n + 1) : ℚ)

end A007518

/-! ## A007518.P7583394483537484073

`∑[A397990(n)+n]`
-/

namespace A007518.P7583394483537484073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397990 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007518.P7583394483537484073

namespace A007518

/-- `∑[A397990(n)+n]` -/
def P7583394483537484073.Spec : Prop :=
  ∀ n, P7583394483537484073.a n = A007518 (n + 1)

end A007518

/-! ## A007518.P8286407118176224964

`3*A173196(n+1)`
-/

namespace A007518.P8286407118176224964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A173196 (n + 1)

end

end A007518.P8286407118176224964

namespace A007518

/-- `3*A173196(n+1)` -/
def P8286407118176224964.Spec : Prop :=
  ∀ n, P8286407118176224964.a n = A007518 (n + 1)

end A007518

/-!
# A007519: Primes of form 8n+1, that is, primes congruent to 1 mod 8.

The programs for A007519, the canonical program `A007519.P11660314281699166777` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007519 has offset 1).

The definition of A007519 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A007519.anchor (n : ℕ) (hn : 1 ≤ n) : A007519 n = (Nat.nth (fun p => p.Prime ∧ p % 8 = 1) (n - 1) : ℤ)` in `Proof.A007.A007519`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A007519.P11660314281699166777

`p?[8*n+1]`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007519

/-- `p?[8*n+1]` -/
def P11660314281699166777.Spec : Prop :=
  ∀ n, (P11660314281699166777.a n : ℤ) = A007519 (n + 1)

theorem P11660314281699166777.correct : P11660314281699166777.Spec := by
  intro n
  simp only [A007519, Nat.add_sub_cancel]

end A007519

/-! ## A007519.P16932871940211852336

`or(1, p?[a(n-1)+8])` with `a(0)=1`
-/

namespace A007519.P16932871940211852336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A007519.P16932871940211852336

namespace A007519

/-- `or(1, p?[a(n-1)+8])` -/
def P16932871940211852336.Spec : Prop :=
  ∀ n, (P16932871940211852336.a n : ℤ) = A007519 (n + 1)

end A007519

/-! ## A007519.P4480288314987058103

`A186295(n+1)+2`
-/

namespace A007519.P4480288314987058103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186295 (n + 1) + 2

end

end A007519.P4480288314987058103

namespace A007519

/-- `A186295(n+1)+2` -/
def P4480288314987058103.Spec : Prop :=
  ∀ n, P4480288314987058103.a n = A007519 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4480288314987058103.correct : P4480288314987058103.Spec := by
  intro n
  simp only [A007519, Nat.add_sub_cancel, A007519.P4480288314987058103.a, A007519.P11660314281699166777.f1, A007519.P11660314281699166777.a, A186295, A186295.P16210222267034878699.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007519

/-! ## A007519.P8023211895081049609

`2*4*A005123(n+1)+1`
-/

namespace A007519.P8023211895081049609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (4 * A005123 (n + 1)) + 1

end

end A007519.P8023211895081049609

namespace A007519

/-- `2*4*A005123(n+1)+1` -/
def P8023211895081049609.Spec : Prop :=
  ∀ n, P8023211895081049609.a n = A007519 (n + 1)

end A007519

/-! ## A007519.P6074244281987992041

`A186294(n+1)+A186293(n+1)`
-/

namespace A007519.P6074244281987992041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186294 (n + 1) + A186293 (n + 1)

end

end A007519.P6074244281987992041

namespace A007519

/-- `A186294(n+1)+A186293(n+1)` -/
def P6074244281987992041.Spec : Prop :=
  ∀ n, P6074244281987992041.a n = A007519 (n + 1)

end A007519

/-! ## A007519.P1583662153091408191

`A022761(n+1)-A007522(n+1)`
-/

namespace A007519.P1583662153091408191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022761 (n + 1) - A007522 (n + 1)

end

end A007519.P1583662153091408191

namespace A007519

/-- `A022761(n+1)-A007522(n+1)` -/
def P1583662153091408191.Spec : Prop :=
  ∀ n, P1583662153091408191.a n = A007519 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1583662153091408191.correct : P1583662153091408191.Spec := by
  intro n
  simp only [A007519, Nat.add_sub_cancel, A007519.P1583662153091408191.a, A007519.P11660314281699166777.f1, A007519.P11660314281699166777.a, A007522, A007522.P292576302828348404.f1, A007522.P292576302828348404.a, A022761, A022761.P14430388532223490867.f1, A022761.P14430388532223490867.f2, A022761.P14430388532223490867.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007519

/-! ## A007519.P6418329199341669396

`A045390(2+n)`
-/

namespace A007519.P6418329199341669396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045390 (2 + n)

end

end A007519.P6418329199341669396

namespace A007519

/-- `A045390(2+n)` -/
def P6418329199341669396.Spec : Prop :=
  ∀ n, P6418329199341669396.a n = A007519 (n + 1)

end A007519

/-! ## A007519.P2905696708590780212

`A209544(2+n)`
-/

namespace A007519.P2905696708590780212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209544 (2 + n)

end

end A007519.P2905696708590780212

namespace A007519

/-- `A209544(2+n)` -/
def P2905696708590780212.Spec : Prop :=
  ∀ n, P2905696708590780212.a n = A007519 (n + 1)

end A007519

/-! ## A007519.P7868063801898333829

`A022761(n+1)-A045382(n+2)`
-/

namespace A007519.P7868063801898333829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022761 (n + 1) - A045382 (n + 2)

end

end A007519.P7868063801898333829

namespace A007519

/-- `A022761(n+1)-A045382(n+2)` -/
def P7868063801898333829.Spec : Prop :=
  ∀ n, P7868063801898333829.a n = A007519 (n + 1)

end A007519

/-! ## A007519.P13499521831520241043

`∩[A001132(n+1), A230779(n+1)]`
-/

namespace A007519.P13499521831520241043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001132 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230779 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007519.P13499521831520241043

namespace A007519

/-- `∩[A001132(n+1), A230779(n+1)]` -/
def P13499521831520241043.Spec : Prop :=
  ∀ n, (P13499521831520241043.a n : ℤ) = A007519 (n + 1)

end A007519

/-! ## A007519.P2411021403394195037

`∩[A004625(n+1), A230779(n+1)]`
-/

namespace A007519.P2411021403394195037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004625 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230779 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007519.P2411021403394195037

namespace A007519

/-- `∩[A004625(n+1), A230779(n+1)]` -/
def P2411021403394195037.Spec : Prop :=
  ∀ n, (P2411021403394195037.a n : ℤ) = A007519 (n + 1)

end A007519

/-! ## A007519.P8588695327601927280

`∩[A033200(n+1), A230779(n+1)]`
-/

namespace A007519.P8588695327601927280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033200 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230779 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007519.P8588695327601927280

namespace A007519

/-- `∩[A033200(n+1), A230779(n+1)]` -/
def P8588695327601927280.Spec : Prop :=
  ∀ n, (P8588695327601927280.a n : ℤ) = A007519 (n + 1)

end A007519

/-! ## A007519.P1469261638656582809

`∩[A033203(n+1), A230779(n+1)]`
-/

namespace A007519.P1469261638656582809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033203 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230779 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007519.P1469261638656582809

namespace A007519

/-- `∩[A033203(n+1), A230779(n+1)]` -/
def P1469261638656582809.Spec : Prop :=
  ∀ n, (P1469261638656582809.a n : ℤ) = A007519 (n + 1)

end A007519

/-! ## A007519.P4072434860218423036

`∩[A038873(n+1), A230779(n+1)]`
-/

namespace A007519.P4072434860218423036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038873 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230779 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007519.P4072434860218423036

namespace A007519

/-- `∩[A038873(n+1), A230779(n+1)]` -/
def P4072434860218423036.Spec : Prop :=
  ∀ n, (P4072434860218423036.a n : ℤ) = A007519 (n + 1)

end A007519

/-! ## A007519.P12763529630152811611

`∩[A055673(n+1), A230779(n+1)]`
-/

namespace A007519.P12763529630152811611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055673 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230779 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007519.P12763529630152811611

namespace A007519

/-- `∩[A055673(n+1), A230779(n+1)]` -/
def P12763529630152811611.Spec : Prop :=
  ∀ n, (P12763529630152811611.a n : ℤ) = A007519 (n + 1)

end A007519

/-! ## A007519.P18243821399148800902

`∩[A332227(n+1), A380525(n+1)]`
-/

namespace A007519.P18243821399148800902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332227 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380525 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007519.P18243821399148800902

namespace A007519

/-- `∩[A332227(n+1), A380525(n+1)]` -/
def P18243821399148800902.Spec : Prop :=
  ∀ n, (P18243821399148800902.a n : ℤ) = A007519 (n + 1)

end A007519

/-! ## A007519.P5311139401217866680

`∩[A001132(n+1), A347877(n+1)]`
-/

namespace A007519.P5311139401217866680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001132 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347877 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007519.P5311139401217866680

namespace A007519

/-- `∩[A001132(n+1), A347877(n+1)]` -/
def P5311139401217866680.Spec : Prop :=
  ∀ n, (P5311139401217866680.a n : ℤ) = A007519 (n + 1)

end A007519

/-! ## A007519.P7239882774448446562

`∩[A033200(n+1), A347877(n+1)]`
-/

namespace A007519.P7239882774448446562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033200 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347877 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007519.P7239882774448446562

namespace A007519

/-- `∩[A033200(n+1), A347877(n+1)]` -/
def P7239882774448446562.Spec : Prop :=
  ∀ n, (P7239882774448446562.a n : ℤ) = A007519 (n + 1)

end A007519

/-! ## A007519.P10101631420782261292

`∩[A045323(n+1), A230779(n+1)]`
-/

namespace A007519.P10101631420782261292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045323 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230779 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007519.P10101631420782261292

namespace A007519

/-- `∩[A045323(n+1), A230779(n+1)]` -/
def P10101631420782261292.Spec : Prop :=
  ∀ n, (P10101631420782261292.a n : ℤ) = A007519 (n + 1)

end A007519

/-! ## A007519.P17431004384088437688

`∩[A045419(n+1), A230779(n+1)]`
-/

namespace A007519.P17431004384088437688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045419 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230779 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007519.P17431004384088437688

namespace A007519

/-- `∩[A045419(n+1), A230779(n+1)]` -/
def P17431004384088437688.Spec : Prop :=
  ∀ n, (P17431004384088437688.a n : ℤ) = A007519 (n + 1)

end A007519

/-!
# A007520: Primes == 3 (mod 8).

The programs for A007520, the canonical program `A007520.P9970468352635506010` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007520 has offset 1).

The definition of A007520 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A007520.anchor (n : ℕ) (hn : 1 ≤ n) : A007520 n = (Nat.nth (fun p => p.Prime ∧ p % 8 = 3) (n - 1) : ℤ)` in `Proof.A007.A007520`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A007520.P9970468352635506010

`p?[8*n+3]`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007520

/-- `p?[8*n+3]` -/
def P9970468352635506010.Spec : Prop :=
  ∀ n, (P9970468352635506010.a n : ℤ) = A007520 (n + 1)

theorem P9970468352635506010.correct : P9970468352635506010.Spec := by
  intro n
  simp only [A007520, Nat.add_sub_cancel]

end A007520

/-! ## A007520.P14248167023052250141

`or(2, p?[8*n-5]-2)`
-/

namespace A007520.P14248167023052250141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 * n : ℤ) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 2)

end

end A007520.P14248167023052250141

namespace A007520

/-- `or(2, p?[8*n-5]-2)` -/
def P14248167023052250141.Spec : Prop :=
  ∀ n, P14248167023052250141.a n = A007520 (n + 1)

end A007520

/-! ## A007520.P8095040035395442398

`xor(2, p?[8*n-5]-2)`
-/

namespace A007520.P8095040035395442398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 * n : ℤ) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 2)

end

end A007520.P8095040035395442398

namespace A007520

/-- `xor(2, p?[8*n-5]-2)` -/
def P8095040035395442398.Spec : Prop :=
  ∀ n, P8095040035395442398.a n = A007520 (n + 1)

end A007520

/-! ## A007520.P1529481798339303074

`or(1, p?[a(n-1)+8])` with `a(0)=3`
-/

namespace A007520.P1529481798339303074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) + 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A007520.P1529481798339303074

namespace A007520

/-- `or(1, p?[a(n-1)+8])` -/
def P1529481798339303074.Spec : Prop :=
  ∀ n, (P1529481798339303074.a n : ℤ) = A007520 (n + 1)

end A007520

/-! ## A007520.P1345759882619238000

`2+A186298(n+1)`
-/

namespace A007520.P1345759882619238000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + A186298 (n + 1)

end

end A007520.P1345759882619238000

namespace A007520

/-- `2+A186298(n+1)` -/
def P1345759882619238000.Spec : Prop :=
  ∀ n, P1345759882619238000.a n = A007520 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1345759882619238000.correct : P1345759882619238000.Spec := by
  intro n
  simp only [A007520, Nat.add_sub_cancel, A007520.P1345759882619238000.a, A007520.P9970468352635506010.f1, A007520.P9970468352635506010.a, A186298, A186298.P971007839183561830.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007520

/-! ## A007520.P3041808117875765026

`A186297(n+1)+A186296(n+1)`
-/

namespace A007520.P3041808117875765026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186297 (n + 1) + A186296 (n + 1)

end

end A007520.P3041808117875765026

namespace A007520

/-- `A186297(n+1)+A186296(n+1)` -/
def P3041808117875765026.Spec : Prop :=
  ∀ n, P3041808117875765026.a n = A007520 (n + 1)

end A007520

/-! ## A007520.P10511741988962848067

`A022763(n+1)-A007521(n+1)`
-/

namespace A007520.P10511741988962848067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022763 (n + 1) - A007521 (n + 1)

end

end A007520.P10511741988962848067

namespace A007520

/-- `A022763(n+1)-A007521(n+1)` -/
def P10511741988962848067.Spec : Prop :=
  ∀ n, P10511741988962848067.a n = A007520 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10511741988962848067.correct : P10511741988962848067.Spec := by
  intro n
  simp only [A007520, Nat.add_sub_cancel, A007520.P10511741988962848067.a, A007520.P9970468352635506010.f1, A007520.P9970468352635506010.a, A007521, A007521.P14403399304509421067.f1, A007521.P14403399304509421067.a, A022763, A022763.P11171846536189561779.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007520

/-! ## A007520.P17254755480284555009

`A045339(2+n)`
-/

namespace A007520.P17254755480284555009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045339 (2 + n)

end

end A007520.P17254755480284555009

namespace A007520

/-- `A045339(2+n)` -/
def P17254755480284555009.Spec : Prop :=
  ∀ n, P17254755480284555009.a n = A007520 (n + 1)

end A007520

/-! ## A007520.P4991655850591758957

`A022763(n+1)-A045366(n+2)`
-/

namespace A007520.P4991655850591758957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022763 (n + 1) - A045366 (n + 2)

end

end A007520.P4991655850591758957

namespace A007520

/-- `A022763(n+1)-A045366(n+2)` -/
def P4991655850591758957.Spec : Prop :=
  ∀ n, P4991655850591758957.a n = A007520 (n + 1)

end A007520

/-! ## A007520.P18147106573819261862

`∩[A192717(n+1), A380525(n+1)]`
-/

namespace A007520.P18147106573819261862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192717 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380525 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007520.P18147106573819261862

namespace A007520

/-- `∩[A192717(n+1), A380525(n+1)]` -/
def P18147106573819261862.Spec : Prop :=
  ∀ n, (P18147106573819261862.a n : ℤ) = A007520 (n + 1)

end A007520

/-! ## A007520.P15402041636868381594

`∩[A040116(n+1), A004626(n+1)]`
-/

namespace A007520.P15402041636868381594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040116 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004626 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007520.P15402041636868381594

namespace A007520

/-- `∩[A040116(n+1), A004626(n+1)]` -/
def P15402041636868381594.Spec : Prop :=
  ∀ n, (P15402041636868381594.a n : ℤ) = A007520 (n + 1)

end A007520

/-! ## A007520.P235257323083621561

`∩[A192717(n+1), A339907(n+1)]`
-/

namespace A007520.P235257323083621561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192717 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339907 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007520.P235257323083621561

namespace A007520

/-- `∩[A192717(n+1), A339907(n+1)]` -/
def P235257323083621561.Spec : Prop :=
  ∀ n, (P235257323083621561.a n : ℤ) = A007520 (n + 1)

end A007520

/-! ## A007520.P16908438536831221670

`∩[A332446(n+1), A339907(n+1)]`
-/

namespace A007520.P16908438536831221670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332446 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339907 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007520.P16908438536831221670

namespace A007520

/-- `∩[A332446(n+1), A339907(n+1)]` -/
def P16908438536831221670.Spec : Prop :=
  ∀ n, (P16908438536831221670.a n : ℤ) = A007520 (n + 1)

end A007520

/-! ## A007520.P3655641224999049523

`∩[A000040(n+1), A004626(n+1)]`
-/

namespace A007520.P3655641224999049523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004626 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007520.P3655641224999049523

namespace A007520

/-- `∩[A000040(n+1), A004626(n+1)]` -/
def P3655641224999049523.Spec : Prop :=
  ∀ n, (P3655641224999049523.a n : ℤ) = A007520 (n + 1)

end A007520

/-! ## A007520.P3506200855401051964

`∩[A004626(n+1), A093515(n+1)]`
-/

namespace A007520.P3506200855401051964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093515 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007520.P3506200855401051964

namespace A007520

/-- `∩[A004626(n+1), A093515(n+1)]` -/
def P3506200855401051964.Spec : Prop :=
  ∀ n, (P3506200855401051964.a n : ℤ) = A007520 (n + 1)

end A007520

/-! ## A007520.P15547902021481354324

`∩[A000040(n+1), A192717(n+1)]`
-/

namespace A007520.P15547902021481354324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192717 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007520.P15547902021481354324

namespace A007520

/-- `∩[A000040(n+1), A192717(n+1)]` -/
def P15547902021481354324.Spec : Prop :=
  ∀ n, (P15547902021481354324.a n : ℤ) = A007520 (n + 1)

end A007520

/-! ## A007520.P8811648685128148040

`∩[A000040(n+1), A332446(n+1)]`
-/

namespace A007520.P8811648685128148040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332446 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007520.P8811648685128148040

namespace A007520

/-- `∩[A000040(n+1), A332446(n+1)]` -/
def P8811648685128148040.Spec : Prop :=
  ∀ n, (P8811648685128148040.a n : ℤ) = A007520 (n + 1)

end A007520

/-! ## A007520.P14600927904208247608

`filter[A332446(n+1), A324290(#)]`
-/

namespace A007520.P14600927904208247608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332446 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A324290 (f1 j).toNat = 1) n)

end

end A007520.P14600927904208247608

namespace A007520

/-- `filter[A332446(n+1), A324290(#)]` -/
def P14600927904208247608.Spec : Prop :=
  ∀ n, P14600927904208247608.a n = A007520 (n + 1)

end A007520

/-! ## A007520.P10609662874012147085

`∩[A192717(n+1), A222030(n)]`
-/

namespace A007520.P10609662874012147085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192717 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222030 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007520.P10609662874012147085

namespace A007520

/-- `∩[A192717(n+1), A222030(n)]` -/
def P10609662874012147085.Spec : Prop :=
  ∀ n, (P10609662874012147085.a n : ℤ) = A007520 (n + 1)

end A007520

/-! ## A007520.P8972938114471384338

`∩[A003629(n+1), A120127(n+1)]`
-/

namespace A007520.P8972938114471384338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003629 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120127 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007520.P8972938114471384338

namespace A007520

/-- `∩[A003629(n+1), A120127(n+1)]` -/
def P8972938114471384338.Spec : Prop :=
  ∀ n, (P8972938114471384338.a n : ℤ) = A007520 (n + 1)

end A007520

/-!
# A007521: Primes of the form 8k + 5.

The programs for A007521, the canonical program `A007521.P14403399304509421067` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007521 has offset 1).

The definition of A007521 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A007521.anchor (n : ℕ) (hn : 1 ≤ n) : A007521 n = (Nat.nth (fun p => p.Prime ∧ p % 8 = 5) (n - 1) : ℤ)` in `Proof.A007.A007521`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A007521.P14403399304509421067

`p?[8*n-3]`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007521

/-- `p?[8*n-3]` -/
def P14403399304509421067.Spec : Prop :=
  ∀ n, P14403399304509421067.a n = A007521 (n + 1)

theorem P14403399304509421067.correct : P14403399304509421067.Spec := by
  intro n
  simp only [A007521, Nat.add_sub_cancel]

end A007521

/-! ## A007521.P9943889290346901008

`2*floor(p?[8*n+5]/2)+1`
-/

namespace A007521.P9943889290346901008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℚ) / 2⌋ + 1

end

end A007521.P9943889290346901008

namespace A007521

/-- `2*floor(p?[8*n+5]/2)+1` -/
def P9943889290346901008.Spec : Prop :=
  ∀ n, P9943889290346901008.a n = A007521 (n + 1)

end A007521

/-! ## A007521.P10554920516341108202

`A186301(1+n)+2`
-/

namespace A007521.P10554920516341108202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186301 (1 + n) + 2

end

end A007521.P10554920516341108202

namespace A007521

/-- `A186301(1+n)+2` -/
def P10554920516341108202.Spec : Prop :=
  ∀ n, P10554920516341108202.a n = A007521 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10554920516341108202.correct : P10554920516341108202.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007521] [A007521.P10554920516341108202.a, A007521.P14403399304509421067.f1, A007521.P14403399304509421067.a] [A186301, A186301.P7683703900443366685.a]

end A007521

/-! ## A007521.P11739145391553952576

`2*A186299(n+1)+1`
-/

namespace A007521.P11739145391553952576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A186299 (n + 1) + 1

end

end A007521.P11739145391553952576

namespace A007521

/-- `2*A186299(n+1)+1` -/
def P11739145391553952576.Spec : Prop :=
  ∀ n, P11739145391553952576.a n = A007521 (n + 1)

end A007521

/-! ## A007521.P13534453274430087048

`2*A186300(n+1)-1`
-/

namespace A007521.P13534453274430087048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A186300 (n + 1) - 1

end

end A007521.P13534453274430087048

namespace A007521

/-- `2*A186300(n+1)-1` -/
def P13534453274430087048.Spec : Prop :=
  ∀ n, P13534453274430087048.a n = A007521 (n + 1)

end A007521

/-! ## A007521.P12290813983952733340

`4*(2*A005125(n+1)-1)+1`
-/

namespace A007521.P12290813983952733340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (2 * A005125 (n + 1) - 1) + 1

end

end A007521.P12290813983952733340

namespace A007521

/-- `4*(2*A005125(n+1)-1)+1` -/
def P12290813983952733340.Spec : Prop :=
  ∀ n, P12290813983952733340.a n = A007521 (n + 1)

end A007521

/-! ## A007521.P1061047723358023609

`A186300(n+1)+A186299(n+1)`
-/

namespace A007521.P1061047723358023609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186300 (n + 1) + A186299 (n + 1)

end

end A007521.P1061047723358023609

namespace A007521

/-- `A186300(n+1)+A186299(n+1)` -/
def P1061047723358023609.Spec : Prop :=
  ∀ n, P1061047723358023609.a n = A007521 (n + 1)

end A007521

/-! ## A007521.P829196938174270795

`A022763(n+1)-A007520(n+1)`
-/

namespace A007521.P829196938174270795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022763 (n + 1) - A007520 (n + 1)

end

end A007521.P829196938174270795

namespace A007521

/-- `A022763(n+1)-A007520(n+1)` -/
def P829196938174270795.Spec : Prop :=
  ∀ n, P829196938174270795.a n = A007521 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P829196938174270795.correct : P829196938174270795.Spec := by
  intro n
  simp only [A007521, Nat.add_sub_cancel, A007521.P829196938174270795.a, A007521.P14403399304509421067.f1, A007521.P14403399304509421067.a, A007520, A007520.P9970468352635506010.f1, A007520.P9970468352635506010.a, A022763, A022763.P11171846536189561779.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007521

/-! ## A007521.P9989381645422352540

`A230076(n+1)+A230076(n+1)+A186300(n+1)`
-/

namespace A007521.P9989381645422352540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230076 (n + 1) + (A230076 (n + 1) + A186300 (n + 1))

end

end A007521.P9989381645422352540

namespace A007521

/-- `A230076(n+1)+A230076(n+1)+A186300(n+1)` -/
def P9989381645422352540.Spec : Prop :=
  ∀ n, P9989381645422352540.a n = A007521 (n + 1)

end A007521

/-! ## A007521.P17612906566141957562

`A045366(2+n)`
-/

namespace A007521.P17612906566141957562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045366 (2 + n)

end

end A007521.P17612906566141957562

namespace A007521

/-- `A045366(2+n)` -/
def P17612906566141957562.Spec : Prop :=
  ∀ n, P17612906566141957562.a n = A007521 (n + 1)

end A007521

/-! ## A007521.P16046529516375106052

`A022763(n+1)-A045339(n+2)`
-/

namespace A007521.P16046529516375106052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022763 (n + 1) - A045339 (n + 2)

end

end A007521.P16046529516375106052

namespace A007521

/-- `A022763(n+1)-A045339(n+2)` -/
def P16046529516375106052.Spec : Prop :=
  ∀ n, P16046529516375106052.a n = A007521 (n + 1)

end A007521

/-! ## A007521.P12123509332223402243

`∩[A002144(n+1), A004627(n+1)]`
-/

namespace A007521.P12123509332223402243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004627 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007521.P12123509332223402243

namespace A007521

/-- `∩[A002144(n+1), A004627(n+1)]` -/
def P12123509332223402243.Spec : Prop :=
  ∀ n, (P12123509332223402243.a n : ℤ) = A007521 (n + 1)

end A007521

/-! ## A007521.P6681886854244116515

`∩[A002313(n+1), A004627(n+1)]`
-/

namespace A007521.P6681886854244116515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004627 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007521.P6681886854244116515

namespace A007521

/-- `∩[A002313(n+1), A004627(n+1)]` -/
def P6681886854244116515.Spec : Prop :=
  ∀ n, (P6681886854244116515.a n : ℤ) = A007521 (n + 1)

end A007521

/-! ## A007521.P8004841287961289441

`∩[A002144(n+1), A003628(n+1)]`
-/

namespace A007521.P8004841287961289441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003628 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007521.P8004841287961289441

namespace A007521

/-- `∩[A002144(n+1), A003628(n+1)]` -/
def P8004841287961289441.Spec : Prop :=
  ∀ n, (P8004841287961289441.a n : ℤ) = A007521 (n + 1)

end A007521

/-! ## A007521.P4564152381366592479

`∩[A002313(n+1), A003628(n+1)]`
-/

namespace A007521.P4564152381366592479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003628 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007521.P4564152381366592479

namespace A007521

/-- `∩[A002313(n+1), A003628(n+1)]` -/
def P4564152381366592479.Spec : Prop :=
  ∀ n, (P4564152381366592479.a n : ℤ) = A007521 (n + 1)

end A007521

/-! ## A007521.P15381755989898113879

`∩[A003628(n+1), A004627(n+1)]`
-/

namespace A007521.P15381755989898113879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003628 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004627 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007521.P15381755989898113879

namespace A007521

/-- `∩[A003628(n+1), A004627(n+1)]` -/
def P15381755989898113879.Spec : Prop :=
  ∀ n, (P15381755989898113879.a n : ℤ) = A007521 (n + 1)

end A007521

/-! ## A007521.P2435738947563128590

`∩[A045355(n+1), A002144(n+1)]`
-/

namespace A007521.P2435738947563128590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045355 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007521.P2435738947563128590

namespace A007521

/-- `∩[A045355(n+1), A002144(n+1)]` -/
def P2435738947563128590.Spec : Prop :=
  ∀ n, (P2435738947563128590.a n : ℤ) = A007521 (n + 1)

end A007521

/-! ## A007521.P11972956005885868695

`A339900(2+4*n)`
-/

namespace A007521.P11972956005885868695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339900 (2 + 4 * n)

end

end A007521.P11972956005885868695

namespace A007521

/-- `A339900(2+4*n)` -/
def P11972956005885868695.Spec : Prop :=
  ∀ n, P11972956005885868695.a n = A007521 (n + 1)

end A007521

/-! ## A007521.P8491072555684408395

`∩[A002144(n+1), A003629(n+1)]`
-/

namespace A007521.P8491072555684408395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003629 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007521.P8491072555684408395

namespace A007521

/-- `∩[A002144(n+1), A003629(n+1)]` -/
def P8491072555684408395.Spec : Prop :=
  ∀ n, (P8491072555684408395.a n : ℤ) = A007521 (n + 1)

end A007521

/-! ## A007521.P341241194124090370

`∩[A002313(n+1), A003629(n+1)]`
-/

namespace A007521.P341241194124090370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003629 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007521.P341241194124090370

namespace A007521

/-- `∩[A002313(n+1), A003629(n+1)]` -/
def P341241194124090370.Spec : Prop :=
  ∀ n, (P341241194124090370.a n : ℤ) = A007521 (n + 1)

end A007521

/-!
# A007522: Primes of the form 8*k+7, that is, primes congruent to -1 mod 8.

The programs for A007522, the canonical program `A007522.P292576302828348404` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007522 has offset 1).

The definition of A007522 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A007522.anchor (n : ℕ) (hn : 1 ≤ n) : A007522 n = (Nat.nth (fun p => p.Prime ∧ p % 8 = 7) (n - 1) : ℤ)` in `Proof.A007.A007522`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A007522.P18265166377908072389

`7+8*A139487(n+1)`
-/

namespace A007522.P18265166377908072389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 + 8 * A139487 (n + 1)

end

end A007522.P18265166377908072389

namespace A007522

/-- `7+8*A139487(n+1)` -/
def P18265166377908072389.Spec : Prop :=
  ∀ n, P18265166377908072389.a n = A007522 (n + 1)

end A007522

/-! ## A007522.P292576302828348404

`p?[8*n-1]`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007522

/-- `p?[8*n-1]` -/
def P292576302828348404.Spec : Prop :=
  ∀ n, P292576302828348404.a n = A007522 (n + 1)

theorem P292576302828348404.correct : P292576302828348404.Spec := by
  intro n
  simp only [A007522, Nat.add_sub_cancel]

end A007522

/-! ## A007522.P16829606547879646627

`or(1, p?[8*n+7])`
-/

namespace A007522.P16829606547879646627
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n + 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A007522.P16829606547879646627

namespace A007522

/-- `or(1, p?[8*n+7])` -/
def P16829606547879646627.Spec : Prop :=
  ∀ n, (P16829606547879646627.a n : ℤ) = A007522 (n + 1)

end A007522

/-! ## A007522.P3292135722462338782

`A186304(n+1)+2`
-/

namespace A007522.P3292135722462338782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186304 (n + 1) + 2

end

end A007522.P3292135722462338782

namespace A007522

/-- `A186304(n+1)+2` -/
def P3292135722462338782.Spec : Prop :=
  ∀ n, P3292135722462338782.a n = A007522 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3292135722462338782.correct : P3292135722462338782.Spec := by
  intro n
  simp only [A007522, Nat.add_sub_cancel, A007522.P3292135722462338782.a, A007522.P292576302828348404.f1, A007522.P292576302828348404.a, A186304, A186304.P15915226160515621966.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007522

/-! ## A007522.P12389085424402278137

`A178389(n+1)/3`
-/

namespace A007522.P12389085424402278137
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A178389 (n + 1) : ℚ) / 3

end

end A007522.P12389085424402278137

namespace A007522

/-- `A178389(n+1)/3` -/
def P12389085424402278137.Spec : Prop :=
  ∀ n, P12389085424402278137.a n = (A007522 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12389085424402278137.correct : P12389085424402278137.Spec := by
  intro n
  simp only [A007522, Nat.add_sub_cancel, A007522.P12389085424402278137.a, A007522.P292576302828348404.f1, A007522.P292576302828348404.a, A178389, A178389.P4315006235003171408.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007522

/-! ## A007522.P16460666950465847097

`2*A186302(n+1)+1`
-/

namespace A007522.P16460666950465847097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A186302 (n + 1) + 1

end

end A007522.P16460666950465847097

namespace A007522

/-- `2*A186302(n+1)+1` -/
def P16460666950465847097.Spec : Prop :=
  ∀ n, P16460666950465847097.a n = A007522 (n + 1)

end A007522

/-! ## A007522.P10746142635237167172

`2*A186303(n+1)-1`
-/

namespace A007522.P10746142635237167172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A186303 (n + 1) - 1

end

end A007522.P10746142635237167172

namespace A007522

/-- `2*A186303(n+1)-1` -/
def P10746142635237167172.Spec : Prop :=
  ∀ n, P10746142635237167172.a n = A007522 (n + 1)

end A007522

/-! ## A007522.P10310127218373115436

`2*4*A005122(n+1)-1`
-/

namespace A007522.P10310127218373115436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (4 * A005122 (n + 1)) - 1

end

end A007522.P10310127218373115436

namespace A007522

/-- `2*4*A005122(n+1)-1` -/
def P10310127218373115436.Spec : Prop :=
  ∀ n, P10310127218373115436.a n = A007522 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10310127218373115436.correct : P10310127218373115436.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007522] [A007522.P10310127218373115436.a, A007522.P292576302828348404.f1, A007522.P292576302828348404.a] [A005122, A005122.P2819458909718632145.f1, A005122.P2819458909718632145.a]

end A007522

/-! ## A007522.P6311865548250990585

`A186303(n+1)+A186302(n+1)`
-/

namespace A007522.P6311865548250990585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186303 (n + 1) + A186302 (n + 1)

end

end A007522.P6311865548250990585

namespace A007522

/-- `A186303(n+1)+A186302(n+1)` -/
def P6311865548250990585.Spec : Prop :=
  ∀ n, P6311865548250990585.a n = A007522 (n + 1)

end A007522

/-! ## A007522.P4119381601955137131

`A022761(n+1)-A007519(n+1)`
-/

namespace A007522.P4119381601955137131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022761 (n + 1) - A007519 (n + 1)

end

end A007522.P4119381601955137131

namespace A007522

/-- `A022761(n+1)-A007519(n+1)` -/
def P4119381601955137131.Spec : Prop :=
  ∀ n, P4119381601955137131.a n = A007522 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4119381601955137131.correct : P4119381601955137131.Spec := by
  intro n
  simp only [A007522, Nat.add_sub_cancel, A007522.P4119381601955137131.a, A007522.P292576302828348404.f1, A007522.P292576302828348404.a, A007519, A007519.P11660314281699166777.f1, A007519.P11660314281699166777.a, A022761, A022761.P14430388532223490867.f1, A022761.P14430388532223490867.f2, A022761.P14430388532223490867.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007522

/-! ## A007522.P14495008778859482460

`A045382(2+n)`
-/

namespace A007522.P14495008778859482460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045382 (2 + n)

end

end A007522.P14495008778859482460

namespace A007522

/-- `A045382(2+n)` -/
def P14495008778859482460.Spec : Prop :=
  ∀ n, P14495008778859482460.a n = A007522 (n + 1)

end A007522

/-! ## A007522.P9180292798344222217

`A094712(A133043(n+1))`
-/

namespace A007522.P9180292798344222217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094712 (A133043 (n + 1)).toNat

end

end A007522.P9180292798344222217

namespace A007522

/-- `A094712(A133043(n+1))` -/
def P9180292798344222217.Spec : Prop :=
  ∀ n, P9180292798344222217.a n = A007522 (n + 1)

end A007522

/-! ## A007522.P12461285111085891629

`A065908(n+1)+A065907(n+1)`
-/

namespace A007522.P12461285111085891629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065908 (n + 1) + A065907 (n + 1)

end

end A007522.P12461285111085891629

namespace A007522

/-- `A065908(n+1)+A065907(n+1)` -/
def P12461285111085891629.Spec : Prop :=
  ∀ n, P12461285111085891629.a n = A007522 (n + 1)

end A007522

/-! ## A007522.P12046078426829406573

`∩[A130073(n+2), A261246(n+2)]`
-/

namespace A007522.P12046078426829406573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130073 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261246 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007522.P12046078426829406573

namespace A007522

/-- `∩[A130073(n+2), A261246(n+2)]` -/
def P12046078426829406573.Spec : Prop :=
  ∀ n, (P12046078426829406573.a n : ℤ) = A007522 (n + 1)

end A007522

/-! ## A007522.P6396329273355581586

`record[A006530(8*n+7)]`
-/

namespace A007522.P6396329273355581586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (8 * n + 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A007522.P6396329273355581586

namespace A007522

/-- `record[A006530(8*n+7)]` -/
def P6396329273355581586.Spec : Prop :=
  ∀ n, P6396329273355581586.a n = A007522 (n + 1)

end A007522

/-! ## A007522.P9597553924058745674

`record[A020639(8*n+7)]`
-/

namespace A007522.P9597553924058745674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (8 * n + 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A007522.P9597553924058745674

namespace A007522

/-- `record[A020639(8*n+7)]` -/
def P9597553924058745674.Spec : Prop :=
  ∀ n, P9597553924058745674.a n = A007522 (n + 1)

end A007522

/-! ## A007522.P1978601649334121066

`filter[A004628(n+1), A010051(#)]`
-/

namespace A007522.P1978601649334121066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004628 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A007522.P1978601649334121066

namespace A007522

/-- `filter[A004628(n+1), A010051(#)]` -/
def P1978601649334121066.Spec : Prop :=
  ∀ n, P1978601649334121066.a n = A007522 (n + 1)

end A007522

/-! ## A007522.P4361299202593801174

`filter[A014663(n+1), A359152(#)]`
-/

namespace A007522.P4361299202593801174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014663 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359152 (f1 j).toNat = 1) n)

end

end A007522.P4361299202593801174

namespace A007522

/-- `filter[A014663(n+1), A359152(#)]` -/
def P4361299202593801174.Spec : Prop :=
  ∀ n, P4361299202593801174.a n = A007522 (n + 1)

end A007522

/-! ## A007522.P4158781978632863423

`filter[A004628(n+1), A379969(#)]`
-/

namespace A007522.P4158781978632863423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004628 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379969 (f1 j).toNat = 1) n)

end

end A007522.P4158781978632863423

namespace A007522

/-- `filter[A004628(n+1), A379969(#)]` -/
def P4158781978632863423.Spec : Prop :=
  ∀ n, P4158781978632863423.a n = A007522 (n + 1)

end A007522

/-! ## A007522.P13149122065980100830

`∩[A004628(n+1), A231878(n+1)]`
-/

namespace A007522.P13149122065980100830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004628 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231878 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007522.P13149122065980100830

namespace A007522

/-- `∩[A004628(n+1), A231878(n+1)]` -/
def P13149122065980100830.Spec : Prop :=
  ∀ n, (P13149122065980100830.a n : ℤ) = A007522 (n + 1)

end A007522

/-!
# A007523: Primes in A092845 (decimal expansion of Pi written backwards).

The programs for A007523, there is no canonical definition to state claims against.
-/

/-! ## A007523.P10666445892705040987

`A092845(A282183(n+1)-1)`
-/

namespace A007523.P10666445892705040987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092845 (A282183 (n + 1) - 1).toNat

end

end A007523.P10666445892705040987

/-! ## A007523.P11469029012175570847

`A092845(3*n)%A011557(A282183(n+1))`
-/

namespace A007523.P11469029012175570847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A092845 (3 * n)) (A011557 (A282183 (n + 1)).toNat)

end

end A007523.P11469029012175570847

/-!
# A007524: Decimal expansion of log_10(2).

The programs for A007524, there is no canonical definition to state claims against.
-/

/-! ## A007524.P1844798456532434317

`A155522(n+1)`
-/

namespace A007524.P1844798456532434317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155522 (n + 1 + 1)

end

end A007524.P1844798456532434317

/-! ## A007524.P2472401546439184796

`9-A153268(n)`
-/

namespace A007524.P2472401546439184796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A153268 n

end

end A007524.P2472401546439184796

/-! ## A007524.P7291846516737283136

`A155522(n)-Δ[-A155522(n)]`
-/

namespace A007524.P7291846516737283136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A155522 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155522 (n + 1) - (f1 (n + 1) - f1 n)

end

end A007524.P7291846516737283136

/-!
# A007526: a(n) = n*(a(n-1) + 1), a(0) = 0.

The programs for A007526, the canonical program `A007526.P5708673910196540201` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007526 has offset 0).

The definition of A007526 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(a(n-1)+1)` (program `A007526.P5708673910196540201`, by `A007526.P5708673910196540201.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A007526.P7716584723429028348

`n*(1+a(n-1))` with `a(0)=0`
-/

namespace A007526.P7716584723429028348
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  n * (1 + a (n - 1))

end

end A007526.P7716584723429028348

namespace A007526

/-- `n*(1+a(n-1))` -/
def P7716584723429028348.Spec : Prop :=
  ∀ n, (P7716584723429028348.a n : ℤ) = A007526 n

/-- Found by the tactic `unfold_ring`. -/
theorem P7716584723429028348.correct : P7716584723429028348.Spec := by
  intro n
  simp only [A007526, Nat.add_sub_cancel, A007526.P7716584723429028348.a, A007526.P5708673910196540201.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A007526

/-! ## A007526.P5708673910196540201

`n*(a(n-1)+1)` with `a(0)=0`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007526

/-- `n*(a(n-1)+1)` -/
def P5708673910196540201.Spec : Prop :=
  ∀ n, (P5708673910196540201.a n : ℤ) = A007526 n

theorem P5708673910196540201.correct : P5708673910196540201.Spec := by
  intro n
  simp only [A007526]

end A007526

/-! ## A007526.P16757924426773492657

`∑{#}[n-1, n!/#!]`
-/

namespace A007526.P16757924426773492657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.factorial n : ℚ) / (Nat.factorial k : ℚ)

end

end A007526.P16757924426773492657

namespace A007526

/-- `∑{#}[n-1, n!/#!]` -/
def P16757924426773492657.Spec : Prop :=
  ∀ n, P16757924426773492657.a n = (A007526 n : ℚ)

end A007526

/-! ## A007526.P18416502157132427858

`∑{#}[n-1, (#+1)!*C(n, #+1)]`
-/

namespace A007526.P18416502157132427858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.factorial (k + 1) * Nat.choose n (k + 1)

end

end A007526.P18416502157132427858

namespace A007526

/-- `∑{#}[n-1, (#+1)!*C(n, #+1)]` -/
def P18416502157132427858.Spec : Prop :=
  ∀ n, (P18416502157132427858.a n : ℤ) = A007526 n

end A007526

/-! ## A007526.P14273033607382623457

`A000522(n)-1`
-/

namespace A007526.P14273033607382623457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000522 n - 1

end

end A007526.P14273033607382623457

namespace A007526

/-- `A000522(n)-1` -/
def P14273033607382623457.Spec : Prop :=
  ∀ n, P14273033607382623457.a n = A007526 n

end A007526

/-! ## A007526.P13385898572610763026

`∑{#}[n-1, A008279(C(n+1, 2)+#+1)]`
-/

namespace A007526.P13385898572610763026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A008279 (Nat.choose (n + 1) 2 + (k + 1))

end

end A007526.P13385898572610763026

namespace A007526

/-- `∑{#}[n-1, A008279(C(n+1, 2)+#+1)]` -/
def P13385898572610763026.Spec : Prop :=
  ∀ n, P13385898572610763026.a n = A007526 n

end A007526

/-! ## A007526.P15444336931882494795

`n!*∑[n/n!]`
-/

namespace A007526.P15444336931882494795
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Nat.factorial n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A007526.P15444336931882494795

namespace A007526

/-- `n!*∑[n/n!]` -/
def P15444336931882494795.Spec : Prop :=
  ∀ n, P15444336931882494795.a n = (A007526 n : ℚ)

end A007526

/-! ## A007526.P7707492898527826484

`lcm(n, a(n-1))+n` with `a(0)=0`
-/

namespace A007526.P7707492898527826484
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.lcm n (a (n - 1)) + n

end

end A007526.P7707492898527826484

namespace A007526

/-- `lcm(n, a(n-1))+n` -/
def P7707492898527826484.Spec : Prop :=
  ∀ n, (P7707492898527826484.a n : ℤ) = A007526 n

end A007526

/-! ## A007526.P2499154172222062252

`∑{#}[n, n!/#!*#]`
-/

namespace A007526.P2499154172222062252
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.factorial n : ℚ) / (Nat.factorial k : ℚ) * (k : ℚ)

end

end A007526.P2499154172222062252

namespace A007526

/-- `∑{#}[n, n!/#!*#]` -/
def P2499154172222062252.Spec : Prop :=
  ∀ n, P2499154172222062252.a n = (A007526 n : ℚ)

end A007526

/-! ## A007526.P9239406776239577347

`n*(1-floor(-a(n-1)))` with `a(0)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A007526.P9239406776239577347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n : ℤ) * (1 - (-a (n - 1)))

end

end A007526.P9239406776239577347

namespace A007526

/-- `n*(1-floor(-a(n-1)))` -/
def P9239406776239577347.Spec : Prop :=
  ∀ n, P9239406776239577347.a n = A007526 n

end A007526

/-!
# A007527: Numbers that are not the sum of 4 hexagonal numbers.

The programs for A007527, there is no canonical definition to state claims against.
-/

/-! ## A007527.P11586992879674923037

`lt[4, A338479(n+1)]+1`
-/

namespace A007527.P11586992879674923037
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338479 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A007527.P11586992879674923037

/-! ## A007527.P17571700073626720132

`lt[4, A338479(A028310(n))]`
-/

namespace A007527.P17571700073626720132
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338479 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A007527.P17571700073626720132

/-! ## A007527.P947782873454317867

`A020725(lt[4, A338479(n+1)])`
-/

namespace A007527.P947782873454317867
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338479 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A007527.P947782873454317867

/-! ## A007527.P1435114988101949880

`A114637(lt[4, A338479(n+1)])`
-/

namespace A007527.P1435114988101949880
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338479 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114637 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A007527.P1435114988101949880

/-! ## A007527.P4478718895509260124

`lt[4, A338479(A233583(n+1))]`
-/

namespace A007527.P4478718895509260124
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338479 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A007527.P4478718895509260124

/-!
# A007528: Primes of the form 6k-1.

The programs for A007528, the canonical program `A007528.P3292322913023880558` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007528 has offset 1).

The definition of A007528 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A007528.anchor (n : ℕ) (hn : 1 ≤ n) : A007528 n = (Nat.nth (fun p => p.Prime ∧ p % 6 = 5) (n - 1) : ℤ)` in `Proof.A007.A007528`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A007528.P3292322913023880558

`p?[3*n+5]`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007528

/-- `p?[3*n+5]` -/
def P3292322913023880558.Spec : Prop :=
  ∀ n, (P3292322913023880558.a n : ℤ) = A007528 (n + 1)

theorem P3292322913023880558.correct : P3292322913023880558.Spec := by
  intro n
  simp only [A007528, Nat.add_sub_cancel]

end A007528

/-! ## A007528.P3555617704017200051

`or(1, p?[a(n-1)+3])` with `a(0)=5`
-/

namespace A007528.P3555617704017200051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [5] fun n f1 =>
  f1 (n - 1) + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A007528.P3555617704017200051

namespace A007528

/-- `or(1, p?[a(n-1)+3])` -/
def P3555617704017200051.Spec : Prop :=
  ∀ n, (P3555617704017200051.a n : ℤ) = A007528 (n + 1)

end A007528

/-! ## A007528.P1168436922286600079

`A358548(n+1)+A003627(n+1)`
-/

namespace A007528.P1168436922286600079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358548 (n + 1) + A003627 (n + 1)

end

end A007528.P1168436922286600079

namespace A007528

/-- `A358548(n+1)+A003627(n+1)` -/
def P1168436922286600079.Spec : Prop :=
  ∀ n, P1168436922286600079.a n = A007528 (n + 1)

end A007528

/-! ## A007528.P17360389600384259010

`A022759(n+1)-A002476(n+1)`
-/

namespace A007528.P17360389600384259010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022759 (n + 1) - A002476 (n + 1)

end

end A007528.P17360389600384259010

namespace A007528

/-- `A022759(n+1)-A002476(n+1)` -/
def P17360389600384259010.Spec : Prop :=
  ∀ n, P17360389600384259010.a n = A007528 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17360389600384259010.correct : P17360389600384259010.Spec := by
  intro n
  simp only [A007528, Nat.add_sub_cancel, A007528.P17360389600384259010.a, A007528.P3292322913023880558.f1, A007528.P3292322913023880558.a, A002476, A002476.P3741233015524542667.a, A022759, A022759.P8203283099031169534.a, A024899, A024899.P11131069468405382956.a, A153218, A153218.P3785772997736358194.f1, A153218.P3785772997736358194.f2, A153218.P3785772997736358194.a, A245838, A245838.P8667444233947326687.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007528

/-! ## A007528.P10105633660306585728

`A048629(n+1)/A002476(n+1)`
-/

namespace A007528.P10105633660306585728
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048629 (n + 1) : ℚ) / (A002476 (n + 1) : ℚ)

end

end A007528.P10105633660306585728

namespace A007528

/-- `A048629(n+1)/A002476(n+1)` -/
def P10105633660306585728.Spec : Prop :=
  ∀ n, P10105633660306585728.a n = (A007528 (n + 1) : ℚ)

end A007528

/-! ## A007528.P3451597843311817506

`A003627(2+n)`
-/

namespace A007528.P3451597843311817506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003627 (2 + n)

end

end A007528.P3451597843311817506

namespace A007528

/-- `A003627(2+n)` -/
def P3451597843311817506.Spec : Prop :=
  ∀ n, P3451597843311817506.a n = A007528 (n + 1)

end A007528

/-! ## A007528.P15000546366809411075

`A045410(2+n)`
-/

namespace A007528.P15000546366809411075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045410 (2 + n)

end

end A007528.P15000546366809411075

namespace A007528

/-- `A045410(2+n)` -/
def P15000546366809411075.Spec : Prop :=
  ∀ n, P15000546366809411075.a n = A007528 (n + 1)

end A007528

/-! ## A007528.P3443807365297769168

`Δ[A172188(n+1)]`
-/

namespace A007528.P3443807365297769168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172188 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A007528.P3443807365297769168

namespace A007528

/-- `Δ[A172188(n+1)]` -/
def P3443807365297769168.Spec : Prop :=
  ∀ n, P3443807365297769168.a n = A007528 (n + 1)

end A007528

/-! ## A007528.P5687914769520531743

`A112774(n+2)/2`
-/

namespace A007528.P5687914769520531743
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A112774 (n + 2) : ℚ) / 2

end

end A007528.P5687914769520531743

namespace A007528

/-- `A112774(n+2)/2` -/
def P5687914769520531743.Spec : Prop :=
  ∀ n, P5687914769520531743.a n = (A007528 (n + 1) : ℚ)

end A007528

/-! ## A007528.P16167267078401664584

`ceil(sqrt(A301812(n+2)))`
-/

namespace A007528.P16167267078401664584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A301812 (n + 2) : ℝ)⌉

end

end A007528.P16167267078401664584

namespace A007528

/-- `ceil(sqrt(A301812(n+2)))` -/
def P16167267078401664584.Spec : Prop :=
  ∀ n, P16167267078401664584.a n = A007528 (n + 1)

end A007528

/-! ## A007528.P14501244820364631607

`A056955(A065475(n+1))`
-/

namespace A007528.P14501244820364631607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056955 (A065475 (n + 1)).toNat

end

end A007528.P14501244820364631607

namespace A007528

/-- `A056955(A065475(n+1))` -/
def P14501244820364631607.Spec : Prop :=
  ∀ n, P14501244820364631607.a n = A007528 (n + 1)

end A007528

/-! ## A007528.P18398013751848423926

`A022759(n+1)-A007645(n+2)`
-/

namespace A007528.P18398013751848423926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022759 (n + 1) - A007645 (n + 2)

end

end A007528.P18398013751848423926

namespace A007528

/-- `A022759(n+1)-A007645(n+2)` -/
def P18398013751848423926.Spec : Prop :=
  ∀ n, P18398013751848423926.a n = A007528 (n + 1)

end A007528

/-! ## A007528.P16068215769610273995

`A002476(n+1)-A171715(n+2)`
-/

namespace A007528.P16068215769610273995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002476 (n + 1) - A171715 (n + 2)

end

end A007528.P16068215769610273995

namespace A007528

/-- `A002476(n+1)-A171715(n+2)` -/
def P16068215769610273995.Spec : Prop :=
  ∀ n, P16068215769610273995.a n = A007528 (n + 1)

end A007528

/-! ## A007528.P16788331616749876044

`A172188(n+2)-A172188(n+1)`
-/

namespace A007528.P16788331616749876044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172188 (n + 2) - A172188 (n + 1)

end

end A007528.P16788331616749876044

namespace A007528

/-- `A172188(n+2)-A172188(n+1)` -/
def P16788331616749876044.Spec : Prop :=
  ∀ n, P16788331616749876044.a n = A007528 (n + 1)

end A007528

/-! ## A007528.P7552262754896399214

`A045375(n+2)-A171715(n+2)`
-/

namespace A007528.P7552262754896399214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045375 (n + 2) - A171715 (n + 2)

end

end A007528.P7552262754896399214

namespace A007528

/-- `A045375(n+2)-A171715(n+2)` -/
def P7552262754896399214.Spec : Prop :=
  ∀ n, P7552262754896399214.a n = A007528 (n + 1)

end A007528

/-! ## A007528.P5509595181291582430

`A024893(n+2)+A228121(n+2)+A024893(n+2)`
-/

namespace A007528.P5509595181291582430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024893 (n + 2) + (A228121 (n + 2) + A024893 (n + 2))

end

end A007528.P5509595181291582430

namespace A007528

/-- `A024893(n+2)+A228121(n+2)+A024893(n+2)` -/
def P5509595181291582430.Spec : Prop :=
  ∀ n, P5509595181291582430.a n = A007528 (n + 1)

end A007528

/-! ## A007528.P17474041692252324041

`A045309(3+n)`
-/

namespace A007528.P17474041692252324041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045309 (3 + n)

end

end A007528.P17474041692252324041

namespace A007528

/-- `A045309(3+n)` -/
def P17474041692252324041.Spec : Prop :=
  ∀ n, P17474041692252324041.a n = A007528 (n + 1)

end A007528

/-! ## A007528.P13856615307144374161

`record[p?[A014682(n+2)]]`
-/

namespace A007528.P13856615307144374161
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A007528.P13856615307144374161

namespace A007528

/-- `record[p?[A014682(n+2)]]` -/
def P13856615307144374161.Spec : Prop :=
  ∀ n, P13856615307144374161.a n = A007528 (n + 1)

end A007528

/-! ## A007528.P7901257234505662416

`record[Δ[A051356(n)]]`
-/

namespace A007528.P7901257234505662416
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051356 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A007528.P7901257234505662416

namespace A007528

/-- `record[Δ[A051356(n)]]` -/
def P7901257234505662416.Spec : Prop :=
  ∀ n, P7901257234505662416.a n = A007528 (n + 1)

end A007528

/-! ## A007528.P2794970937924980331

`record[p?[A323704(n+3)]]`
-/

namespace A007528.P2794970937924980331
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323704 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A007528.P2794970937924980331

namespace A007528

/-- `record[p?[A323704(n+3)]]` -/
def P2794970937924980331.Spec : Prop :=
  ∀ n, P2794970937924980331.a n = A007528 (n + 1)

end A007528

/-!
# A007529: Prime triples: p; p+2 or p+4; p+6 all prime.

The programs for A007529, there is no canonical definition to state claims against.
-/

/-! ## A007529.P6232046994616701346

`A098415(n+1)-6`
-/

namespace A007529.P6232046994616701346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098415 (n + 1) - 6

end

end A007529.P6232046994616701346

/-! ## A007529.P11828563626509771563

`2*A098416(1+n)-3`
-/

namespace A007529.P11828563626509771563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A098416 (1 + n) - 3

end

end A007529.P11828563626509771563

/-! ## A007529.P12823419968617722184

`∪[A022004(n+1), A022005(n+1)]`
-/

namespace A007529.P12823419968617722184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022004 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022005 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A007529.P12823419968617722184

/-! ## A007529.P6484724250672981216

`p?[A087695(n+1)-(A104037(n+1)+2)]`
-/

namespace A007529.P6484724250672981216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087695 (n + 1) - (A104037 (n + 1) + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A007529.P6484724250672981216

/-! ## A007529.P9002858192788753452

`∩[A015914(n+1), A061771(n+1)]`
-/

namespace A007529.P9002858192788753452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015914 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061771 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007529.P9002858192788753452

/-! ## A007529.P17171348086077574811

`∩[A023201(n+1), A061771(n+1)]`
-/

namespace A007529.P17171348086077574811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023201 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061771 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007529.P17171348086077574811

/-! ## A007529.P10751960026674455534

`∩[A061771(n+1), A262084(n+1)]`
-/

namespace A007529.P10751960026674455534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061771 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262084 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007529.P10751960026674455534

/-! ## A007529.P14675360063393208426

`p?[A175442(n+1)-6]`
-/

namespace A007529.P14675360063393208426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175442 (n + 1) - 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A007529.P14675360063393208426

/-! ## A007529.P15747371543588128129

`∩[A015914(n+1), A253969(n+1)]`
-/

namespace A007529.P15747371543588128129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015914 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253969 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007529.P15747371543588128129

/-! ## A007529.P2080423269797636828

`∩[A023201(n+1), A253969(n+1)]`
-/

namespace A007529.P2080423269797636828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023201 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253969 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007529.P2080423269797636828

/-! ## A007529.P13431076021897340505

`∩[A253969(n+1), A262084(n+1)]`
-/

namespace A007529.P13431076021897340505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262084 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007529.P13431076021897340505

/-! ## A007529.P6106237877798495987

`A000040(A361267(n+1))`
-/

namespace A007529.P6106237877798495987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A361267 (n + 1)).toNat

end

end A007529.P6106237877798495987

/-! ## A007529.P10793139619932739595

`∩[A061771(n+1), A086304(n+1)]`
-/

namespace A007529.P10793139619932739595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061771 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086304 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007529.P10793139619932739595

/-! ## A007529.P6132742446174592492

`∩[A061771(n+1), A118538(n+1)]`
-/

namespace A007529.P6132742446174592492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061771 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118538 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007529.P6132742446174592492

/-! ## A007529.P295799960850205057

`∩[A086304(n+1), A253969(n+1)]`
-/

namespace A007529.P295799960850205057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086304 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253969 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007529.P295799960850205057

/-! ## A007529.P3629804814248208147

`∩[A118538(n+1), A253969(n+1)]`
-/

namespace A007529.P3629804814248208147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118538 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253969 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007529.P3629804814248208147

/-! ## A007529.P17057518560606548367

`∩[A295705(n+1), A303112(n+1)]`
-/

namespace A007529.P17057518560606548367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295705 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303112 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007529.P17057518560606548367

/-! ## A007529.P16503799306542777386

`∩[A061771(n+1), A282391(n+1)]`
-/

namespace A007529.P16503799306542777386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061771 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282391 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007529.P16503799306542777386

/-! ## A007529.P7735954627490606892

`∩[A253969(n+1), A282391(n+1)]`
-/

namespace A007529.P7735954627490606892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282391 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007529.P7735954627490606892

/-! ## A007529.P12053167953722340175

`∩[A015914(n+1), A124589(n+1)]`
-/

namespace A007529.P12053167953722340175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015914 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124589 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007529.P12053167953722340175

/-!
# A007530: Prime quadruples: numbers k such that k, k+2, k+6, k+8 are all prime.

The programs for A007530, there is no canonical definition to state claims against.
-/

/-! ## A007530.P3552459016279956941

`A125855(1+n)+1`
-/

namespace A007530.P3552459016279956941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125855 (1 + n) + 1

end

end A007530.P3552459016279956941

/-! ## A007530.P11945887449067147334

`A136720(1+n)-2`
-/

namespace A007530.P11945887449067147334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136720 (1 + n) - 2

end

end A007530.P11945887449067147334

/-! ## A007530.P8437697474706905460

`A173037(1+n)-4`
-/

namespace A007530.P8437697474706905460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173037 (1 + n) - 4

end

end A007530.P8437697474706905460

/-! ## A007530.P1841739751215203972

`A136721(n+1)-6`
-/

namespace A007530.P1841739751215203972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136721 (n + 1) - 6

end

end A007530.P1841739751215203972

/-! ## A007530.P3796033064930416563

`A090258(n+1)-8`
-/

namespace A007530.P3796033064930416563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090258 (n + 1) - 8

end

end A007530.P3796033064930416563

/-! ## A007530.P11676585981595055203

`A064974(n+1)-9`
-/

namespace A007530.P11676585981595055203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064974 (n + 1) - 9

end

end A007530.P11676585981595055203

/-! ## A007530.P18238020130715298332

`2*A222960(n+1)+3`
-/

namespace A007530.P18238020130715298332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A222960 (n + 1) + 3

end

end A007530.P18238020130715298332

/-! ## A007530.P17875322840236817213

`3*A173092(n+1)-4`
-/

namespace A007530.P17875322840236817213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A173092 (n + 1) - 4

end

end A007530.P17875322840236817213

/-! ## A007530.P10494867019816395538

`A222960(n+1)+floor(A173037(n+1)/2)`
-/

namespace A007530.P10494867019816395538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222960 (n + 1) + ⌊(A173037 (n + 1) : ℚ) / 2⌋

end

end A007530.P10494867019816395538

/-! ## A007530.P4130050103723240866

`A136162(4*n+1)`
-/

namespace A007530.P4130050103723240866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136162 (4 * n + 1)

end

end A007530.P4130050103723240866

/-! ## A007530.P756424308962448874

`∩[A046138(n+1), A053778(n+1)]`
-/

namespace A007530.P756424308962448874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046138 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053778 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007530.P756424308962448874

/-! ## A007530.P14921759580296862707

`∩[A046138(n+1), A089628(n+3)]`
-/

namespace A007530.P14921759580296862707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046138 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089628 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007530.P14921759580296862707

/-! ## A007530.P14335120992324842900

`∩[A022004(n+1), A046138(n+1)]`
-/

namespace A007530.P14335120992324842900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022004 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046138 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007530.P14335120992324842900

/-! ## A007530.P14060252753115015761

`∩[A022004(n+1), A053778(n+1)]`
-/

namespace A007530.P14060252753115015761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022004 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053778 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007530.P14060252753115015761

/-! ## A007530.P2957792173238571907

`∩[A022004(n+1), A089628(n+3)]`
-/

namespace A007530.P2957792173238571907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022004 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089628 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007530.P2957792173238571907

/-! ## A007530.P17898313840498125999

`∩[A022004(n+1), A046134(n+1)]`
-/

namespace A007530.P17898313840498125999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022004 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046134 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007530.P17898313840498125999

/-! ## A007530.P490529638672418310

`∩[A046134(n+1), A046138(n+1)]`
-/

namespace A007530.P490529638672418310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046134 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046138 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007530.P490529638672418310

/-! ## A007530.P8283188427754979764

`∩[A046134(n+1), A053778(n+1)]`
-/

namespace A007530.P8283188427754979764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046134 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053778 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007530.P8283188427754979764

/-! ## A007530.P6874963883606798092

`∩[A022005(n+1), A073648(n+1)]-2`
-/

namespace A007530.P6874963883606798092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073648 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 2

end

end A007530.P6874963883606798092

/-! ## A007530.P8699172507463397779

`∩[A001359(n+1), A046138(n+1)]`
-/

namespace A007530.P8699172507463397779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046138 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007530.P8699172507463397779

/-!
# A007531: a(n) = n*(n-1)*(n-2) (or n!/(n-3)!).

The programs for A007531, the canonical program `A007531.P15538264737483534371` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007531 has offset 0).

The definition of A007531 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(n-1)*(n-2)` (program `A007531.P15538264737483534371`, by `A007531.P15538264737483534371.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A007531.P18206771556847561540

`6*C(n, 3)`
-/

namespace A007531.P18206771556847561540
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * Nat.choose n 3

end

end A007531.P18206771556847561540

namespace A007531

/-- `6*C(n, 3)` -/
def P18206771556847561540.Spec : Prop :=
  ∀ n, (P18206771556847561540.a n : ℤ) = A007531 n

/-- Found by the tactic `unfold_references`. -/
theorem P18206771556847561540.correct : P18206771556847561540.Spec := by
  intro n
  simp only [A007531, Nat.add_sub_cancel, A007531.P18206771556847561540.a, A007531.P15538264737483534371.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A007531

/-! ## A007531.P15538264737483534371

`n*(n-1)*(n-2)`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007531

/-- `n*(n-1)*(n-2)` -/
def P15538264737483534371.Spec : Prop :=
  ∀ n, P15538264737483534371.a n = A007531 n

theorem P15538264737483534371.correct : P15538264737483534371.Spec := by
  intro n
  simp only [A007531]

end A007531

/-! ## A007531.P8781940312726850719

`lcm(n-1, (1-n)²-1)`
-/

namespace A007531.P8781940312726850719
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((n : ℤ) - 1) ((1 - (n : ℤ)) ^ 2 - 1)

end

end A007531.P8781940312726850719

namespace A007531

/-- `lcm(n-1, (1-n)²-1)` -/
def P8781940312726850719.Spec : Prop :=
  ∀ n, (P8781940312726850719.a n : ℤ) = A007531 n

end A007531

/-! ## A007531.P16130780603882167412

`abs(xor(1, n-(n-1)^3))`
-/

namespace A007531.P16130780603882167412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor 1 ((n : ℤ) - ((n : ℤ) - 1) ^ 3)|

end

end A007531.P16130780603882167412

namespace A007531

/-- `abs(xor(1, n-(n-1)^3))` -/
def P16130780603882167412.Spec : Prop :=
  ∀ n, P16130780603882167412.a n = A007531 n

end A007531

/-! ## A007531.P4925458103915021175

`-xor(1, n-(n-1)^3)`
-/

namespace A007531.P4925458103915021175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor 1 ((n : ℤ) - ((n : ℤ) - 1) ^ 3)

end

end A007531.P4925458103915021175

namespace A007531

/-- `-xor(1, n-(n-1)^3)` -/
def P4925458103915021175.Spec : Prop :=
  ∀ n, P4925458103915021175.a n = A007531 n

end A007531

/-! ## A007531.P7381892864542434992

`∑[∑[6+a(n-1)]]` with `a(0)=0, a(1)=0, a(2)=0`
-/

namespace A007531.P7381892864542434992
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0] fun n f2 =>
  6 + f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007531.P7381892864542434992

namespace A007531

/-- `∑[∑[6+a(n-1)]]` -/
def P7381892864542434992.Spec : Prop :=
  ∀ n, (P7381892864542434992.a n : ℤ) = A007531 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7381892864542434992.correct : P7381892864542434992.Spec := by
  sequence_tactic Tactics.keepers_merged [A007531] [A007531.P7381892864542434992.f2, A007531.P7381892864542434992.f1, A007531.P7381892864542434992.a, A007531.P15538264737483534371.a] []

end A007531

/-! ## A007531.P5356789073752512293

`xor(1, (n-1)^3-(n-2))`
-/

namespace A007531.P5356789073752512293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (((n : ℤ) - 1) ^ 3 - ((n : ℤ) - 2))

end

end A007531.P5356789073752512293

namespace A007531

/-- `xor(1, (n-1)^3-(n-2))` -/
def P5356789073752512293.Spec : Prop :=
  ∀ n, P5356789073752512293.a n = A007531 n

end A007531

/-! ## A007531.P12811544029560909209

`Δ[(C(n, 2)-n)²]+n-1`
-/

namespace A007531.P12811544029560909209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.choose n 2 : ℤ) - (n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + ((n : ℤ) - 1)

end

end A007531.P12811544029560909209

namespace A007531

/-- `Δ[(C(n, 2)-n)²]+n-1` -/
def P12811544029560909209.Spec : Prop :=
  ∀ n, P12811544029560909209.a n = A007531 n

/-- Found by the tactic `unfold_references`. -/
theorem P12811544029560909209.correct : P12811544029560909209.Spec := by
  intro n
  simp only [A007531, Nat.add_sub_cancel, A007531.P12811544029560909209.f1, A007531.P12811544029560909209.a, A007531.P15538264737483534371.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A007531

/-! ## A007531.P1178198062782778085

`and((n-1)^3-(n-1), -2)`
-/

namespace A007531.P1178198062782778085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (((n : ℤ) - 1) ^ 3 - ((n : ℤ) - 1)) (-2)

end

end A007531.P1178198062782778085

namespace A007531

/-- `and((n-1)^3-(n-1), -2)` -/
def P1178198062782778085.Spec : Prop :=
  ∀ n, P1178198062782778085.a n = A007531 n

end A007531

/-! ## A007531.P17048008921570933147

`(n-1)^3-(n-1)%(n+2)`
-/

namespace A007531.P17048008921570933147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 3 - Int.tmod ((n : ℤ) - 1) (n + 2 : ℤ)

end

end A007531.P17048008921570933147

namespace A007531

/-- `(n-1)^3-(n-1)%(n+2)` -/
def P17048008921570933147.Spec : Prop :=
  ∀ n, P17048008921570933147.a n = A007531 n

end A007531

/-! ## A007531.P13640008151399878055

`Δ[C((2-n)², 2)-a(n-1)]` with `a(0)=0`
-/

namespace A007531.P13640008151399878055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (Nat.choose ((2 - (n : ℤ)) ^ 2).toNat 2 : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A007531.P13640008151399878055

namespace A007531

/-- `Δ[C((2-n)², 2)-a(n-1)]` -/
def P13640008151399878055.Spec : Prop :=
  ∀ n, P13640008151399878055.a n = A007531 n

end A007531

/-! ## A007531.P3662883839812502857

`Δ[(n-1-C(n, 2))²]-(n-1)`
-/

namespace A007531.P3662883839812502857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1 - (Nat.choose n 2 : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - ((n : ℤ) - 1)

end

end A007531.P3662883839812502857

namespace A007531

/-- `Δ[(n-1-C(n, 2))²]-(n-1)` -/
def P3662883839812502857.Spec : Prop :=
  ∀ n, P3662883839812502857.a n = A007531 n

/-- Found by the tactic `unfold_references`. -/
theorem P3662883839812502857.correct : P3662883839812502857.Spec := by
  intro n
  simp only [A007531, Nat.add_sub_cancel, A007531.P3662883839812502857.f1, A007531.P3662883839812502857.a, A007531.P15538264737483534371.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A007531

/-! ## A007531.P4957260963547108740

`or(n-1, abs(1-n))^3-(n-1)`
-/

namespace A007531.P4957260963547108740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((n : ℤ) - 1) |1 - (n : ℤ)| ^ 3 - ((n : ℤ) - 1)

end

end A007531.P4957260963547108740

namespace A007531

/-- `or(n-1, abs(1-n))^3-(n-1)` -/
def P4957260963547108740.Spec : Prop :=
  ∀ n, P4957260963547108740.a n = A007531 n

end A007531

/-! ## A007531.P5319988485699102086

`a(n-1)-∑[a(n-1)-6]` with `a(0)=0, a(1)=0, a(2)=0`
-/

namespace A007531.P5319988485699102086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0] fun n f1 =>
  f1 (n - 1) - 6

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0] fun n a =>
  a (n - 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007531.P5319988485699102086

namespace A007531

/-- `a(n-1)-∑[a(n-1)-6]` -/
def P5319988485699102086.Spec : Prop :=
  ∀ n, P5319988485699102086.a n = A007531 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5319988485699102086.correct : P5319988485699102086.Spec := by
  sequence_tactic Tactics.keepers_merged [A007531] [A007531.P5319988485699102086.f1, A007531.P5319988485699102086.a, A007531.P15538264737483534371.a] []

end A007531

/-! ## A007531.P15984988510154834460

`(n-1)^gcd(3, a(n-1))-(n-1)` with `a(0)=0`
-/

namespace A007531.P15984988510154834460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ((n : ℤ) - 1) ^ Int.gcd 3 (a (n - 1)) - ((n : ℤ) - 1)

end

end A007531.P15984988510154834460

namespace A007531

/-- `(n-1)^gcd(3, a(n-1))-(n-1)` -/
def P15984988510154834460.Spec : Prop :=
  ∀ n, P15984988510154834460.a n = A007531 n

end A007531

/-! ## A007531.P13487352413998782687

`A280058(n)/2`
-/

namespace A007531.P13487352413998782687
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A280058 n : ℚ) / 2

end

end A007531.P13487352413998782687

namespace A007531

/-- `A280058(n)/2` -/
def P13487352413998782687.Spec : Prop :=
  ∀ n, P13487352413998782687.a n = (A007531 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13487352413998782687.correct : P13487352413998782687.Spec := by
  intro n
  simp only [A007531, Nat.add_sub_cancel, A007531.P13487352413998782687.a, A007531.P15538264737483534371.a, A280058, A280058.P16968223727792884466.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A007531

/-! ## A007531.P11714210100449366585

`A242659(n)-2*n`
-/

namespace A007531.P11714210100449366585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242659 n - (2 * n : ℤ)

end

end A007531.P11714210100449366585

namespace A007531

/-- `A242659(n)-2*n` -/
def P11714210100449366585.Spec : Prop :=
  ∀ n, P11714210100449366585.a n = A007531 n

/-- Found by the tactic `unfold_references`. -/
theorem P11714210100449366585.correct : P11714210100449366585.Spec := by
  intro n
  simp only [A007531, Nat.add_sub_cancel, A007531.P11714210100449366585.a, A007531.P15538264737483534371.a, A242659, A242659.P11891183138377020416.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007531

/-! ## A007531.P10783215267177171042

`n^3-A000567(n)`
-/

namespace A007531.P10783215267177171042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 3 : ℤ) - A000567 n

end

end A007531.P10783215267177171042

namespace A007531

/-- `n^3-A000567(n)` -/
def P10783215267177171042.Spec : Prop :=
  ∀ n, P10783215267177171042.a n = A007531 n

/-- Found by the tactic `unfold_references`. -/
theorem P10783215267177171042.correct : P10783215267177171042.Spec := by
  intro n
  simp only [A007531, Nat.add_sub_cancel, A007531.P10783215267177171042.a, A007531.P15538264737483534371.a, A000567, A000567.P17850767079432249295.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007531

/-! ## A007531.P1712825503056526760

`A212133(n)-n^3`
-/

namespace A007531.P1712825503056526760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212133 n - (n ^ 3 : ℤ)

end

end A007531.P1712825503056526760

namespace A007531

/-- `A212133(n)-n^3` -/
def P1712825503056526760.Spec : Prop :=
  ∀ n, P1712825503056526760.a n = A007531 n

/-- Found by the tactic `unfold_references`. -/
theorem P1712825503056526760.correct : P1712825503056526760.Spec := by
  intro n
  simp only [A007531, Nat.add_sub_cancel, A007531.P1712825503056526760.a, A007531.P15538264737483534371.a, A212133, A212133.P14369258408973180320.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007531

/-!
# A007532: Handsome numbers: sum of positive powers of its digits; a(n) = Sum_{i=1..k} d[i]^e[i] where d[1..k] are the decimal digits of a(n), e[i] > 0.

The programs for A007532, there is no canonical definition to state claims against.
-/

/-! ## A007532.P12653803097976872229

`A048197(A342810(n+1))`
-/

namespace A007532.P12653803097976872229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048197 (A342810 (n + 1)).toNat

end

end A007532.P12653803097976872229

/-! ## A007532.P17016144600519033509

`∩[A068407(n+1), A135578(n+1)]`
-/

namespace A007532.P17016144600519033509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068407 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135578 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007532.P17016144600519033509

/-! ## A007532.P6854580864378833832

`A239088(A239215(A239087(A239087(A239087(n+1)))))`
-/

namespace A007532.P6854580864378833832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239088 (A239215 (A239087 (A239087 (A239087 (n + 1)).toNat).toNat).toNat).toNat

end

end A007532.P6854580864378833832

/-!
# A007533: a(n) = (5*n + 1)^2 + 4*n + 1.

The programs for A007533, the canonical program `A007533.P18197123027460240439` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007533 has offset 0).

The definition of A007533 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(5*n+1)²+4*n+1` (program `A007533.P18197123027460240439`, by `A007533.P18197123027460240439.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A007533.P17845653929364831520

`ogf((2+35x+13x^2)/(1-3x+3x^2-x^3))`
-/

namespace A007533.P17845653929364831520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 35, 13] [1, -3, 3, -1] n

end

end A007533.P17845653929364831520

namespace A007533

/-- `ogf((2+35x+13x^2)/(1-3x+3x^2-x^3))` -/
def P17845653929364831520.Spec : Prop :=
  ∀ n, P17845653929364831520.a n = A007533 n

/-- Found by the tactic `generating_function`. -/
theorem P17845653929364831520.correct : P17845653929364831520.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A007533, Nat.add_sub_cancel, A007533.P17845653929364831520.a, A007533.P18197123027460240439.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A007533

/-! ## A007533.P17149179870083211612

`25*n²+14*n+2`
-/

namespace A007533.P17149179870083211612
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  25 * n ^ 2 + 14 * n + 2

end

end A007533.P17149179870083211612

namespace A007533

/-- `25*n²+14*n+2` -/
def P17149179870083211612.Spec : Prop :=
  ∀ n, (P17149179870083211612.a n : ℤ) = A007533 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17149179870083211612.correct : P17149179870083211612.Spec := by
  intro n
  simp only [A007533, Nat.add_sub_cancel, A007533.P17149179870083211612.a, A007533.P18197123027460240439.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A007533

/-! ## A007533.P18197123027460240439

`(5*n+1)²+4*n+1`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007533

/-- `(5*n+1)²+4*n+1` -/
def P18197123027460240439.Spec : Prop :=
  ∀ n, (P18197123027460240439.a n : ℤ) = A007533 n

theorem P18197123027460240439.correct : P18197123027460240439.Spec := by
  intro n
  simp only [A007533]

end A007533

/-! ## A007533.P12620266824518821827

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=2, a(1)=41, a(2)=130`
-/

namespace A007533.P12620266824518821827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 41, 130] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A007533.P12620266824518821827

namespace A007533

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P12620266824518821827.Spec : Prop :=
  ∀ n, P12620266824518821827.a n = A007533 n

/-- Found by the tactic `recursion_induction`. -/
theorem P12620266824518821827.correct : P12620266824518821827.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A007533, Nat.add_sub_cancel, A007533.P12620266824518821827.a, A007533.P18197123027460240439.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A007533, Nat.add_sub_cancel, A007533.P12620266824518821827.a, A007533.P18197123027460240439.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A007533

/-! ## A007533.P2932819800946753427

`A154355(n+1)`
-/

namespace A007533.P2932819800946753427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154355 (n + 1)

end

end A007533.P2932819800946753427

namespace A007533

/-- `A154355(n+1)` -/
def P2932819800946753427.Spec : Prop :=
  ∀ n, P2932819800946753427.a n = A007533 n

/-- Found by the tactic `unfold_references`. -/
theorem P2932819800946753427.correct : P2932819800946753427.Spec := by
  intro n
  simp only [A007533, Nat.add_sub_cancel, A007533.P2932819800946753427.a, A007533.P18197123027460240439.a, A154355, A154355.P16520686240140108538.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007533

/-! ## A007533.P16438573400491739673

`∑[a(n-1)+50]` with `a(0)=2, a(1)=39`
-/

namespace A007533.P16438573400491739673
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 39] fun n f1 =>
  f1 (n - 1) + 50

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007533.P16438573400491739673

namespace A007533

/-- `∑[a(n-1)+50]` -/
def P16438573400491739673.Spec : Prop :=
  ∀ n, (P16438573400491739673.a n : ℤ) = A007533 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16438573400491739673.correct : P16438573400491739673.Spec := by
  sequence_tactic Tactics.keepers_merged [A007533] [A007533.P16438573400491739673.f1, A007533.P16438573400491739673.a, A007533.P18197123027460240439.a] []

end A007533

/-! ## A007533.P8702144164441842366

`floor((sqrt(a(n-1))+5)²)` with `a(0)=2`
-/

namespace A007533.P8702144164441842366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  ⌊(Real.sqrt (a (n - 1) : ℝ) + 5) ^ 2⌋

end

end A007533.P8702144164441842366

namespace A007533

/-- `floor((sqrt(a(n-1))+5)²)` -/
def P8702144164441842366.Spec : Prop :=
  ∀ n, P8702144164441842366.a n = A007533 n

end A007533

/-! ## A007533.P7148530202530434093

`round((sqrt(a(n-1))+5)²)` with `a(0)=2`
-/

namespace A007533.P7148530202530434093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.roundAway ((Real.sqrt (a (n - 1) : ℝ) + 5) ^ 2)

end

end A007533.P7148530202530434093

namespace A007533

/-- `round((sqrt(a(n-1))+5)²)` -/
def P7148530202530434093.Spec : Prop :=
  ∀ n, P7148530202530434093.a n = A007533 n

end A007533

/-! ## A007533.P14701104944640085859

`floor((a(n-1)^(1/2)+5)²)` with `a(0)=2`
-/

namespace A007533.P14701104944640085859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  ⌊((a (n - 1) : ℝ) ^ ((1 : ℚ) / 2 : ℝ) + 5) ^ 2⌋

end

end A007533.P14701104944640085859

namespace A007533

/-- `floor((a(n-1)^(1/2)+5)²)` -/
def P14701104944640085859.Spec : Prop :=
  ∀ n, P14701104944640085859.a n = A007533 n

end A007533

/-! ## A007533.P11291760920553478046

`(A017006(n)+n²)/2`
-/

namespace A007533.P11291760920553478046
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017006 n + (n ^ 2 : ℤ) : ℚ) / 2

end

end A007533.P11291760920553478046

namespace A007533

/-- `(A017006(n)+n²)/2` -/
def P11291760920553478046.Spec : Prop :=
  ∀ n, P11291760920553478046.a n = (A007533 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11291760920553478046.correct : P11291760920553478046.Spec := by
  intro n
  simp only [A007533, Nat.add_sub_cancel, A007533.P11291760920553478046.a, A007533.P18197123027460240439.a, A017006, A017006.P12235891629108797892.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007533

/-! ## A007533.P4187375715497877431

`A242181(n)+a(n-1)` with `a(0)=2`
-/

namespace A007533.P4187375715497877431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A242181 n + a (n - 1)

end

end A007533.P4187375715497877431

namespace A007533

/-- `A242181(n)+a(n-1)` -/
def P4187375715497877431.Spec : Prop :=
  ∀ n, P4187375715497877431.a n = A007533 n

/-- Found by the tactic `recursion_induction_references`. -/
theorem P4187375715497877431.correct : P4187375715497877431.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A007533, Nat.add_sub_cancel, A007533.P4187375715497877431.a, A007533.P18197123027460240439.a, A242181, A242181.P14085121432131192503.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A007533, Nat.add_sub_cancel, A007533.P4187375715497877431.a, A007533.P18197123027460240439.a, A242181, A242181.P14085121432131192503.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A007533

/-! ## A007533.P5602830053487047067

`(n²+A017005(n)²)/2`
-/

namespace A007533.P5602830053487047067
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) + A017005 n ^ 2 : ℚ) / 2

end

end A007533.P5602830053487047067

namespace A007533

/-- `(n²+A017005(n)²)/2` -/
def P5602830053487047067.Spec : Prop :=
  ∀ n, P5602830053487047067.a n = (A007533 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5602830053487047067.correct : P5602830053487047067.Spec := by
  intro n
  simp only [A007533, Nat.add_sub_cancel, A007533.P5602830053487047067.a, A007533.P18197123027460240439.a, A017005, A017005.P14585839201288811509.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007533

/-! ## A007533.P4751029573998954070

`A034110(A016861(n))`
-/

namespace A007533.P4751029573998954070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034110 (A016861 n).toNat

end

end A007533.P4751029573998954070

namespace A007533

/-- `A034110(A016861(n))` -/
def P4751029573998954070.Spec : Prop :=
  ∀ n, P4751029573998954070.a n = A007533 n

end A007533

/-!
# A007534: Positive even numbers that cannot be written as p + q, where p and q are primes each belonging to a twin-prime pair (p = q is allowed).

The programs for A007534, there is no canonical definition to state claims against.
-/

/-! ## A007534.P2690378514348573214

`A051345(n+3)-3`
-/

namespace A007534.P2690378514348573214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051345 (n + 3) - 3

end

end A007534.P2690378514348573214

/-! ## A007534.P14932112012001222260

`∑[abs(Δ[A051345(n+2)])]`
-/

namespace A007534.P14932112012001222260
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051345 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007534.P14932112012001222260

/-! ## A007534.P991497465151918331

`∑[A000027(Δ[A051345(n+2)])]`
-/

namespace A007534.P991497465151918331
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051345 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007534.P991497465151918331

/-!
# A007535: Smallest pseudoprime ( > n ) to base n: smallest composite number m > n such that n^(m-1)-1 is divisible by m.

The programs for A007535, there is no canonical definition to state claims against.
-/

/-! ## A007535.P9462652317121234305

`A090086(n+1)+A089991(A090091(n))`
-/

namespace A007535.P9462652317121234305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090086 (n + 1) + A089991 (A090091 n).toNat

end

end A007535.P9462652317121234305

/-!
# A007536: Numbers that are not the sum of 3 hexagonal numbers (probably finite).

The programs for A007536, there is no canonical definition to state claims against.
-/

/-! ## A007536.P6530090818622930145

`lt[3, A338479(n+1)]+1`
-/

namespace A007536.P6530090818622930145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338479 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A007536.P6530090818622930145

/-! ## A007536.P9761206135201538296

`lt[3, A338479(A028310(n))]`
-/

namespace A007536.P9761206135201538296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338479 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A007536.P9761206135201538296

/-! ## A007536.P11884871628157739756

`A020725(lt[3, A338479(n+1)])`
-/

namespace A007536.P11884871628157739756
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338479 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A007536.P11884871628157739756

/-! ## A007536.P4663010170541243658

`A114637(lt[3, A338479(n+1)])`
-/

namespace A007536.P4663010170541243658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338479 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114637 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A007536.P4663010170541243658

/-! ## A007536.P12957720483985106635

`lt[3, A338479(A233583(n+1))]`
-/

namespace A007536.P12957720483985106635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338479 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A007536.P12957720483985106635

/-!
# A007537: Number of proper covers of an n-set.

The programs for A007537, there is no canonical definition to state claims against.
-/

/-! ## A007537.P3195591118200651709

`A003465(n+1)-2^(2^(n+1)-2)`
-/

namespace A007537.P3195591118200651709
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003465 (n + 1) : ℚ) - (2 : ℚ) ^ ((2 ^ (n + 1) : ℤ) - 2 : ℤ)

end

end A007537.P3195591118200651709

/-! ## A007537.P12381549411830553961

`∑[Δ[A318129(n)]/2]`
-/

namespace A007537.P12381549411830553961
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318129 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007537.P12381549411830553961

/-! ## A007537.P3649933746775825595

`floor(A318129(n+1)/2)`
-/

namespace A007537.P3649933746775825595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A318129 (n + 1) : ℚ) / 2⌋

end

end A007537.P3649933746775825595

/-! ## A007537.P9751073625949977707

`record[A054244(n+1)-2^n]`
-/

namespace A007537.P9751073625949977707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054244 (n + 1) - (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A007537.P9751073625949977707

/-!
# A007538: A self-generating sequence: there are a(n) 3's between successive 2's.

The programs for A007538, the canonical program `A007538.P444732654204593279` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007538 has offset 1).

The definition of A007538 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A007538.P444732654204593279

`floor((n+1)*(1+sqrt(3)))-floor(n*(1+sqrt(3)))`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007538

/-- `floor((n+1)*(1+sqrt(3)))-floor(n*(1+sqrt(3)))` -/
def P444732654204593279.Spec : Prop :=
  ∀ n, P444732654204593279.a n = A007538 (n + 1)

theorem P444732654204593279.correct : P444732654204593279.Spec := by
  intro n
  simp only [A007538, Nat.add_sub_cancel]

end A007538

/-! ## A007538.P656483900062110804

`Δ[floor(sqrt(3)*n)]!+1`
-/

namespace A007538.P656483900062110804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (3 : ℝ) * (n : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (f1 (n + 1) - f1 n).toNat + 1

end

end A007538.P656483900062110804

namespace A007538

/-- `Δ[floor(sqrt(3)*n)]!+1` -/
def P656483900062110804.Spec : Prop :=
  ∀ n, (P656483900062110804.a n : ℤ) = A007538 (n + 1)

end A007538

/-! ## A007538.P5730868021839547068

`dr(Δ[floor((sqrt(3)+1)*n)])`
-/

namespace A007538.P5730868021839547068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Real.sqrt (3 : ℝ) + 1) * (n : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (f1 (n + 1) - f1 n)

end

end A007538.P5730868021839547068

namespace A007538

/-- `dr(Δ[floor((sqrt(3)+1)*n)])` -/
def P5730868021839547068.Spec : Prop :=
  ∀ n, (P5730868021839547068.a n : ℤ) = A007538 (n + 1)

end A007538

/-! ## A007538.P14683770070550130548

`or(2, log2(Δ[floor(n*sqrt(3))]))`
-/

namespace A007538.P14683770070550130548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (3 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (SequenceMachineLib.roundAway (Real.logb 2 (f1 (n + 1) - f1 n : ℝ)))

end

end A007538.P14683770070550130548

namespace A007538

/-- `or(2, log2(Δ[floor(n*sqrt(3))]))` -/
def P14683770070550130548.Spec : Prop :=
  ∀ n, P14683770070550130548.a n = A007538 (n + 1)

end A007538

/-! ## A007538.P15571962893206382982

`xor(2, log2(Δ[floor(n*sqrt(3))]))`
-/

namespace A007538.P15571962893206382982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (3 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (SequenceMachineLib.roundAway (Real.logb 2 (f1 (n + 1) - f1 n : ℝ)))

end

end A007538.P15571962893206382982

namespace A007538

/-- `xor(2, log2(Δ[floor(n*sqrt(3))]))` -/
def P15571962893206382982.Spec : Prop :=
  ∀ n, P15571962893206382982.a n = A007538 (n + 1)

end A007538

/-! ## A007538.P7861000716815634758

`Δ[floor(sqrt(3)*n)]%3+1`
-/

namespace A007538.P7861000716815634758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (3 : ℝ) * (n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) 3 + 1

end

end A007538.P7861000716815634758

namespace A007538

/-- `Δ[floor(sqrt(3)*n)]%3+1` -/
def P7861000716815634758.Spec : Prop :=
  ∀ n, P7861000716815634758.a n = A007538 (n + 1)

end A007538

/-! ## A007538.P15316630270124853956

`3-Δ[floor(n*sqrt(3))]%2`
-/

namespace A007538.P15316630270124853956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (3 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - Int.tmod (f1 (n + 1) - f1 n) 2

end

end A007538.P15316630270124853956

namespace A007538

/-- `3-Δ[floor(n*sqrt(3))]%2` -/
def P15316630270124853956.Spec : Prop :=
  ∀ n, P15316630270124853956.a n = A007538 (n + 1)

end A007538

/-! ## A007538.P10071961321125984833

`val(Δ[floor(n*sqrt(3))], 2)+2`
-/

namespace A007538.P10071961321125984833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (3 : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (n + 1) - f1 n).toNat 2 + 2

end

end A007538.P10071961321125984833

namespace A007538

/-- `val(Δ[floor(n*sqrt(3))], 2)+2` -/
def P10071961321125984833.Spec : Prop :=
  ∀ n, (P10071961321125984833.a n : ℤ) = A007538 (n + 1)

end A007538

/-! ## A007538.P11749053655179543169

`C(Δ[floor(n*sqrt(3))], 2)+2`
-/

namespace A007538.P11749053655179543169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (3 : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (n + 1) - f1 n).toNat 2 + 2

end

end A007538.P11749053655179543169

namespace A007538

/-- `C(Δ[floor(n*sqrt(3))], 2)+2` -/
def P11749053655179543169.Spec : Prop :=
  ∀ n, (P11749053655179543169.a n : ℤ) = A007538 (n + 1)

end A007538

/-! ## A007538.P5673262656288012776

`A000040(Δ[floor(n*sqrt(3))])`
-/

namespace A007538.P5673262656288012776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (3 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (f1 (n + 1) - f1 n).toNat

end

end A007538.P5673262656288012776

namespace A007538

/-- `A000040(Δ[floor(n*sqrt(3))])` -/
def P5673262656288012776.Spec : Prop :=
  ∀ n, P5673262656288012776.a n = A007538 (n + 1)

end A007538

/-! ## A007538.P930400178459095579

`row(A188068(n+1)+5)`
-/

namespace A007538.P930400178459095579
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A188068 (n + 1) + 5).toNat

end

end A007538.P930400178459095579

namespace A007538

/-- `row(A188068(n+1)+5)` -/
def P930400178459095579.Spec : Prop :=
  ∀ n, (P930400178459095579.a n : ℤ) = A007538 (n + 1)

end A007538

/-! ## A007538.P934909750787542436

`A004709(Δ[floor(n*sqrt(3))]+1)`
-/

namespace A007538.P934909750787542436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (3 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004709 (f1 (n + 1) - f1 n + 1).toNat

end

end A007538.P934909750787542436

namespace A007538

/-- `A004709(Δ[floor(n*sqrt(3))]+1)` -/
def P934909750787542436.Spec : Prop :=
  ∀ n, P934909750787542436.a n = A007538 (n + 1)

end A007538

/-! ## A007538.P16009897095515700575

`A093017(Δ[floor(n*sqrt(3))]+1)`
-/

namespace A007538.P16009897095515700575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (3 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093017 (f1 (n + 1) - f1 n + 1).toNat

end

end A007538.P16009897095515700575

namespace A007538

/-- `A093017(Δ[floor(n*sqrt(3))]+1)` -/
def P16009897095515700575.Spec : Prop :=
  ∀ n, P16009897095515700575.a n = A007538 (n + 1)

end A007538

/-! ## A007538.P17477499078581619947

`A000005(2*Δ[floor(n*sqrt(3))])`
-/

namespace A007538.P17477499078581619947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (3 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (2 * (f1 (n + 1) - f1 n)).toNat

end

end A007538.P17477499078581619947

namespace A007538

/-- `A000005(2*Δ[floor(n*sqrt(3))])` -/
def P17477499078581619947.Spec : Prop :=
  ∀ n, P17477499078581619947.a n = A007538 (n + 1)

end A007538

/-! ## A007538.P17943748898339121954

`A056239(3*Δ[floor(n*sqrt(3))])`
-/

namespace A007538.P17943748898339121954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.sqrt (3 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (3 * (f1 (n + 1) - f1 n)).toNat

end

end A007538.P17943748898339121954

namespace A007538

/-- `A056239(3*Δ[floor(n*sqrt(3))])` -/
def P17943748898339121954.Spec : Prop :=
  ∀ n, P17943748898339121954.a n = A007538 (n + 1)

end A007538

/-! ## A007538.P3691311058267140417

`A001538(n)%A276865(n+1)`
-/

namespace A007538.P3691311058267140417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001538 n) (A276865 (n + 1))

end

end A007538.P3691311058267140417

namespace A007538

/-- `A001538(n)%A276865(n+1)` -/
def P3691311058267140417.Spec : Prop :=
  ∀ n, P3691311058267140417.a n = A007538 (n + 1)

end A007538

/-! ## A007538.P6526128063974324891

`A017653(n)%A276865(n+1)`
-/

namespace A007538.P6526128063974324891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017653 n) (A276865 (n + 1))

end

end A007538.P6526128063974324891

namespace A007538

/-- `A017653(n)%A276865(n+1)` -/
def P6526128063974324891.Spec : Prop :=
  ∀ n, P6526128063974324891.a n = A007538 (n + 1)

end A007538

/-! ## A007538.P15695096321858258197

`A017655(n)%A276865(n+1)`
-/

namespace A007538.P15695096321858258197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017655 n) (A276865 (n + 1))

end

end A007538.P15695096321858258197

namespace A007538

/-- `A017655(n)%A276865(n+1)` -/
def P15695096321858258197.Spec : Prop :=
  ∀ n, P15695096321858258197.a n = A007538 (n + 1)

end A007538

/-! ## A007538.P16298033105548535614

`A017657(n)%A276865(n+1)`
-/

namespace A007538.P16298033105548535614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017657 n) (A276865 (n + 1))

end

end A007538.P16298033105548535614

namespace A007538

/-- `A017657(n)%A276865(n+1)` -/
def P16298033105548535614.Spec : Prop :=
  ∀ n, P16298033105548535614.a n = A007538 (n + 1)

end A007538

/-! ## A007538.P7587587158840798157

`A073609(n)%A276865(n+1)`
-/

namespace A007538.P7587587158840798157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A073609 n) (A276865 (n + 1))

end

end A007538.P7587587158840798157

namespace A007538

/-- `A073609(n)%A276865(n+1)` -/
def P7587587158840798157.Spec : Prop :=
  ∀ n, P7587587158840798157.a n = A007538 (n + 1)

end A007538

/-!
# A007539: a(n) = first n-fold perfect (or n-multiperfect) number.

The programs for A007539, there is no canonical definition to state claims against.
-/

/-! ## A007539.P8181711080573934957

`A317681(2*(1+n))`
-/

namespace A007539.P8181711080573934957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317681 (2 * (1 + n))

end

end A007539.P8181711080573934957

/-! ## A007539.P18439124201914658362

`record[A317681(n+2)/(-1)^n]`
-/

namespace A007539.P18439124201914658362
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A317681 (n + 2) : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A007539.P18439124201914658362

/-!
# A007541: Incrementally largest terms in the continued fraction for Pi-2 (cf. A001203).

The programs for A007541, there is no canonical definition to state claims against.
-/

/-! ## A007541.P11624951446837745371

`gcd(floor(acot(n)), A033089(n+1))`
-/

namespace A007541.P11624951446837745371
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ⌊SequenceMachineLib.acot (n : ℝ)⌋ (A033089 (n + 1))

end

end A007541.P11624951446837745371

/-! ## A007541.P774023105833700883

`A033089(n+1)-A000038(n)`
-/

namespace A007541.P774023105833700883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033089 (n + 1) - A000038 n

end

end A007541.P774023105833700883

/-! ## A007541.P1445600321409364972

`A033089(n+1)%A063481(n)`
-/

namespace A007541.P1445600321409364972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033089 (n + 1)) (A063481 n)

end

end A007541.P1445600321409364972

/-! ## A007541.P7058632876129332472

`A033089(n+1)^A057428(n)²`
-/

namespace A007541.P7058632876129332472
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033089 (n + 1) : ℚ) ^ (A057428 n ^ 2 : ℤ)

end

end A007541.P7058632876129332472

/-! ## A007541.P1661663314866795960

`A033089(n+1)^A062157(n)²`
-/

namespace A007541.P1661663314866795960
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033089 (n + 1) : ℚ) ^ (A062157 n ^ 2 : ℤ)

end

end A007541.P1661663314866795960

/-!
# A007542: Successive integers produced by Conway's PRIMEGAME.

The programs for A007542, there is no canonical definition to state claims against.
-/

/-! ## A007542.P5956229133514173463

`A185242(n+12)`
-/

namespace A007542.P5956229133514173463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185242 (n + 12)

end

end A007542.P5956229133514173463

/-! ## A007542.P16753022484654205556

`A203907(a(n-1))` with `a(0)=2`
-/

namespace A007542.P16753022484654205556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A203907 (a (n - 1)).toNat

end

end A007542.P16753022484654205556

/-!
# A007543: Frequency of n-th largest distance in N times N grid, N > n.

The programs for A007543, there is no canonical definition to state claims against.
-/

/-! ## A007543.P13484721842155644686

`2*A350634(1+n)*A275437(n)`
-/

namespace A007543.P13484721842155644686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A350634 (1 + n) * A275437 n

end

end A007543.P13484721842155644686

/-! ## A007543.P14267715989849951854

`A004277(A350634(n+1))*A275437(n)`
-/

namespace A007543.P14267715989849951854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A350634 (n + 1)).toNat * A275437 n

end

end A007543.P14267715989849951854

/-! ## A007543.P7537802416284648898

`A005843(A275437(n)*A350634(n+1))`
-/

namespace A007543.P7537802416284648898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A275437 n * A350634 (n + 1)).toNat

end

end A007543.P7537802416284648898

/-! ## A007543.P13548981173331624532

`2*A130762(n+1)`
-/

namespace A007543.P13548981173331624532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A130762 (n + 1)

end

end A007543.P13548981173331624532

/-! ## A007543.P11517421517498216622

`A004277(A130762(n+1))`
-/

namespace A007543.P11517421517498216622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A130762 (n + 1)).toNat

end

end A007543.P11517421517498216622

/-! ## A007543.P5426661959639587777

`A004275(A130762(n+1)+1)`
-/

namespace A007543.P5426661959639587777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (A130762 (n + 1) + 1).toNat

end

end A007543.P5426661959639587777

/-! ## A007543.P5737647690999084241

`A005843(lcm((-1)^n, A130762(n+1)))`
-/

namespace A007543.P5737647690999084241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (Int.lcm ((-1) ^ n) (A130762 (n + 1)))

end

end A007543.P5737647690999084241

/-! ## A007543.P6341440211457494881

`A130762(n+1)+A130762(n+1)%A000040(n+2)`
-/

namespace A007543.P6341440211457494881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130762 (n + 1) + Int.tmod (A130762 (n + 1)) (A000040 (n + 2))

end

end A007543.P6341440211457494881

/-!
# A007544: Frequency of n-th largest distance in N times N times N grid, N > n.

The programs for A007544, there is no canonical definition to state claims against.
-/

/-! ## A007544.P8891056152212187862

`A349387(2^∑{e}[n+1, #]*A000108(n+4))`
-/

namespace A007544.P8891056152212187862
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349387 ((2 ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℤ) * A000108 (n + 4)).toNat

end

end A007544.P8891056152212187862

/-! ## A007544.P3540676677545163256

`A136695(A071734(n+2))*A298016(n)`
-/

namespace A007544.P3540676677545163256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136695 (A071734 (n + 2)).toNat * A298016 n

end

end A007544.P3540676677545163256

/-!
# A007545: Number of chess games with n plies (another version).

The programs for A007545, there is no canonical definition to state claims against.
-/

/-! ## A007545.P9305767003287604470

`A089956(A000704(n))+A006494(n)`
-/

namespace A007545.P9305767003287604470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089956 (A000704 n).toNat + A006494 n

end

end A007545.P9305767003287604470

/-!
# A007546: Number of steps to compute n-th prime in PRIMEGAME (fast version).

The programs for A007546, there is no canonical definition to state claims against.
-/

/-! ## A007546.P12068136343398523089

`A007547(n+1)-A157685(A245888(n+1))`
-/

namespace A007546.P12068136343398523089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007547 (n + 1) - A157685 (A245888 (n + 1)).toNat

end

end A007546.P12068136343398523089

/-!
# A007547: Number of steps to compute n-th prime in PRIMEGAME (slow version).

The programs for A007547, there is no canonical definition to state claims against.
-/

/-! ## A007547.P5372542550989917127

`A157685(A245888(n+1))+A007546(n+1)`
-/

namespace A007547.P5372542550989917127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157685 (A245888 (n + 1)).toNat + A007546 (n + 1)

end

end A007547.P5372542550989917127

/-!
# A007548: Shifts 3 places left under exponentiation.

The programs for A007548, there is no canonical definition to state claims against.
-/

/-! ## A007548.P3223765848494834040

`A365877(A006981(n)+1)`
-/

namespace A007548.P3223765848494834040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365877 (A006981 n + 1).toNat

end

end A007548.P3223765848494834040

/-! ## A007548.P16870890356807345916

`ceil(A338861(2*n+3)/A254870(n+2))`
-/

namespace A007548.P16870890356807345916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A338861 (2 * n + 3) : ℚ) / (A254870 (n + 2) : ℚ)⌉

end

end A007548.P16870890356807345916

/-! ## A007548.P287270727069103048

`A002635(or(A149118(n), A307068(n)))`
-/

namespace A007548.P287270727069103048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002635 (Int.lor (A149118 n) (A307068 n)).toNat

end

end A007548.P287270727069103048

/-! ## A007548.P9640492107633925937

`A008617(A091487(n+2)+A024430(n))`
-/

namespace A007548.P9640492107633925937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008617 (A091487 (n + 2) + A024430 n).toNat

end

end A007548.P9640492107633925937

/-!
# A007549: Number of increasing rooted connected graphs where every block is a complete graph.

The programs for A007549, there is no canonical definition to state claims against.
-/

/-! ## A007549.P11727508470691809059

`abs(record[Δ[A264436(n)]])`
-/

namespace A007549.P11727508470691809059
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264436 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)|

end

end A007549.P11727508470691809059

/-! ## A007549.P3104764103126860950

`A264436(∑[1+n]+1)`
-/

namespace A007549.P3104764103126860950
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264436 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A007549.P3104764103126860950

/-! ## A007549.P32476390897618779

`A000038(n)+record[Δ[A264436(n)]]`
-/

namespace A007549.P32476390897618779
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264436 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A007549.P32476390897618779

/-! ## A007549.P10707448864387379174

`record[Δ[A264436(n)]]^A014963(4*n+2)`
-/

namespace A007549.P10707448864387379174
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264436 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) ^ (A014963 (4 * n + 2) : ℤ)

end

end A007549.P10707448864387379174

/-! ## A007549.P3551555169241042281

`record[Δ[A264436(n)]]^(A000040(n+1)%2)`
-/

namespace A007549.P3551555169241042281
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264436 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) ^ (Int.tmod (A000040 (n + 1)) 2 : ℤ)

end

end A007549.P3551555169241042281

/-!
# A007550: Natural numbers exponentiated twice.

The programs for A007550, there is no canonical definition to state claims against.
-/

/-! ## A007550.P2237435316022984539

`A209631(∑[n+4]+3)`
-/

namespace A007550.P2237435316022984539
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209631 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A007550.P2237435316022984539

/-!
# A007552: Exponentiation of Fibonacci numbers.

The programs for A007552, there is no canonical definition to state claims against.
-/

/-! ## A007552.P17457846275783559127

`A302492(A151050(n))`
-/

namespace A007552.P17457846275783559127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302492 (A151050 n).toNat

end

end A007552.P17457846275783559127

/-!
# A007553: Logarithmic transform of Fibonacci numbers.

The programs for A007553, there is no canonical definition to state claims against.
-/

/-! ## A007553.P5859394749961927716

`lcm(2, A289068(n))/2`
-/

namespace A007553.P5859394749961927716
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A289068 n) : ℚ) / 2

end

end A007553.P5859394749961927716

/-! ## A007553.P18442726171883191912

`abs(A289068(n)/A040000(n))`
-/

namespace A007553.P18442726171883191912
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A289068 n : ℚ) / (A040000 n : ℚ)|

end

end A007553.P18442726171883191912

/-! ## A007553.P3899988217025893166

`abs(A289068(n)/gcd(2, A000079(n)))`
-/

namespace A007553.P3899988217025893166
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A289068 n : ℚ) / (Int.gcd 2 (A000079 n) : ℚ)|

end

end A007553.P3899988217025893166

/-! ## A007553.P3452588937699158334

`abs(A289068(n)/(A133263(n)-∑[n]))`
-/

namespace A007553.P3452588937699158334
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A289068 n : ℚ) / (A133263 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℚ)|

end

end A007553.P3452588937699158334

/-! ## A007553.P17298903542830355601

`abs(A289068(n)/A020639(A001223(n+1)))`
-/

namespace A007553.P17298903542830355601
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A289068 n : ℚ) / (A020639 (A001223 (n + 1)).toNat : ℚ)|

end

end A007553.P17298903542830355601

/-!
# A007554: Unique attractor for (RIGHT then MOBIUS) transform.

The programs for A007554, there is no canonical definition to state claims against.
-/

/-! ## A007554.P12928520164080537055

`A318583(2*(n+1))-A346034(2*(n+1))`
-/

namespace A007554.P12928520164080537055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318583 (2 * (n + 1)) - A346034 (2 * (n + 1))

end

end A007554.P12928520164080537055

/-!
# A007555: Number of standard paths of length n in composition poset.

The programs for A007555, there is no canonical definition to state claims against.
-/

/-! ## A007555.P5214618450937587428

`A110655(A290331(n+1))+1`
-/

namespace A007555.P5214618450937587428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110655 (A290331 (n + 1)).toNat + 1

end

end A007555.P5214618450937587428

/-! ## A007555.P9523023789767738919

`A071075(n)+A025457(A000260(n))`
-/

namespace A007555.P9523023789767738919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071075 n + A025457 (A000260 n).toNat

end

end A007555.P9523023789767738919

/-! ## A007555.P1363633696994398110

`A113226(n)+A025457(A000260(n))`
-/

namespace A007555.P1363633696994398110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113226 n + A025457 (A000260 n).toNat

end

end A007555.P1363633696994398110

/-!
# A007556: Number of 8-ary trees with n vertices.

The programs for A007556, the canonical program `A007556.P15726887272111964128` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007556 has offset 0).

The definition of A007556 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A007556.P15726887272111964128

`C(8*n, n)/(7*n+1)`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007556

/-- `C(8*n, n)/(7*n+1)` -/
def P15726887272111964128.Spec : Prop :=
  ∀ n, P15726887272111964128.a n = (A007556 n : ℚ)

end A007556

/-! ## A007556.P9564185442620591382

`A386396(7*n)`
-/

namespace A007556.P9564185442620591382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386396 (7 * n)

end

end A007556.P9564185442620591382

namespace A007556

/-- `A386396(7*n)` -/
def P9564185442620591382.Spec : Prop :=
  ∀ n, P9564185442620591382.a n = A007556 n

end A007556

/-! ## A007556.P10030684087950145293

`A004382(n)/n*a(floor(acot(n)))` with `a(0)=1`
-/

namespace A007556.P10030684087950145293
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A004382 n : ℚ) / (n : ℚ) * a ⌊SequenceMachineLib.acot (n : ℝ)⌋.toNat

end

end A007556.P10030684087950145293

namespace A007556

/-- `A004382(n)/n*a(floor(acot(n)))` -/
def P10030684087950145293.Spec : Prop :=
  ∀ n, P10030684087950145293.a n = (A007556 n : ℚ)

end A007556

/-! ## A007556.P16060323985645469811

`A004382(n)/n*a(A000038(n))` with `a(0)=1`
-/

namespace A007556.P16060323985645469811
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A004382 n : ℚ) / (n : ℚ) * a (A000038 n).toNat

end

end A007556.P16060323985645469811

namespace A007556

/-- `A004382(n)/n*a(A000038(n))` -/
def P16060323985645469811.Spec : Prop :=
  ∀ n, P16060323985645469811.a n = (A007556 n : ℚ)

end A007556

/-! ## A007556.P3913683893090071975

`A004382(A028310(n*a(and(2, n²))))/n` with `a(0)=1`
-/

namespace A007556.P3913683893090071975
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A004382 (A028310 (SequenceMachineLib.roundAway ((n : ℚ) * a (Nat.land 2 (n ^ 2)))).toNat).toNat : ℚ) / (n : ℚ)

end

end A007556.P3913683893090071975

namespace A007556

/-- `A004382(A028310(n*a(and(2, n²))))/n` -/
def P3913683893090071975.Spec : Prop :=
  ∀ n, P3913683893090071975.a n = (A007556 n : ℚ)

end A007556

/-! ## A007556.P424316667767316329

`A004382(A028310(n))/A028310(n)`
-/

namespace A007556.P424316667767316329
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004382 (A028310 n).toNat : ℚ) / (A028310 n : ℚ)

end

end A007556.P424316667767316329

namespace A007556

/-- `A004382(A028310(n))/A028310(n)` -/
def P424316667767316329.Spec : Prop :=
  ∀ n, P424316667767316329.a n = (A007556 n : ℚ)

end A007556

/-! ## A007556.P6543425908834671411

`A004382(n)/n*a(A048766(A048766(n))-1)` with `a(0)=1`
-/

namespace A007556.P6543425908834671411
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A004382 n : ℚ) / (n : ℚ) * a (A048766 (A048766 n).toNat - 1).toNat

end

end A007556.P6543425908834671411

namespace A007556

/-- `A004382(n)/n*a(A048766(A048766(n))-1)` -/
def P6543425908834671411.Spec : Prop :=
  ∀ n, P6543425908834671411.a n = (A007556 n : ℚ)

end A007556

/-!
# A007557: Shifts left when inverse Moebius transform applied twice.

The programs for A007557, there is no canonical definition to state claims against.
-/

/-! ## A007557.P10358930458179413246

`A326786(A098915(n+1))+A049618(n)`
-/

namespace A007557.P10358930458179413246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326786 (A098915 (n + 1)).toNat + A049618 n

end

end A007557.P10358930458179413246

/-!
# A007558: Shifts 2 places left when e.g.f. is squared.

The programs for A007558, there is no canonical definition to state claims against.
-/

/-! ## A007558.P16754421856847123244

`A110656(A148398(n)+n²)`
-/

namespace A007558.P16754421856847123244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110656 (A148398 n + (n ^ 2 : ℤ)).toNat

end

end A007558.P16754421856847123244

/-! ## A007558.P12616874024672571068

`A090970(or(A018190(n+1), A135293(n)))`
-/

namespace A007558.P12616874024672571068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090970 (Int.lor (A018190 (n + 1)) (A135293 n)).toNat

end

end A007558.P12616874024672571068

/-!
# A007559: Triple factorial numbers (3*n-2)!!! with leading 1 added.

The programs for A007559, the canonical program `A007559.P13816226348987581396` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007559 has offset 0).

The definition of A007559 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A007559.P13816226348987581396

`∑{#}[n, (-3)^(n-#)*A048994(C(n+1, 2)+#)]`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A007559

/-- `∑{#}[n, (-3)^(n-#)*A048994(C(n+1, 2)+#)]` -/
def P13816226348987581396.Spec : Prop :=
  ∀ n, P13816226348987581396.a n = (A007559 n : ℚ)

end A007559

/-! ## A007559.P2455071786993888263

`∏[floor(abs(3*n-ϕ))]`
-/

namespace A007559.P2455071786993888263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊|(3 * n : ℝ) - Real.goldenRatio|⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A007559.P2455071786993888263

namespace A007559

/-- `∏[floor(abs(3*n-ϕ))]` -/
def P2455071786993888263.Spec : Prop :=
  ∀ n, P2455071786993888263.a n = A007559 n

end A007559

/-! ## A007559.P16229348294834558341

`∏[a(n-1)+3]` with `a(0)=1, a(1)=1`
-/

namespace A007559.P16229348294834558341
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 1) + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A007559.P16229348294834558341

namespace A007559

/-- `∏[a(n-1)+3]` -/
def P16229348294834558341.Spec : Prop :=
  ∀ n, (P16229348294834558341.a n : ℤ) = A007559 n

end A007559

/-! ## A007559.P2216907513998260424

`abs(∏[2-floor(3/acot(n))])`
-/

namespace A007559.P2216907513998260424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ⌊3 / SequenceMachineLib.acot (n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∏ j ∈ Finset.range (n + 1), f1 j|

end

end A007559.P2216907513998260424

namespace A007559

/-- `abs(∏[2-floor(3/acot(n))])` -/
def P2216907513998260424.Spec : Prop :=
  ∀ n, P2216907513998260424.a n = A007559 n

end A007559

/-! ## A007559.P1076552277855064508

`(3*n-2)*a(n-1)` with `a(0)=1`
-/

namespace A007559.P1076552277855064508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((3 * n : ℤ) - 2) * a (n - 1)

end

end A007559.P1076552277855064508

namespace A007559

/-- `(3*n-2)*a(n-1)` -/
def P1076552277855064508.Spec : Prop :=
  ∀ n, P1076552277855064508.a n = A007559 n

end A007559

/-! ## A007559.P9925750758950359174

`A136214(∑[n])`
-/

namespace A007559.P9925750758950359174
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136214 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A007559.P9925750758950359174

namespace A007559

/-- `A136214(∑[n])` -/
def P9925750758950359174.Spec : Prop :=
  ∀ n, P9925750758950359174.a n = A007559 n

end A007559

/-! ## A007559.P4520019663731289773

`A136215(∑[n])`
-/

namespace A007559.P4520019663731289773
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136215 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A007559.P4520019663731289773

namespace A007559

/-- `A136215(∑[n])` -/
def P4520019663731289773.Spec : Prop :=
  ∀ n, P4520019663731289773.a n = A007559 n

end A007559

/-! ## A007559.P11288192548716732946

`A286718(∑[n])`
-/

namespace A007559.P11288192548716732946
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286718 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A007559.P11288192548716732946

namespace A007559

/-- `A286718(∑[n])` -/
def P11288192548716732946.Spec : Prop :=
  ∀ n, P11288192548716732946.a n = A007559 n

end A007559

/-! ## A007559.P16955367748130030760

`A290598(C(n, 2))`
-/

namespace A007559.P16955367748130030760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290598 (Nat.choose n 2)

end

end A007559.P16955367748130030760

namespace A007559

/-- `A290598(C(n, 2))` -/
def P16955367748130030760.Spec : Prop :=
  ∀ n, P16955367748130030760.a n = A007559 n

end A007559

/-! ## A007559.P5674255409588454811

`A203412(∑[n]+1)`
-/

namespace A007559.P5674255409588454811
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203412 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A007559.P5674255409588454811

namespace A007559

/-- `A203412(∑[n]+1)` -/
def P5674255409588454811.Spec : Prop :=
  ∀ n, P5674255409588454811.a n = A007559 n

end A007559

/-!
# A007560: Number of planted identity trees where non-root, non-leaf nodes an even distance from root are of degree 2.

The programs for A007560, there is no canonical definition to state claims against.
-/

/-! ## A007560.P15368935543250378897

`A316074(∑[n]+2)`
-/

namespace A007560.P15368935543250378897
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316074 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A007560.P15368935543250378897

/-! ## A007560.P2962245657556867871

`A204164(A027432(n))`
-/

namespace A007560.P2962245657556867871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204164 (A027432 n).toNat

end

end A007560.P2962245657556867871

/-! ## A007560.P10800404202195440620

`A111651(A130018(n))`
-/

namespace A007560.P10800404202195440620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111651 (A130018 n).toNat

end

end A007560.P10800404202195440620

/-! ## A007560.P14389362927372758628

`A329978(A350504(n))`
-/

namespace A007560.P14389362927372758628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329978 (A350504 n).toNat

end

end A007560.P14389362927372758628

/-! ## A007560.P8091398983164312020

`A102450(A032237(n+1))`
-/

namespace A007560.P8091398983164312020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102450 (A032237 (n + 1)).toNat

end

end A007560.P8091398983164312020

/-!
# A007561: Number of asymmetric rooted connected graphs where every block is a complete graph.

The programs for A007561, there is no canonical definition to state claims against.
-/

/-! ## A007561.P6907657086558184496

`A316101(∑[n+3])`
-/

namespace A007561.P6907657086558184496
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316101 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A007561.P6907657086558184496

/-!
# A007562: Number of planted trees where non-root, non-leaf nodes an even distance from root are of degree 2.

The programs for A007562, there is no canonical definition to state claims against.
-/

/-! ## A007562.P11151717539883107133

`A144018(∑[n]+2)`
-/

namespace A007562.P11151717539883107133
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144018 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A007562.P11151717539883107133

/-! ## A007562.P4084032850963880194

`A120652(∑[n+1])`
-/

namespace A007562.P4084032850963880194
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120652 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A007562.P4084032850963880194

/-! ## A007562.P14735719363259858200

`A342382(A274160(n))`
-/

namespace A007562.P14735719363259858200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342382 (A274160 n).toNat

end

end A007562.P14735719363259858200

/-! ## A007562.P16914889200501898232

`A137735(A086828(n+1))`
-/

namespace A007562.P16914889200501898232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137735 (A086828 (n + 1)).toNat

end

end A007562.P16914889200501898232

/-!
# A007563: Number of rooted connected graphs where every block is a complete graph.

The programs for A007563, there is no canonical definition to state claims against.
-/

/-! ## A007563.P12289580206069588677

`A144042(A347553(n+3))-A000007(n)`
-/

namespace A007563.P12289580206069588677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144042 (A347553 (n + 3)).toNat - A000007 n

end

end A007563.P12289580206069588677

/-! ## A007563.P4332570205789219350

`A144042(A326657(n)+A267182(n))%(n-10^n)`
-/

namespace A007563.P4332570205789219350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A144042 (A326657 n + A267182 n).toNat) ((n : ℤ) - (10 ^ n : ℤ))

end

end A007563.P4332570205789219350

/-! ## A007563.P3563018162597718541

`A057427(n)*A144042(A326657(n)+A267182(n))`
-/

namespace A007563.P3563018162597718541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A144042 (A326657 n + A267182 n).toNat

end

end A007563.P3563018162597718541

/-! ## A007563.P15659210006348623699

`A144042(A326657(n)+A267182(n))-A008966((n+1)*(n+1))`
-/

namespace A007563.P15659210006348623699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144042 (A326657 n + A267182 n).toNat - A008966 ((n + 1) * (n + 1))

end

end A007563.P15659210006348623699

/-!
# A007564: Shifts left when INVERT transform applied thrice.

The programs for A007564, the canonical program `A007564.P14076281663923295692` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007564 has offset 0).

The definition of A007564 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A007564.P14076281663923295692

`(4*(2*n-1)*a(n-1)-4*(n-2)*a(n-2))/(n+1)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007564

/-- `(4*(2*n-1)*a(n-1)-4*(n-2)*a(n-2))/(n+1)` -/
def P14076281663923295692.Spec : Prop :=
  ∀ n, P14076281663923295692.a n = (A007564 n : ℚ)

end A007564

/-! ## A007564.P10821730187041595377

`∑{#}[n, A088617(C(n+1, 2)+#)*3^#*(-2)^(n-#)]`
-/

namespace A007564.P10821730187041595377
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A088617 (Nat.choose (n + 1) 2 + k) * (3 ^ k : ℤ) : ℚ) * (-2 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A007564.P10821730187041595377

namespace A007564

/-- `∑{#}[n, A088617(C(n+1, 2)+#)*3^#*(-2)^(n-#)]` -/
def P10821730187041595377.Spec : Prop :=
  ∀ n, P10821730187041595377.a n = (A007564 n : ℚ)

end A007564

/-! ## A007564.P7968619277220584168

`ceil(A025231(n+1)/3)`
-/

namespace A007564.P7968619277220584168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A025231 (n + 1) : ℚ) / 3⌉

end

end A007564.P7968619277220584168

namespace A007564

/-- `ceil(A025231(n+1)/3)` -/
def P7968619277220584168.Spec : Prop :=
  ∀ n, P7968619277220584168.a n = A007564 n

end A007564

/-! ## A007564.P1761185601726435527

`ceil(A047891(n+1)/3)`
-/

namespace A007564.P1761185601726435527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A047891 (n + 1) : ℚ) / 3⌉

end

end A007564.P1761185601726435527

namespace A007564

/-- `ceil(A047891(n+1)/3)` -/
def P1761185601726435527.Spec : Prop :=
  ∀ n, P1761185601726435527.a n = A007564 n

end A007564

/-! ## A007564.P7430703320271572795

`A265435(∑[1+n]+1)`
-/

namespace A007564.P7430703320271572795
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265435 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A007564.P7430703320271572795

namespace A007564

/-- `A265435(∑[1+n]+1)` -/
def P7430703320271572795.Spec : Prop :=
  ∀ n, P7430703320271572795.a n = A007564 n

end A007564

/-! ## A007564.P9393001084214487886

`∑{#}[n, A131198(C(n+1, 2)+#)*3^#]`
-/

namespace A007564.P9393001084214487886
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A131198 (Nat.choose (n + 1) 2 + k) * (3 ^ k : ℤ)

end

end A007564.P9393001084214487886

namespace A007564

/-- `∑{#}[n, A131198(C(n+1, 2)+#)*3^#]` -/
def P9393001084214487886.Spec : Prop :=
  ∀ n, P9393001084214487886.a n = A007564 n

end A007564

/-! ## A007564.P5801740950478266703

`A047891(n+1)/A122553(n)`
-/

namespace A007564.P5801740950478266703
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047891 (n + 1) : ℚ) / (A122553 n : ℚ)

end

end A007564.P5801740950478266703

namespace A007564

/-- `A047891(n+1)/A122553(n)` -/
def P5801740950478266703.Spec : Prop :=
  ∀ n, P5801740950478266703.a n = (A007564 n : ℚ)

end A007564

/-! ## A007564.P15426752000538946208

`A047891(n+1)/3%A003418(n+2)`
-/

namespace A007564.P15426752000538946208
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047891 (n + 1) : ℚ) / (Int.tmod 3 (A003418 (n + 2)) : ℚ)

end

end A007564.P15426752000538946208

namespace A007564

/-- `A047891(n+1)/3%A003418(n+2)` -/
def P15426752000538946208.Spec : Prop :=
  ∀ n, P15426752000538946208.a n = (A007564 n : ℚ)

end A007564

/-! ## A007564.P1607468284235033177

`A025231(n+1)/(A019425(A005843(n))+2)`
-/

namespace A007564.P1607468284235033177
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025231 (n + 1) : ℚ) / (A019425 (A005843 n).toNat + 2 : ℚ)

end

end A007564.P1607468284235033177

namespace A007564

/-- `A025231(n+1)/(A019425(A005843(n))+2)` -/
def P1607468284235033177.Spec : Prop :=
  ∀ n, P1607468284235033177.a n = (A007564 n : ℚ)

end A007564

/-! ## A007564.P15292879250236496031

`A025231(n+1)/(A019425(A008586(n))+2)`
-/

namespace A007564.P15292879250236496031
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025231 (n + 1) : ℚ) / (A019425 (A008586 n).toNat + 2 : ℚ)

end

end A007564.P15292879250236496031

namespace A007564

/-- `A025231(n+1)/(A019425(A008586(n))+2)` -/
def P15292879250236496031.Spec : Prop :=
  ∀ n, P15292879250236496031.a n = (A007564 n : ℚ)

end A007564

/-! ## A007564.P3836022264780290788

`A025231(n+1)/(A019425(A019425(n))+2)`
-/

namespace A007564.P3836022264780290788
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025231 (n + 1) : ℚ) / (A019425 (A019425 n).toNat + 2 : ℚ)

end

end A007564.P3836022264780290788

namespace A007564

/-- `A025231(n+1)/(A019425(A019425(n))+2)` -/
def P3836022264780290788.Spec : Prop :=
  ∀ n, P3836022264780290788.a n = (A007564 n : ℚ)

end A007564

/-!
# A007565: Number of Go games with n moves.

The programs for A007565, there is no canonical definition to state claims against.
-/

/-! ## A007565.P3660652521876810997

`a(n-1)+A048289(n)` with `a(0)=1`
-/

namespace A007565.P3660652521876810997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A048289 n

end

end A007565.P3660652521876810997

/-!
# A007566: a(n+1) = (2n+3)*a(n) - 2n*a(n-1) + 8n, a(0) = 1, a(1) = 3.

The programs for A007566, the canonical program `A007566.P7723351958151328926` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007566 has offset 0).

The definition of A007566 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A007566.P7723351958151328926

`2*n*a(n-1)+(2*n-1)²` with `a(0)=1`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007566

/-- `2*n*a(n-1)+(2*n-1)²` -/
def P7723351958151328926.Spec : Prop :=
  ∀ n, P7723351958151328926.a n = A007566 n

theorem P7723351958151328926.correct : P7723351958151328926.Spec := by
  intro n
  simp only [A007566]

end A007566

/-! ## A007566.P4412948840990990479

`2*floor(e^(1/2)*n!*2^n)-(2*n+1)`
-/

namespace A007566.P4412948840990990479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊Real.exp 1 ^ ((1 : ℚ) / 2 : ℝ) * (Nat.factorial n : ℝ) * (2 ^ n : ℝ)⌋ - (2 * n + 1 : ℤ)

end

end A007566.P4412948840990990479

namespace A007566

/-- `2*floor(e^(1/2)*n!*2^n)-(2*n+1)` -/
def P4412948840990990479.Spec : Prop :=
  ∀ n, P4412948840990990479.a n = A007566 n

end A007566

/-! ## A007566.P9569849121168163119

`(2*n+1)*a(n-1)-(2*n-2)*a(n-2)+8*(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A007566.P9569849121168163119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  (2 * n + 1 : ℤ) * a (n - 1) - ((2 * n : ℤ) - 2) * a (n - 2) + 8 * ((n : ℤ) - 1)

end

end A007566.P9569849121168163119

namespace A007566

/-- `(2*n+1)*a(n-1)-(2*n-2)*a(n-2)+8*(n-1)` -/
def P9569849121168163119.Spec : Prop :=
  ∀ n, P9569849121168163119.a n = A007566 n

end A007566

/-! ## A007566.P3955708153123139779

`2*A010844(n)-(2*n+1)`
-/

namespace A007566.P3955708153123139779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A010844 n - (2 * n + 1 : ℤ)

end

end A007566.P3955708153123139779

namespace A007566

/-- `2*A010844(n)-(2*n+1)` -/
def P3955708153123139779.Spec : Prop :=
  ∀ n, P3955708153123139779.a n = A007566 n

end A007566

/-! ## A007566.P10605404683674822439

`A093302(n)+1`
-/

namespace A007566.P10605404683674822439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093302 n + 1

end

end A007566.P10605404683674822439

namespace A007566

/-- `A093302(n)+1` -/
def P10605404683674822439.Spec : Prop :=
  ∀ n, P10605404683674822439.a n = A007566 n

end A007566

/-! ## A007566.P12676344686747626947

`A077138(2*n)+1`
-/

namespace A007566.P12676344686747626947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077138 (2 * n) + 1

end

end A007566.P12676344686747626947

namespace A007566

/-- `A077138(2*n)+1` -/
def P12676344686747626947.Spec : Prop :=
  ∀ n, P12676344686747626947.a n = A007566 n

end A007566

/-! ## A007566.P12674619336835307873

`∑[abs(2-Δ[A099760(n)])]`
-/

namespace A007566.P12674619336835307873
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099760 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - (f2 (n + 1) - f2 n)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007566.P12674619336835307873

namespace A007566

/-- `∑[abs(2-Δ[A099760(n)])]` -/
def P12674619336835307873.Spec : Prop :=
  ∀ n, P12674619336835307873.a n = A007566 n

end A007566

/-! ## A007566.P9550299461411046044

`A085644(n+1)-2*n`
-/

namespace A007566.P9550299461411046044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085644 (n + 1) - (2 * n : ℤ)

end

end A007566.P9550299461411046044

namespace A007566

/-- `A085644(n+1)-2*n` -/
def P9550299461411046044.Spec : Prop :=
  ∀ n, P9550299461411046044.a n = A007566 n

end A007566

/-! ## A007566.P6619373224790760413

`A099760(n+1)-Δ[n²]`
-/

namespace A007566.P6619373224790760413
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099760 (n + 1) - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A007566.P6619373224790760413

namespace A007566

/-- `A099760(n+1)-Δ[n²]` -/
def P6619373224790760413.Spec : Prop :=
  ∀ n, P6619373224790760413.a n = A007566 n

end A007566

/-!
# A007567: Knopfmacher expansion of 1/2: a(n+1) = a(n-1)(a(n)+1)-1.

The programs for A007567, there is no canonical definition to state claims against.
-/

/-! ## A007567.P7062532726985918879

`A173094(n+1)-A035316(A003057(n+6))`
-/

namespace A007567.P7062532726985918879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173094 (n + 1) - A035316 (A003057 (n + 6)).toNat

end

end A007567.P7062532726985918879

/-! ## A007567.P17891692322209233411

`A173094(n+1)-A174965(A034691(n))`
-/

namespace A007567.P17891692322209233411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173094 (n + 1) - A174965 (A034691 n).toNat

end

end A007567.P17891692322209233411

/-! ## A007567.P15729598991216102194

`A173094(n+1)-A174965(A002426(n))`
-/

namespace A007567.P15729598991216102194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173094 (n + 1) - A174965 (A002426 n).toNat

end

end A007567.P15729598991216102194

/-! ## A007567.P9019960969627476852

`A173094(n+1)-A174965(A099234(n))`
-/

namespace A007567.P9019960969627476852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173094 (n + 1) - A174965 (A099234 n).toNat

end

end A007567.P9019960969627476852

/-!
# A007568: Knopfmacher expansion of 2/3: a(n+1) = a(n-1)(a(n)+1)-1.

The programs for A007568, there is no canonical definition to state claims against.
-/

/-! ## A007568.P4044765970586030836

`(a(n-1)+1)*a(n-2)-1` with `a(0)=4, a(1)=3, a(2)=3`
-/

namespace A007568.P4044765970586030836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 3, 3] fun n a =>
  (a (n - 1) + 1) * a (n - 2) - 1

end

end A007568.P4044765970586030836

/-! ## A007568.P2409654528217923899

`a(n-1)*a(n-2)-(1-a(n-2))` with `a(0)=4, a(1)=3, a(2)=3`
-/

namespace A007568.P2409654528217923899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 3, 3] fun n a =>
  a (n - 1) * a (n - 2) - (1 - a (n - 2))

end

end A007568.P2409654528217923899

/-! ## A007568.P8805971098578663681

`A042964(A173098(n+1))+A000038(n)`
-/

namespace A007568.P8805971098578663681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042964 (A173098 (n + 1)).toNat + A000038 n

end

end A007568.P8805971098578663681

/-!
# A007569: Number of nodes in regular n-gon with all diagonals drawn.

The programs for A007569, there is no canonical definition to state claims against.
-/

/-! ## A007569.P1879866425699853153

`A006561(n+1)+n+1`
-/

namespace A007569.P1879866425699853153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006561 (n + 1) + (n + 1 : ℤ)

end

end A007569.P1879866425699853153

/-! ## A007569.P7995027725320298219

`1+A006561(1+n)+n`
-/

namespace A007569.P7995027725320298219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A006561 (1 + n) + (n : ℤ)

end

end A007569.P7995027725320298219

/-! ## A007569.P7992133369943725635

`A135565(n+1)+1-A007678(n+1)`
-/

namespace A007569.P7992133369943725635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135565 (n + 1) + (1 - A007678 (n + 1))

end

end A007569.P7992133369943725635

/-! ## A007569.P16139796147642071993

`A135565(n+1)-A006533(n+1)+n+2`
-/

namespace A007569.P16139796147642071993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135565 (n + 1) - A006533 (n + 1) + (n + 2 : ℤ)

end

end A007569.P16139796147642071993

/-! ## A007569.P14512264578532095627

`n+1+A290465(n+1)+A290447(n+1)`
-/

namespace A007569.P14512264578532095627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + (A290465 (n + 1) + A290447 (n + 1))

end

end A007569.P14512264578532095627

/-! ## A007569.P10758882948385238948

`n+1+A290465(n+1)+C(n+1, 4)-A290461(n+1)`
-/

namespace A007569.P10758882948385238948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + (A290465 (n + 1) + ((Nat.choose (n + 1) 4 : ℤ) - A290461 (n + 1)))

end

end A007569.P10758882948385238948

/-! ## A007569.P9582578962747321654

`n+1+A000332(n+1)+A290465(n+1)-A290461(n+1)`
-/

namespace A007569.P9582578962747321654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + (A000332 (n + 1) + (A290465 (n + 1) - A290461 (n + 1)))

end

end A007569.P9582578962747321654

/-!
# A007570: a(n) = F(F(n)), where F is a Fibonacci number.

The programs for A007570, the canonical program `A007570.P1833938303993982019` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007570 has offset 0).

The definition of A007570 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(A000045(n))` (program `A007570.P1833938303993982019`, by `A007570.P1833938303993982019.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A007570.P1833938303993982019

`A000045(A000045(n))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A007570

/-- `A000045(A000045(n))` -/
def P1833938303993982019.Spec : Prop :=
  ∀ n, P1833938303993982019.a n = A007570 n

theorem P1833938303993982019.correct : P1833938303993982019.Spec := by
  intro n
  simp only [A007570]

end A007570

/-! ## A007570.P10669698273844581817

`∑[A113597(abs(n-1))]`
-/

namespace A007570.P10669698273844581817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113597 |(n : ℤ) - 1|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007570.P10669698273844581817

namespace A007570

/-- `∑[A113597(abs(n-1))]` -/
def P10669698273844581817.Spec : Prop :=
  ∀ n, P10669698273844581817.a n = A007570 n

end A007570

/-! ## A007570.P15059365239152903791

`A103609(A001588(n))`
-/

namespace A007570.P15059365239152903791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (A001588 n).toNat

end

end A007570.P15059365239152903791

namespace A007570

/-- `A103609(A001588(n))` -/
def P15059365239152903791.Spec : Prop :=
  ∀ n, P15059365239152903791.a n = A007570 n

end A007570

/-! ## A007570.P14885921222273638845

`A097637(A022350(n))`
-/

namespace A007570.P14885921222273638845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097637 (A022350 n).toNat

end

end A007570.P14885921222273638845

namespace A007570

/-- `A097637(A022350(n))` -/
def P14885921222273638845.Spec : Prop :=
  ∀ n, P14885921222273638845.a n = A007570 n

end A007570

/-!
# A007571: a(n) = largest prime factor of n^n + 1.

The programs for A007571, there is no canonical definition to state claims against.
-/

/-! ## A007571.P1868555382606913541

`A240554(2*(n+1)²)`
-/

namespace A007571.P1868555382606913541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240554 (2 * (n + 1) ^ 2)

end

end A007571.P1868555382606913541

/-!
# A007572: Generalization of the golden ratio (expansion of (5-13x)/((1+x)*(1-4x))).

The programs for A007572, the canonical program `A007572.P3580923392271336069` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007572 has offset 0).

The definition of A007572 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A007572.P3580923392271336069

`3*a(n-1)+4*a(n-2)` with `a(0)=5, a(1)=2`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007572

/-- `3*a(n-1)+4*a(n-2)` -/
def P3580923392271336069.Spec : Prop :=
  ∀ n, (P3580923392271336069.a n : ℤ) = A007572 n

theorem P3580923392271336069.correct : P3580923392271336069.Spec := by
  intro n
  simp only [A007572]

end A007572

/-! ## A007572.P4058134661265533721

`(7*4^n+18*(-1)^n)/5`
-/

namespace A007572.P4058134661265533721
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 * 4 ^ n : ℤ) + 18 * (-1) ^ n : ℚ) / 5

end

end A007572.P4058134661265533721

namespace A007572

/-- `(7*4^n+18*(-1)^n)/5` -/
def P4058134661265533721.Spec : Prop :=
  ∀ n, P4058134661265533721.a n = (A007572 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P4058134661265533721.correct : P4058134661265533721.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A007572, Nat.add_sub_cancel, A007572.P4058134661265533721.a, A007572.P3580923392271336069.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A007572, Nat.add_sub_cancel, A007572.P4058134661265533721.a, A007572.P3580923392271336069.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A007572

/-! ## A007572.P5326887549258884899

`ogf((-5+13x)/(-1+3x+4x^2))`
-/

namespace A007572.P5326887549258884899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -13] [1, -3, -4] n

end

end A007572.P5326887549258884899

namespace A007572

/-- `ogf((-5+13x)/(-1+3x+4x^2))` -/
def P5326887549258884899.Spec : Prop :=
  ∀ n, P5326887549258884899.a n = A007572 n

/-- Found by the tactic `generating_function`. -/
theorem P5326887549258884899.correct : P5326887549258884899.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A007572, Nat.add_sub_cancel, A007572.P5326887549258884899.a, A007572.P3580923392271336069.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A007572

/-! ## A007572.P10489942749634146171

`a(n-2)+lcm(3, a(n-1)+a(n-2))` with `a(0)=5, a(1)=2`
-/

namespace A007572.P10489942749634146171
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5, 2] fun n a =>
  a (n - 2) + Nat.lcm 3 (a (n - 1) + a (n - 2))

end

end A007572.P10489942749634146171

namespace A007572

/-- `a(n-2)+lcm(3, a(n-1)+a(n-2))` -/
def P10489942749634146171.Spec : Prop :=
  ∀ n, (P10489942749634146171.a n : ℤ) = A007572 n

end A007572

/-! ## A007572.P2595972596143925940

`4*a(n-1)-(a(n-1)-4*a(n-2))` with `a(0)=5, a(1)=2`
-/

namespace A007572.P2595972596143925940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 2] fun n a =>
  4 * a (n - 1) - (a (n - 1) - 4 * a (n - 2))

end

end A007572.P2595972596143925940

namespace A007572

/-- `4*a(n-1)-(a(n-1)-4*a(n-2))` -/
def P2595972596143925940.Spec : Prop :=
  ∀ n, P2595972596143925940.a n = A007572 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2595972596143925940.correct : P2595972596143925940.Spec := by
  sequence_tactic Tactics.keepers_merged [A007572] [A007572.P2595972596143925940.a, A007572.P3580923392271336069.a] []

end A007572

/-! ## A007572.P10423215442280402257

`A002042(n-1)-a(n-1)` with `a(0)=5`
-/

namespace A007572.P10423215442280402257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  A002042 (n - 1) - a (n - 1)

end

end A007572.P10423215442280402257

namespace A007572

/-- `A002042(n-1)-a(n-1)` -/
def P10423215442280402257.Spec : Prop :=
  ∀ n, P10423215442280402257.a n = A007572 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10423215442280402257.correct : P10423215442280402257.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007572] [A007572.P10423215442280402257.a, A007572.P3580923392271336069.a] [A002042, A002042.P9984433680327997589.a]

end A007572

/-! ## A007572.P515620173187638233

`6*A102900(n)-A000302(n)`
-/

namespace A007572.P515620173187638233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A102900 n - A000302 n

end

end A007572.P515620173187638233

namespace A007572

/-- `6*A102900(n)-A000302(n)` -/
def P515620173187638233.Spec : Prop :=
  ∀ n, P515620173187638233.a n = A007572 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P515620173187638233.correct : P515620173187638233.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007572] [A007572.P515620173187638233.a, A007572.P3580923392271336069.a] [A000302, A000302.P5166485833484575275.a, A102900, A102900.P3721317090696560239.a]

end A007572

/-! ## A007572.P4767856966294561828

`A015521(n)+xor(4, A108981(n))`
-/

namespace A007572.P4767856966294561828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015521 n + Int.xor 4 (A108981 n)

end

end A007572.P4767856966294561828

namespace A007572

/-- `A015521(n)+xor(4, A108981(n))` -/
def P4767856966294561828.Spec : Prop :=
  ∀ n, P4767856966294561828.a n = A007572 n

end A007572

/-! ## A007572.P13303082710441853649

`Δ[A135541(2*n)]-A135541(2*n+1)`
-/

namespace A007572.P13303082710441853649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135541 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A135541 (2 * n + 1)

end

end A007572.P13303082710441853649

namespace A007572

/-- `Δ[A135541(2*n)]-A135541(2*n+1)` -/
def P13303082710441853649.Spec : Prop :=
  ∀ n, P13303082710441853649.a n = A007572 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13303082710441853649.correct : P13303082710441853649.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007572] [A007572.P13303082710441853649.f1, A007572.P13303082710441853649.a, A007572.P3580923392271336069.a] [A135541, A135541.P4717046441647572375.a]

end A007572

/-! ## A007572.P17643865924832911889

`A118405(2*n+1)+Δ[Δ[A118405(2*n)]]`
-/

namespace A007572.P17643865924832911889
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118405 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118405 (2 * n + 1) + (f1 (n + 1) - f1 n)

end

end A007572.P17643865924832911889

namespace A007572

/-- `A118405(2*n+1)+Δ[Δ[A118405(2*n)]]` -/
def P17643865924832911889.Spec : Prop :=
  ∀ n, P17643865924832911889.a n = A007572 n

end A007572

/-!
# A007574: Patterns in a dual ring.

The programs for A007574, the canonical program `A007574.P1354935611169580180` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007574 has offset 1).

The definition of A007574 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A007574.P6824443230908893838

`ogf((1-x-x^2+x^3+x^4-2x^5)/(1-4x+4x^2+2x^3-4x^4+x^6))`
-/

namespace A007574.P6824443230908893838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -1, 1, 1, -2] [1, -4, 4, 2, -4, 0, 1] n

end

end A007574.P6824443230908893838

namespace A007574

/-- `ogf((1-x-x^2+x^3+x^4-2x^5)/(1-4x+4x^2+2x^3-4x^4+x^6))` -/
def P6824443230908893838.Spec : Prop :=
  ∀ n, P6824443230908893838.a n = A007574 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6824443230908893838.correct : P6824443230908893838.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A007574, Nat.add_sub_cancel, A007574.P6824443230908893838.a, A007574.P1354935611169580180.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A007574

/-! ## A007574.P1354935611169580180

`4*a(n-1)-4*a(n-2)-2*a(n-3)+4*a(n-4)-a(n-6)` with `a(0)=1, a(1)=3, a(2)=7, a(3)=15, a(4)=31, a(5)=60`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007574

/-- `4*a(n-1)-4*a(n-2)-2*a(n-3)+4*a(n-4)-a(n-6)` -/
def P1354935611169580180.Spec : Prop :=
  ∀ n, P1354935611169580180.a n = A007574 (n + 1)

theorem P1354935611169580180.correct : P1354935611169580180.Spec := by
  intro n
  simp only [A007574, Nat.add_sub_cancel]

end A007574

/-! ## A007574.P1177351369018339671

`A061705(1+n)-(n+1)`
-/

namespace A007574.P1177351369018339671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061705 (1 + n) - (n + 1 : ℤ)

end

end A007574.P1177351369018339671

namespace A007574

/-- `A061705(1+n)-(n+1)` -/
def P1177351369018339671.Spec : Prop :=
  ∀ n, P1177351369018339671.a n = A007574 (n + 1)

end A007574

/-! ## A007574.P6418208121316555793

`n-2+A000032(n)+a(n-2)+a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A007574.P6418208121316555793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  (n : ℤ) - 2 + (A000032 n + (a (n - 2) + a (n - 1)))

end

end A007574.P6418208121316555793

namespace A007574

/-- `n-2+A000032(n)+a(n-2)+a(n-1)` -/
def P6418208121316555793.Spec : Prop :=
  ∀ n, P6418208121316555793.a n = A007574 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6418208121316555793.correct : P6418208121316555793.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007574] [A007574.P6418208121316555793.a, A007574.P1354935611169580180.a] [A000032, A000032.P8352177345629330861.a]

end A007574

/-! ## A007574.P5209421111911984205

`A131269(n)+A023607(n)`
-/

namespace A007574.P5209421111911984205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131269 n + A023607 n

end

end A007574.P5209421111911984205

namespace A007574

/-- `A131269(n)+A023607(n)` -/
def P5209421111911984205.Spec : Prop :=
  ∀ n, P5209421111911984205.a n = A007574 (n + 1)

end A007574

/-! ## A007574.P14171163071163573873

`A029907(n+2)+A029907(n)-(n+1)`
-/

namespace A007574.P14171163071163573873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029907 (n + 2) + (A029907 n - (n + 1 : ℤ))

end

end A007574.P14171163071163573873

namespace A007574

/-- `A029907(n+2)+A029907(n)-(n+1)` -/
def P14171163071163573873.Spec : Prop :=
  ∀ n, P14171163071163573873.a n = A007574 (n + 1)

end A007574

/-! ## A007574.P3795783398999189242

`A000032(n+1)+(n+1)*(A000045(n+1)-1)`
-/

namespace A007574.P3795783398999189242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 1) + (n + 1 : ℤ) * (A000045 (n + 1) - 1)

end

end A007574.P3795783398999189242

namespace A007574

/-- `A000032(n+1)+(n+1)*(A000045(n+1)-1)` -/
def P3795783398999189242.Spec : Prop :=
  ∀ n, P3795783398999189242.a n = A007574 (n + 1)

end A007574

/-! ## A007574.P12263219717041788837

`A045925(n+1)+A065220(n)+A000071(n+2)`
-/

namespace A007574.P12263219717041788837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045925 (n + 1) + (A065220 n + A000071 (n + 2))

end

end A007574.P12263219717041788837

namespace A007574

/-- `A045925(n+1)+A065220(n)+A000071(n+2)` -/
def P12263219717041788837.Spec : Prop :=
  ∀ n, P12263219717041788837.a n = A007574 (n + 1)

end A007574

/-! ## A007574.P260381682217413953

`A029907(n)+Δ[A023610(n)]-(n+1)`
-/

namespace A007574.P260381682217413953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023610 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029907 n + (f1 (n + 1) - f1 n - (n + 1 : ℤ))

end

end A007574.P260381682217413953

namespace A007574

/-- `A029907(n)+Δ[A023610(n)]-(n+1)` -/
def P260381682217413953.Spec : Prop :=
  ∀ n, P260381682217413953.a n = A007574 (n + 1)

end A007574

/-! ## A007574.P8305804379999730150

`Δ[A136376(n+1)]-(n+1)`
-/

namespace A007574.P8305804379999730150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136376 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (n + 1 : ℤ)

end

end A007574.P8305804379999730150

namespace A007574

/-- `Δ[A136376(n+1)]-(n+1)` -/
def P8305804379999730150.Spec : Prop :=
  ∀ n, P8305804379999730150.a n = A007574 (n + 1)

end A007574

/-! ## A007574.P5915585872821052387

`Δ[n*A000045(n+2)]+A000045(n)-(n+1)`
-/

namespace A007574.P5915585872821052387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000045 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + A000045 n - (n + 1 : ℤ)

end

end A007574.P5915585872821052387

namespace A007574

/-- `Δ[n*A000045(n+2)]+A000045(n)-(n+1)` -/
def P5915585872821052387.Spec : Prop :=
  ∀ n, P5915585872821052387.a n = A007574 (n + 1)

end A007574

/-!
# A007575: Number of stable towers of 2 X 2 LEGO blocks.

The programs for A007575, there is no canonical definition to state claims against.
-/

/-! ## A007575.P15284384193515813776

`A159477(A019308(n))`
-/

namespace A007575.P15284384193515813776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159477 (A019308 n).toNat

end

end A007575.P15284384193515813776

/-! ## A007575.P9570714725687449064

`A208643(A216434(n))`
-/

namespace A007575.P9570714725687449064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208643 (A216434 n).toNat

end

end A007575.P9570714725687449064

/-! ## A007575.P5673142197355934080

`A123579(A216949(n+1))`
-/

namespace A007575.P5673142197355934080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123579 (A216949 (n + 1)).toNat

end

end A007575.P5673142197355934080

/-!
# A007576: Number of solutions to k_1 + 2*k_2 + ... + n*k_n = 0, where k_i are from {-1,0,1}, i=1..n.

The programs for A007576, there is no canonical definition to state claims against.
-/

/-! ## A007576.P12956281488042635863

`1+2*A161943(abs(n-1)+1)`
-/

namespace A007576.P12956281488042635863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A161943 (|(n : ℤ) - 1| + 1).toNat

end

end A007576.P12956281488042635863

/-! ## A007576.P632289522990387557

`A225310(A000096(A028310(n)))`
-/

namespace A007576.P632289522990387557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225310 (A000096 (A028310 n).toNat).toNat

end

end A007576.P632289522990387557

/-!
# A007577: Number of chess games with n plies (another version).

The programs for A007577, there is no canonical definition to state claims against.
-/

/-! ## A007577.P11522394282081734594

`A006494(n)-A051910(A258110(n))`
-/

namespace A007577.P11522394282081734594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006494 n - A051910 (A258110 n).toNat

end

end A007577.P11522394282081734594

/-! ## A007577.P6596888559116672208

`A048987(n)-A006926(A351017(n))`
-/

namespace A007577.P6596888559116672208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048987 n - A006926 (A351017 n).toNat

end

end A007577.P6596888559116672208

/-!
# A007578: Number of Young tableaux of height <= 7.

The programs for A007578, there is no canonical definition to state claims against.
-/

/-! ## A007578.P8603093161878697392

`A182172(A155212(n+4))`
-/

namespace A007578.P8603093161878697392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182172 (A155212 (n + 4)).toNat

end

end A007578.P8603093161878697392

/-! ## A007578.P7380154061315648263

`∑{#}[n, C(n, #)*A138540(#)]`
-/

namespace A007578.P7380154061315648263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A138540 k

end

end A007578.P7380154061315648263

/-!
# A007579: Number of Young tableaux of height <= 6.

The programs for A007579, there is no canonical definition to state claims against.
-/

/-! ## A007579.P14795622832997797181

`A182172(A052905(n+4)-2)`
-/

namespace A007579.P14795622832997797181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182172 (A052905 (n + 4) - 2).toNat

end

end A007579.P14795622832997797181

/-! ## A007579.P14161321217532822796

`A350348(A000085(n))`
-/

namespace A007579.P14161321217532822796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350348 (A000085 n).toNat

end

end A007579.P14161321217532822796

/-! ## A007579.P9977189472049766174

`A226762(A148358(n+1))`
-/

namespace A007579.P9977189472049766174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226762 (A148358 (n + 1)).toNat

end

end A007579.P9977189472049766174

/-!
# A007580: Number of Young tableaux of height <= 8.

The programs for A007580, there is no canonical definition to state claims against.
-/

/-! ## A007580.P3059736427218400846

`A182172(A051936(n+9))`
-/

namespace A007580.P3059736427218400846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182172 (A051936 (n + 9)).toNat

end

end A007580.P3059736427218400846

/-!
# A007581: a(n) = (2^n+1)*(2^n+2)/6.

The programs for A007581, the canonical program `A007581.P15232168184730947590` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007581 has offset 0).

The definition of A007581 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2^n+1)*(2^n+2)/6` (program `A007581.P846175752815856871`, by `A007581.P846175752815856871.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A007581.P10793219252667092968

`ogf((1-5x+5x^2)/(1-7x+14x^2-8x^3))`
-/

namespace A007581.P10793219252667092968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5, 5] [1, -7, 14, -8] n

end

end A007581.P10793219252667092968

namespace A007581

/-- `ogf((1-5x+5x^2)/(1-7x+14x^2-8x^3))` -/
def P10793219252667092968.Spec : Prop :=
  ∀ n, P10793219252667092968.a n = A007581 n

/-- Found by the tactic `generating_function`. -/
theorem P10793219252667092968.correct : P10793219252667092968.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A007581, Nat.add_sub_cancel, A007581.P10793219252667092968.a, A007581.P15232168184730947590.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A007581

/-! ## A007581.P846175752815856871

`(2^n+1)*(2^n+2)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A007581.P846175752815856871
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ n + 1) * (2 ^ n + 2) : ℚ) / 6

end

end A007581.P846175752815856871

namespace A007581

/-- `(2^n+1)*(2^n+2)/6` -/
def P846175752815856871.Spec : Prop :=
  ∀ n, P846175752815856871.a n = (A007581 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P846175752815856871.correct : P846175752815856871.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A007581, Nat.add_sub_cancel, A007581.P846175752815856871.a, A007581.P15232168184730947590.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A007581, Nat.add_sub_cancel, A007581.P846175752815856871.a, A007581.P15232168184730947590.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A007581

/-! ## A007581.P15232168184730947590

`7*a(n-1)-14*a(n-2)+8*a(n-3)` with `a(0)=1, a(1)=2, a(2)=5`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007581

/-- `7*a(n-1)-14*a(n-2)+8*a(n-3)` -/
def P15232168184730947590.Spec : Prop :=
  ∀ n, P15232168184730947590.a n = A007581 n

theorem P15232168184730947590.correct : P15232168184730947590.Spec := by
  intro n
  simp only [A007581]

end A007581

/-! ## A007581.P18005874949018655395

`C(2+2^n, 3)/2^n`
-/

namespace A007581.P18005874949018655395
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 + 2 ^ n) 3 : ℚ) / (2 ^ n : ℚ)

end

end A007581.P18005874949018655395

namespace A007581

/-- `C(2+2^n, 3)/2^n` -/
def P18005874949018655395.Spec : Prop :=
  ∀ n, P18005874949018655395.a n = (A007581 n : ℚ)

end A007581

/-! ## A007581.P5718591357506279476

`∑[ogf((1-5x+5x^2)/(1-6x+8x^2))]`
-/

namespace A007581.P5718591357506279476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5, 5] [1, -6, 8] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007581.P5718591357506279476

namespace A007581

/-- `∑[ogf((1-5x+5x^2)/(1-6x+8x^2))]` -/
def P5718591357506279476.Spec : Prop :=
  ∀ n, P5718591357506279476.a n = A007581 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5718591357506279476.correct : P5718591357506279476.Spec := by
  sequence_tactic Tactics.keepers_merged [A007581] [A007581.P5718591357506279476.f1, A007581.P5718591357506279476.a, A007581.P15232168184730947590.a] []

end A007581

/-! ## A007581.P2064560795316178312

`4*a(n-1)-2^(n-1)-1` with `a(0)=1`
-/

namespace A007581.P2064560795316178312
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  4 * a (n - 1) - (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - 1

end

end A007581.P2064560795316178312

namespace A007581

/-- `4*a(n-1)-2^(n-1)-1` -/
def P2064560795316178312.Spec : Prop :=
  ∀ n, P2064560795316178312.a n = (A007581 n : ℚ)

end A007581

/-! ## A007581.P4214178626601216429

`or(2^n, ∑[floor(((2^n-1)/2)²)/2])`
-/

namespace A007581.P4214178626601216429
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊(((2 ^ n : ℤ) - 1 : ℚ) / 2) ^ 2⌋ : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (2 ^ n : ℤ) (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A007581.P4214178626601216429

namespace A007581

/-- `or(2^n, ∑[floor(((2^n-1)/2)²)/2])` -/
def P4214178626601216429.Spec : Prop :=
  ∀ n, P4214178626601216429.a n = A007581 n

end A007581

/-! ## A007581.P6635464949191140983

`xor((2^n-1)*(2^n-2)/6, 2^n)`
-/

namespace A007581.P6635464949191140983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (SequenceMachineLib.roundAway (((2 ^ n : ℤ) - 1 : ℚ) * (((2 ^ n : ℤ) - 2 : ℚ) / 6))) (2 ^ n : ℤ)

end

end A007581.P6635464949191140983

namespace A007581

/-- `xor((2^n-1)*(2^n-2)/6, 2^n)` -/
def P6635464949191140983.Spec : Prop :=
  ∀ n, P6635464949191140983.a n = A007581 n

end A007581

/-! ## A007581.P4792057411226509129

`2*(3*a(n-1)-4*a(n-2))+1` with `a(0)=1, a(1)=2`
-/

namespace A007581.P4792057411226509129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * (3 * a (n - 1) - 4 * a (n - 2)) + 1

end

end A007581.P4792057411226509129

namespace A007581

/-- `2*(3*a(n-1)-4*a(n-2))+1` -/
def P4792057411226509129.Spec : Prop :=
  ∀ n, P4792057411226509129.a n = A007581 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4792057411226509129.correct : P4792057411226509129.Spec := by
  sequence_tactic Tactics.keepers_merged [A007581] [A007581.P4792057411226509129.a, A007581.P15232168184730947590.a] []

end A007581

/-! ## A007581.P13957785522989506687

`A076024(n)+1`
-/

namespace A007581.P13957785522989506687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076024 n + 1

end

end A007581.P13957785522989506687

namespace A007581

/-- `A076024(n)+1` -/
def P13957785522989506687.Spec : Prop :=
  ∀ n, P13957785522989506687.a n = A007581 n

end A007581

/-! ## A007581.P18184823134071426002

`A124303(n+1)`
-/

namespace A007581.P18184823134071426002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124303 (n + 1)

end

end A007581.P18184823134071426002

namespace A007581

/-- `A124303(n+1)` -/
def P18184823134071426002.Spec : Prop :=
  ∀ n, P18184823134071426002.a n = A007581 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18184823134071426002.correct : P18184823134071426002.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007581] [A007581.P18184823134071426002.a, A007581.P15232168184730947590.a] [A124303, A124303.P8489952751879569892.a]

end A007581

/-! ## A007581.P7925926622128249737

`A056505(Δ[n²])`
-/

namespace A007581.P7925926622128249737
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056505 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A007581.P7925926622128249737

namespace A007581

/-- `A056505(Δ[n²])` -/
def P7925926622128249737.Spec : Prop :=
  ∀ n, P7925926622128249737.a n = A007581 n

end A007581

/-! ## A007581.P1018642383035256233

`A006095(n)+2^n`
-/

namespace A007581.P1018642383035256233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006095 n + (2 ^ n : ℤ)

end

end A007581.P1018642383035256233

namespace A007581

/-- `A006095(n)+2^n` -/
def P1018642383035256233.Spec : Prop :=
  ∀ n, P1018642383035256233.a n = A007581 n

end A007581

/-! ## A007581.P3929721443228401511

`∑{d}[n+1, A056275(#)]`
-/

namespace A007581.P3929721443228401511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A056275 d

end

end A007581.P3929721443228401511

namespace A007581

/-- `∑{d}[n+1, A056275(#)]` -/
def P3929721443228401511.Spec : Prop :=
  ∀ n, P3929721443228401511.a n = A007581 n

end A007581

/-! ## A007581.P8305028905914112999

`Δ[abs(1-∑[A124303(n)])]`
-/

namespace A007581.P8305028905914112999
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124303 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - ∑ j ∈ Finset.range (n + 1), f2 j|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A007581.P8305028905914112999

namespace A007581

/-- `Δ[abs(1-∑[A124303(n)])]` -/
def P8305028905914112999.Spec : Prop :=
  ∀ n, P8305028905914112999.a n = A007581 n

end A007581

/-! ## A007581.P6403313981376947831

`∑{d}[2*n+1, A056478(#)]`
-/

namespace A007581.P6403313981376947831
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A056478 d

end

end A007581.P6403313981376947831

namespace A007581

/-- `∑{d}[2*n+1, A056478(#)]` -/
def P6403313981376947831.Spec : Prop :=
  ∀ n, P6403313981376947831.a n = A007581 n

end A007581

/-! ## A007581.P9500225357896119813

`∑{d}[2*n+1, A056515(#)]`
-/

namespace A007581.P9500225357896119813
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A056515 d

end

end A007581.P9500225357896119813

namespace A007581

/-- `∑{d}[2*n+1, A056515(#)]` -/
def P9500225357896119813.Spec : Prop :=
  ∀ n, P9500225357896119813.a n = A007581 n

end A007581

/-! ## A007581.P11772571026906810225

`∑{#}[n, C(n, #)*A124302(#)]`
-/

namespace A007581.P11772571026906810225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A124302 k

end

end A007581.P11772571026906810225

namespace A007581

/-- `∑{#}[n, C(n, #)*A124302(#)]` -/
def P11772571026906810225.Spec : Prop :=
  ∀ n, P11772571026906810225.a n = A007581 n

end A007581

/-! ## A007581.P17795996001710540430

`A007582(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A007581.P17795996001710540430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A007582 (n - 1) + a (n - 1)

end

end A007581.P17795996001710540430

namespace A007581

/-- `A007582(n-1)+a(n-1)` -/
def P17795996001710540430.Spec : Prop :=
  ∀ n, P17795996001710540430.a n = A007581 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17795996001710540430.correct : P17795996001710540430.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007581] [A007581.P17795996001710540430.a, A007581.P15232168184730947590.a] [A007582, A007582.P14418958717774849752.a]

end A007581

/-! ## A007581.P269485177952619305

`A222939(n+2)-a(n-1)` with `a(0)=1`
-/

namespace A007581.P269485177952619305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A222939 (n + 2) - a (n - 1)

end

end A007581.P269485177952619305

namespace A007581

/-- `A222939(n+2)-a(n-1)` -/
def P269485177952619305.Spec : Prop :=
  ∀ n, P269485177952619305.a n = A007581 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P269485177952619305.correct : P269485177952619305.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007581] [A007581.P269485177952619305.a, A007581.P15232168184730947590.a] [A222939, A222939.P2381887297888790042.a, A087440, A087440.P10551969242939972727.a]

end A007581

/-!
# A007582: a(n) = 2^(n-1)*(1+2^n).

The programs for A007582, the canonical program `A007582.P14418958717774849752` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007582 has offset 0).

The definition of A007582 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^(n-1)*(1+2^n)` (program `A007582.P1025302683331789233`, by `A007582.P1025302683331789233.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A007582.P10735665134725498469

`ogf((1-3x)/(1-6x+8x^2))`
-/

namespace A007582.P10735665134725498469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3] [1, -6, 8] n

end

end A007582.P10735665134725498469

namespace A007582

/-- `ogf((1-3x)/(1-6x+8x^2))` -/
def P10735665134725498469.Spec : Prop :=
  ∀ n, P10735665134725498469.a n = A007582 n

/-- Found by the tactic `generating_function`. -/
theorem P10735665134725498469.correct : P10735665134725498469.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A007582, Nat.add_sub_cancel, A007582.P10735665134725498469.a, A007582.P14418958717774849752.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A007582

/-! ## A007582.P1025302683331789233

`2^(n-1)*(1+2^n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A007582.P1025302683331789233
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (1 + 2 ^ n : ℚ)

end

end A007582.P1025302683331789233

namespace A007582

/-- `2^(n-1)*(1+2^n)` -/
def P1025302683331789233.Spec : Prop :=
  ∀ n, P1025302683331789233.a n = (A007582 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P1025302683331789233.correct : P1025302683331789233.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A007582, Nat.add_sub_cancel, A007582.P1025302683331789233.a, A007582.P14418958717774849752.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A007582, Nat.add_sub_cancel, A007582.P1025302683331789233.a, A007582.P14418958717774849752.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A007582

/-! ## A007582.P14418958717774849752

`6*a(n-1)-8*a(n-2)` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007582

/-- `6*a(n-1)-8*a(n-2)` -/
def P14418958717774849752.Spec : Prop :=
  ∀ n, P14418958717774849752.a n = A007582 n

theorem P14418958717774849752.correct : P14418958717774849752.Spec := by
  intro n
  simp only [A007582]

end A007582

/-! ## A007582.P2760792800620420653

`∑{#}[floor(n/2), C(n, 2*#)*3^(n-2*#)]`
-/

namespace A007582.P2760792800620420653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose n (2 * k) : ℚ) * (3 : ℚ) ^ ((n : ℤ) - (2 * k : ℤ) : ℤ)

end

end A007582.P2760792800620420653

namespace A007582

/-- `∑{#}[floor(n/2), C(n, 2*#)*3^(n-2*#)]` -/
def P2760792800620420653.Spec : Prop :=
  ∀ n, P2760792800620420653.a n = (A007582 n : ℚ)

end A007582

/-! ## A007582.P8064775090267353427

`A000079(n)+A006516(n)`
-/

namespace A007582.P8064775090267353427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n + A006516 n

end

end A007582.P8064775090267353427

namespace A007582

/-- `A000079(n)+A006516(n)` -/
def P8064775090267353427.Spec : Prop :=
  ∀ n, P8064775090267353427.a n = A007582 n

end A007582

/-! ## A007582.P8921171808897651962

`C(1+2^n, 2)`
-/

namespace A007582.P8921171808897651962
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + 2 ^ n) 2

end

end A007582.P8921171808897651962

namespace A007582

/-- `C(1+2^n, 2)` -/
def P8921171808897651962.Spec : Prop :=
  ∀ n, (P8921171808897651962.a n : ℤ) = A007582 n

end A007582

/-! ## A007582.P7027474527282334175

`A028403(n+1)/4`
-/

namespace A007582.P7027474527282334175
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028403 (n + 1) : ℚ) / 4

end

end A007582.P7027474527282334175

namespace A007582

/-- `A028403(n+1)/4` -/
def P7027474527282334175.Spec : Prop :=
  ∀ n, P7027474527282334175.a n = (A007582 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P7027474527282334175.correct : P7027474527282334175.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A007582, Nat.add_sub_cancel, A007582.P7027474527282334175.a, A007582.P14418958717774849752.a, A028403, A028403.P12072581597189381239.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A007582, Nat.add_sub_cancel, A007582.P7027474527282334175.a, A007582.P14418958717774849752.a, A028403, A028403.P12072581597189381239.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A007582

/-! ## A007582.P2984879610272929225

`lcm(or(1, 2^n), ceil(2^(n-1)))`
-/

namespace A007582.P2984879610272929225
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (Nat.lor 1 (2 ^ n) : ℤ) ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

end

end A007582.P2984879610272929225

namespace A007582

/-- `lcm(or(1, 2^n), ceil(2^(n-1)))` -/
def P2984879610272929225.Spec : Prop :=
  ∀ n, (P2984879610272929225.a n : ℤ) = A007582 n

end A007582

/-! ## A007582.P7692961112063901740

`4*a(n-1)-2^(n-1)` with `a(0)=1`
-/

namespace A007582.P7692961112063901740
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  4 * a (n - 1) - (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A007582.P7692961112063901740

namespace A007582

/-- `4*a(n-1)-2^(n-1)` -/
def P7692961112063901740.Spec : Prop :=
  ∀ n, P7692961112063901740.a n = (A007582 n : ℚ)

end A007582

/-! ## A007582.P8088560454695265737

`or(ceil(2^(n-1)), ceil(4^n/2))`
-/

namespace A007582.P8088560454695265737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ ⌈(4 ^ n : ℚ) / 2⌉

end

end A007582.P8088560454695265737

namespace A007582

/-- `or(ceil(2^(n-1)), ceil(4^n/2))` -/
def P8088560454695265737.Spec : Prop :=
  ∀ n, P8088560454695265737.a n = A007582 n

end A007582

/-! ## A007582.P11675813265584627064

`xor(ceil(4^n/2), Δ[ceil(2^(n-1))])`
-/

namespace A007582.P11675813265584627064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ⌈(4 ^ n : ℚ) / 2⌉ (f1 (n + 1) - f1 n)

end

end A007582.P11675813265584627064

namespace A007582

/-- `xor(ceil(4^n/2), Δ[ceil(2^(n-1))])` -/
def P11675813265584627064.Spec : Prop :=
  ∀ n, P11675813265584627064.a n = A007582 n

end A007582

/-! ## A007582.P4763217642254103916

`a(n-1)+a(n-1)+4^(n-1)` with `a(0)=1`
-/

namespace A007582.P4763217642254103916
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) + (4 : ℚ) ^ ((n : ℤ) - 1 : ℤ))

end

end A007582.P4763217642254103916

namespace A007582

/-- `a(n-1)+a(n-1)+4^(n-1)` -/
def P4763217642254103916.Spec : Prop :=
  ∀ n, P4763217642254103916.a n = (A007582 n : ℚ)

end A007582

/-! ## A007582.P15483497858377504957

`Δ[A007581(n)]`
-/

namespace A007582.P15483497858377504957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A007582.P15483497858377504957

namespace A007582

/-- `Δ[A007581(n)]` -/
def P15483497858377504957.Spec : Prop :=
  ∀ n, P15483497858377504957.a n = A007582 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15483497858377504957.correct : P15483497858377504957.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007582] [A007582.P15483497858377504957.f1, A007582.P15483497858377504957.a, A007582.P14418958717774849752.a] [A007581, A007581.P15232168184730947590.a]

end A007582

/-! ## A007582.P5310626907615736763

`Δ[A076024(n)]`
-/

namespace A007582.P5310626907615736763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076024 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A007582.P5310626907615736763

namespace A007582

/-- `Δ[A076024(n)]` -/
def P5310626907615736763.Spec : Prop :=
  ∀ n, P5310626907615736763.a n = A007582 n

end A007582

/-! ## A007582.P5068222766094037318

`A281481(n)-1`
-/

namespace A007582.P5068222766094037318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281481 n - 1

end

end A007582.P5068222766094037318

namespace A007582

/-- `A281481(n)-1` -/
def P5068222766094037318.Spec : Prop :=
  ∀ n, P5068222766094037318.a n = A007582 n

end A007582

/-! ## A007582.P12833834893243296686

`A161168(n)/2`
-/

namespace A007582.P12833834893243296686
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A161168 n : ℚ) / 2

end

end A007582.P12833834893243296686

namespace A007582

/-- `A161168(n)/2` -/
def P12833834893243296686.Spec : Prop :=
  ∀ n, P12833834893243296686.a n = (A007582 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P12833834893243296686.correct : P12833834893243296686.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A007582, Nat.add_sub_cancel, A007582.P12833834893243296686.a, A007582.P14418958717774849752.a, A161168, A161168.P10156154460995207162.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A007582, Nat.add_sub_cancel, A007582.P12833834893243296686.a, A007582.P14418958717774849752.a, A161168, A161168.P10156154460995207162.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A007582

/-! ## A007582.P14315530556009415654

`A005418(Δ[n²])`
-/

namespace A007582.P14315530556009415654
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005418 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A007582.P14315530556009415654

namespace A007582

/-- `A005418(Δ[n²])` -/
def P14315530556009415654.Spec : Prop :=
  ∀ n, P14315530556009415654.a n = A007582 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14315530556009415654.correct : P14315530556009415654.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007582] [A007582.P14315530556009415654.f1, A007582.P14315530556009415654.a, A007582.P14418958717774849752.a] [A005418, A005418.P8346751238457652040.a]

end A007582

/-! ## A007582.P14944789005335891602

`A113980(Δ[n²])`
-/

namespace A007582.P14944789005335891602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113980 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A007582.P14944789005335891602

namespace A007582

/-- `A113980(Δ[n²])` -/
def P14944789005335891602.Spec : Prop :=
  ∀ n, P14944789005335891602.a n = A007582 n

end A007582

/-!
# A007583: a(n) = (2^(2*n + 1) + 1)/3.

The programs for A007583, the canonical program `A007583.P12280822276545964020` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007583 has offset 0).

The definition of A007583 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2^(2*n+1)+1)/3` (program `A007583.P15538584942331901894`, by `A007583.P15538584942331901894.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A007583.P14368710276004557085

`ogf((1-2x)/(1-5x+4x^2))`
-/

namespace A007583.P14368710276004557085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2] [1, -5, 4] n

end

end A007583.P14368710276004557085

namespace A007583

/-- `ogf((1-2x)/(1-5x+4x^2))` -/
def P14368710276004557085.Spec : Prop :=
  ∀ n, P14368710276004557085.a n = A007583 n

/-- Found by the tactic `generating_function`. -/
theorem P14368710276004557085.correct : P14368710276004557085.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A007583, Nat.add_sub_cancel, A007583.P14368710276004557085.a, A007583.P12280822276545964020.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A007583

/-! ## A007583.P12245091150654883236

`∑{#}[2*n, (-2)^#]`
-/

namespace A007583.P12245091150654883236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-2) ^ k

end

end A007583.P12245091150654883236

namespace A007583

/-- `∑{#}[2*n, (-2)^#]` -/
def P12245091150654883236.Spec : Prop :=
  ∀ n, P12245091150654883236.a n = A007583 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12245091150654883236.correct : P12245091150654883236.Spec := by
  sequence_tactic Tactics.keepers_merged [A007583] [A007583.P12245091150654883236.f1, A007583.P12245091150654883236.a, A007583.P12280822276545964020.a] []

end A007583

/-! ## A007583.P12280822276545964020

`4*a(n-1)-1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007583

/-- `4*a(n-1)-1` -/
def P12280822276545964020.Spec : Prop :=
  ∀ n, P12280822276545964020.a n = A007583 n

theorem P12280822276545964020.correct : P12280822276545964020.Spec := by
  intro n
  simp only [A007583]

end A007583

/-! ## A007583.P13886417096194953800

`A020988(n)+1`
-/

namespace A007583.P13886417096194953800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020988 n + 1

end

end A007583.P13886417096194953800

namespace A007583

/-- `A020988(n)+1` -/
def P13886417096194953800.Spec : Prop :=
  ∀ n, P13886417096194953800.a n = A007583 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13886417096194953800.correct : P13886417096194953800.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007583] [A007583.P13886417096194953800.a, A007583.P12280822276545964020.a] [A020988, A020988.P12877403195261082283.a]

end A007583

/-! ## A007583.P8063203405346240712

`A039301(n+1)-1`
-/

namespace A007583.P8063203405346240712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039301 (n + 1) - 1

end

end A007583.P8063203405346240712

namespace A007583

/-- `A039301(n+1)-1` -/
def P8063203405346240712.Spec : Prop :=
  ∀ n, P8063203405346240712.a n = A007583 n

end A007583

/-! ## A007583.P10110472375983378596

`A001045(2*n+1)`
-/

namespace A007583.P10110472375983378596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (2 * n + 1)

end

end A007583.P10110472375983378596

namespace A007583

/-- `A001045(2*n+1)` -/
def P10110472375983378596.Spec : Prop :=
  ∀ n, P10110472375983378596.a n = A007583 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10110472375983378596.correct : P10110472375983378596.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007583] [A007583.P10110472375983378596.a, A007583.P12280822276545964020.a] [A001045, A001045.P7867134490160464591.a]

end A007583

/-! ## A007583.P1419374364908700461

`2*A002450(n)+1`
-/

namespace A007583.P1419374364908700461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002450 n + 1

end

end A007583.P1419374364908700461

namespace A007583

/-- `2*A002450(n)+1` -/
def P1419374364908700461.Spec : Prop :=
  ∀ n, P1419374364908700461.a n = A007583 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1419374364908700461.correct : P1419374364908700461.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007583] [A007583.P1419374364908700461.a, A007583.P12280822276545964020.a] [A002450, A002450.P11965591501849022414.a]

end A007583

/-! ## A007583.P17420914582902264647

`A193652(2*n+1)`
-/

namespace A007583.P17420914582902264647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193652 (2 * n + 1)

end

end A007583.P17420914582902264647

namespace A007583

/-- `A193652(2*n+1)` -/
def P17420914582902264647.Spec : Prop :=
  ∀ n, P17420914582902264647.a n = A007583 n

end A007583

/-! ## A007583.P14712368847539439884

`4^n-A001045(2*n)`
-/

namespace A007583.P14712368847539439884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) - A001045 (2 * n)

end

end A007583.P14712368847539439884

namespace A007583

/-- `4^n-A001045(2*n)` -/
def P14712368847539439884.Spec : Prop :=
  ∀ n, P14712368847539439884.a n = A007583 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14712368847539439884.correct : P14712368847539439884.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007583] [A007583.P14712368847539439884.a, A007583.P12280822276545964020.a] [A001045, A001045.P7867134490160464591.a]

end A007583

/-! ## A007583.P15538584942331901894

`(2^(2*n+1)+1)/3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A007583.P15538584942331901894
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ (2 * n + 1) + 1 : ℚ) / 3

end

end A007583.P15538584942331901894

namespace A007583

/-- `(2^(2*n+1)+1)/3` -/
def P15538584942331901894.Spec : Prop :=
  ∀ n, P15538584942331901894.a n = (A007583 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P15538584942331901894.correct : P15538584942331901894.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A007583, Nat.add_sub_cancel, A007583.P15538584942331901894.a, A007583.P12280822276545964020.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A007583, Nat.add_sub_cancel, A007583.P15538584942331901894.a, A007583.P12280822276545964020.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A007583

/-! ## A007583.P17930405259906654303

`2^(2*(n+1))-A072197(n)`
-/

namespace A007583.P17930405259906654303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (2 * (n + 1)) : ℤ) - A072197 n

end

end A007583.P17930405259906654303

namespace A007583

/-- `2^(2*(n+1))-A072197(n)` -/
def P17930405259906654303.Spec : Prop :=
  ∀ n, P17930405259906654303.a n = A007583 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17930405259906654303.correct : P17930405259906654303.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007583] [A007583.P17930405259906654303.a, A007583.P12280822276545964020.a] [A072197, A072197.P15341297638914803562.a]

end A007583

/-! ## A007583.P4314042027891784275

`record[∑[(-2)^n]]`
-/

namespace A007583.P4314042027891784275
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A007583.P4314042027891784275

namespace A007583

/-- `record[∑[(-2)^n]]` -/
def P4314042027891784275.Spec : Prop :=
  ∀ n, P4314042027891784275.a n = A007583 n

end A007583

/-! ## A007583.P16468209929929916786

`∑[record[2^gcd(n, ∑[n])]]`
-/

namespace A007583.P16468209929929916786
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ Nat.gcd n (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007583.P16468209929929916786

namespace A007583

/-- `∑[record[2^gcd(n, ∑[n])]]` -/
def P16468209929929916786.Spec : Prop :=
  ∀ n, (P16468209929929916786.a n : ℤ) = A007583 n

end A007583

/-! ## A007583.P14438954185308728200

`lcm(4, a(n-1))-1` with `a(0)=1`
-/

namespace A007583.P14438954185308728200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Int.lcm 4 (a (n - 1)) : ℤ) - 1

end

end A007583.P14438954185308728200

namespace A007583

/-- `lcm(4, a(n-1))-1` -/
def P14438954185308728200.Spec : Prop :=
  ∀ n, P14438954185308728200.a n = A007583 n

end A007583

/-! ## A007583.P10912804565839073440

`∑[2^fo[∑[n]%(n+1)]]`
-/

namespace A007583.P10912804565839073440
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f3 j) % (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun j => f2 j = n) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007583.P10912804565839073440

namespace A007583

/-- `∑[2^fo[∑[n]%(n+1)]]` -/
def P10912804565839073440.Spec : Prop :=
  ∀ n, (P10912804565839073440.a n : ℤ) = A007583 n

end A007583

/-! ## A007583.P11179127872928130307

`a(n-1)+4^n/2` with `a(0)=1`
-/

namespace A007583.P11179127872928130307
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (4 ^ n : ℚ) / 2

end

end A007583.P11179127872928130307

namespace A007583

/-- `a(n-1)+4^n/2` -/
def P11179127872928130307.Spec : Prop :=
  ∀ n, P11179127872928130307.a n = (A007583 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P11179127872928130307.correct : P11179127872928130307.Spec := by
  sequence_tactic Tactics.keepers_merged [A007583] [A007583.P11179127872928130307.a, A007583.P12280822276545964020.a] []

end A007583

/-! ## A007583.P11556767403308747863

`or(4^n/2, a(n-1))` with `a(0)=1`
-/

namespace A007583.P11556767403308747863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (SequenceMachineLib.roundAway ((4 ^ n : ℚ) / 2)) (a (n - 1))

end

end A007583.P11556767403308747863

namespace A007583

/-- `or(4^n/2, a(n-1))` -/
def P11556767403308747863.Spec : Prop :=
  ∀ n, P11556767403308747863.a n = A007583 n

end A007583

/-! ## A007583.P10150934614973195753

`xor(4^n/2, a(n-1))` with `a(0)=1`
-/

namespace A007583.P10150934614973195753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor (SequenceMachineLib.roundAway ((4 ^ n : ℚ) / 2)) (a (n - 1))

end

end A007583.P10150934614973195753

namespace A007583

/-- `xor(4^n/2, a(n-1))` -/
def P10150934614973195753.Spec : Prop :=
  ∀ n, P10150934614973195753.a n = A007583 n

end A007583

/-! ## A007583.P12704359305837479073

`∑[2^comp[a(n-1)+2]]` with `a(0)=2`
-/

namespace A007583.P12704359305837479073
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f2 =>
  f2 (n - 1) + 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007583.P12704359305837479073

namespace A007583

/-- `∑[2^comp[a(n-1)+2]]` -/
def P12704359305837479073.Spec : Prop :=
  ∀ n, (P12704359305837479073.a n : ℤ) = A007583 n

end A007583

/-!
# A007584: 9-gonal (or enneagonal) pyramidal numbers: a(n) = n*(n+1)*(7*n-4)/6.

The programs for A007584, the canonical program `A007584.P4702603288148869977` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007584 has offset 0).

The definition of A007584 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(n+1)*(7*n-4)/6` (program `A007584.P7566891867267238012`, by `A007584.P7566891867267238012.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A007584.P18011907551029787294

`ogf((x+6x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A007584.P18011907551029787294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 6] [1, -4, 6, -4, 1] n

end

end A007584.P18011907551029787294

namespace A007584

/-- `ogf((x+6x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P18011907551029787294.Spec : Prop :=
  ∀ n, P18011907551029787294.a n = A007584 n

/-- Found by the tactic `generating_function`. -/
theorem P18011907551029787294.correct : P18011907551029787294.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A007584, Nat.add_sub_cancel, A007584.P18011907551029787294.a, A007584.P4702603288148869977.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A007584

/-! ## A007584.P17493271812242393956

`(7*n-4)*C(n+1, 2)/3`
-/

namespace A007584.P17493271812242393956
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((7 * n : ℤ) - 4) * (Nat.choose (n + 1) 2 : ℤ) : ℚ) / 3

end

end A007584.P17493271812242393956

namespace A007584

/-- `(7*n-4)*C(n+1, 2)/3` -/
def P17493271812242393956.Spec : Prop :=
  ∀ n, P17493271812242393956.a n = (A007584 n : ℚ)

end A007584

/-! ## A007584.P11304746602146461620

`C(n+2, 3)+6*C(n+1, 3)`
-/

namespace A007584.P11304746602146461620
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) 3 + 6 * Nat.choose (n + 1) 3

end

end A007584.P11304746602146461620

namespace A007584

/-- `C(n+2, 3)+6*C(n+1, 3)` -/
def P11304746602146461620.Spec : Prop :=
  ∀ n, (P11304746602146461620.a n : ℤ) = A007584 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P11304746602146461620.correct : P11304746602146461620.Spec := by
  sequence_tactic Tactics.offset_window_closers [A007584] [A007584.P11304746602146461620.a, A007584.P4702603288148869977.a] []

end A007584

/-! ## A007584.P7566891867267238012

`n*(n+1)*(7*n-4)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A007584.P7566891867267238012
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n * (n + 1) : ℤ) * ((7 * n : ℤ) - 4) : ℚ) / 6

end

end A007584.P7566891867267238012

namespace A007584

/-- `n*(n+1)*(7*n-4)/6` -/
def P7566891867267238012.Spec : Prop :=
  ∀ n, P7566891867267238012.a n = (A007584 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P7566891867267238012.correct : P7566891867267238012.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A007584, Nat.add_sub_cancel, A007584.P7566891867267238012.a, A007584.P4702603288148869977.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A007584, Nat.add_sub_cancel, A007584.P7566891867267238012.a, A007584.P4702603288148869977.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A007584

/-! ## A007584.P4702603288148869977

`3*a(n-1)-3*a(n-2)+a(n-3)+7` with `a(0)=0, a(1)=1, a(2)=10`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007584

/-- `3*a(n-1)-3*a(n-2)+a(n-3)+7` -/
def P4702603288148869977.Spec : Prop :=
  ∀ n, P4702603288148869977.a n = A007584 n

theorem P4702603288148869977.correct : P4702603288148869977.Spec := by
  intro n
  simp only [A007584]

end A007584

/-! ## A007584.P3219632873218794054

`∑{#}[n-1, (n-#)*(7*#+1)]`
-/

namespace A007584.P3219632873218794054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((n : ℤ) - (k : ℤ)) * (7 * k + 1 : ℤ)

end

end A007584.P3219632873218794054

namespace A007584

/-- `∑{#}[n-1, (n-#)*(7*#+1)]` -/
def P3219632873218794054.Spec : Prop :=
  ∀ n, P3219632873218794054.a n = A007584 n

end A007584

/-! ## A007584.P2503003544493879924

`∑[7*C(n, 2)+n]`
-/

namespace A007584.P2503003544493879924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * Nat.choose n 2 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007584.P2503003544493879924

namespace A007584

/-- `∑[7*C(n, 2)+n]` -/
def P2503003544493879924.Spec : Prop :=
  ∀ n, (P2503003544493879924.a n : ℤ) = A007584 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2503003544493879924.correct : P2503003544493879924.Spec := by
  sequence_tactic Tactics.keepers_merged [A007584] [A007584.P2503003544493879924.f1, A007584.P2503003544493879924.a, A007584.P4702603288148869977.a] []

end A007584

/-! ## A007584.P5919268955207671572

`∑[∑[a(n-1)+7]]` with `a(0)=0, a(1)=1`
-/

namespace A007584.P5919268955207671572
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  f2 (n - 1) + 7

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007584.P5919268955207671572

namespace A007584

/-- `∑[∑[a(n-1)+7]]` -/
def P5919268955207671572.Spec : Prop :=
  ∀ n, (P5919268955207671572.a n : ℤ) = A007584 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5919268955207671572.correct : P5919268955207671572.Spec := by
  sequence_tactic Tactics.keepers_merged [A007584] [A007584.P5919268955207671572.f2, A007584.P5919268955207671572.f1, A007584.P5919268955207671572.a, A007584.P4702603288148869977.a] []

end A007584

/-! ## A007584.P14759645456964007071

`∑[∑[ogf((x+6x^2)/(1-2x+x^2))]]`
-/

namespace A007584.P14759645456964007071
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 6] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007584.P14759645456964007071

namespace A007584

/-- `∑[∑[ogf((x+6x^2)/(1-2x+x^2))]]` -/
def P14759645456964007071.Spec : Prop :=
  ∀ n, P14759645456964007071.a n = A007584 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14759645456964007071.correct : P14759645456964007071.Spec := by
  sequence_tactic Tactics.keepers_merged [A007584] [A007584.P14759645456964007071.f2, A007584.P14759645456964007071.f1, A007584.P14759645456964007071.a, A007584.P4702603288148869977.a] []

end A007584

/-! ## A007584.P1924448359014865811

`C(2*n+1, 3)-C(n, 3)`
-/

namespace A007584.P1924448359014865811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n + 1) 3 : ℤ) - (Nat.choose n 3 : ℤ)

end

end A007584.P1924448359014865811

namespace A007584

/-- `C(2*n+1, 3)-C(n, 3)` -/
def P1924448359014865811.Spec : Prop :=
  ∀ n, P1924448359014865811.a n = A007584 n

end A007584

/-! ## A007584.P14370018334483429916

`∑[6-∑[a(n-1)-7]]` with `a(0)=6`
-/

namespace A007584.P14370018334483429916
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [6] fun n f2 =>
  f2 (n - 1) - 7

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007584.P14370018334483429916

namespace A007584

/-- `∑[6-∑[a(n-1)-7]]` -/
def P14370018334483429916.Spec : Prop :=
  ∀ n, P14370018334483429916.a n = A007584 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14370018334483429916.correct : P14370018334483429916.Spec := by
  sequence_tactic Tactics.keepers_merged [A007584] [A007584.P14370018334483429916.f2, A007584.P14370018334483429916.f1, A007584.P14370018334483429916.a, A007584.P4702603288148869977.a] []

end A007584

/-! ## A007584.P1184904948494978036

`C(n+2, 3)+n^3-n`
-/

namespace A007584.P1184904948494978036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 2) 3 + n ^ 3 : ℤ) - (n : ℤ)

end

end A007584.P1184904948494978036

namespace A007584

/-- `C(n+2, 3)+n^3-n` -/
def P1184904948494978036.Spec : Prop :=
  ∀ n, P1184904948494978036.a n = A007584 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1184904948494978036.correct : P1184904948494978036.Spec := by
  sequence_tactic Tactics.keepers_merged [A007584] [A007584.P1184904948494978036.a, A007584.P4702603288148869977.a] []

end A007584

/-! ## A007584.P3730091482592181514

`7*C(n+1, 3)+C(n+1, 2)`
-/

namespace A007584.P3730091482592181514
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * Nat.choose (n + 1) 3 + Nat.choose (n + 1) 2

end

end A007584.P3730091482592181514

namespace A007584

/-- `7*C(n+1, 3)+C(n+1, 2)` -/
def P3730091482592181514.Spec : Prop :=
  ∀ n, (P3730091482592181514.a n : ℤ) = A007584 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3730091482592181514.correct : P3730091482592181514.Spec := by
  sequence_tactic Tactics.keepers_merged [A007584] [A007584.P3730091482592181514.a, A007584.P4702603288148869977.a] []

end A007584

/-! ## A007584.P3259014372982599993

`∑[∑[n]]+(n+1)*lcm(n, n-1)`
-/

namespace A007584.P3259014372982599993
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1) * Int.lcm (n : ℤ) ((n : ℤ) - 1)

end

end A007584.P3259014372982599993

namespace A007584

/-- `∑[∑[n]]+(n+1)*lcm(n, n-1)` -/
def P3259014372982599993.Spec : Prop :=
  ∀ n, (P3259014372982599993.a n : ℤ) = A007584 n

end A007584

/-! ## A007584.P7165705294388195703

`∑[A001106(n)]`
-/

namespace A007584.P7165705294388195703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001106 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007584.P7165705294388195703

namespace A007584

/-- `∑[A001106(n)]` -/
def P7165705294388195703.Spec : Prop :=
  ∀ n, P7165705294388195703.a n = A007584 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7165705294388195703.correct : P7165705294388195703.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007584] [A007584.P7165705294388195703.f1, A007584.P7165705294388195703.a, A007584.P4702603288148869977.a] [A001106, A001106.P14394773760670510598.a]

end A007584

/-! ## A007584.P11403983476518917709

`∑[A389608(n)-1]`
-/

namespace A007584.P11403983476518917709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389608 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007584.P11403983476518917709

namespace A007584

/-- `∑[A389608(n)-1]` -/
def P11403983476518917709.Spec : Prop :=
  ∀ n, P11403983476518917709.a n = A007584 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11403983476518917709.correct : P11403983476518917709.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007584] [A007584.P11403983476518917709.f1, A007584.P11403983476518917709.a, A007584.P4702603288148869977.a] [A389608, A389608.P13899346501261076921.a]

end A007584

/-! ## A007584.P7093746776218993892

`∑[A139268(n)/2]`
-/

namespace A007584.P7093746776218993892
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139268 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007584.P7093746776218993892

namespace A007584

/-- `∑[A139268(n)/2]` -/
def P7093746776218993892.Spec : Prop :=
  ∀ n, P7093746776218993892.a n = (A007584 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7093746776218993892.correct : P7093746776218993892.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007584] [A007584.P7093746776218993892.f1, A007584.P7093746776218993892.a, A007584.P4702603288148869977.a] [A139268, A139268.P11340989614029244212.a]

end A007584

/-! ## A007584.P7764995458102314523

`∑[A152759(n)/3]`
-/

namespace A007584.P7764995458102314523
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152759 n : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007584.P7764995458102314523

namespace A007584

/-- `∑[A152759(n)/3]` -/
def P7764995458102314523.Spec : Prop :=
  ∀ n, P7764995458102314523.a n = (A007584 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7764995458102314523.correct : P7764995458102314523.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007584] [A007584.P7764995458102314523.f1, A007584.P7764995458102314523.a, A007584.P4702603288148869977.a] [A152759, A152759.P155447730508891097.a]

end A007584

/-! ## A007584.P11675653126880287883

`∑[A152760(n)/4]`
-/

namespace A007584.P11675653126880287883
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152760 n : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007584.P11675653126880287883

namespace A007584

/-- `∑[A152760(n)/4]` -/
def P11675653126880287883.Spec : Prop :=
  ∀ n, P11675653126880287883.a n = (A007584 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11675653126880287883.correct : P11675653126880287883.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007584] [A007584.P11675653126880287883.f1, A007584.P11675653126880287883.a, A007584.P4702603288148869977.a] [A152760, A152760.P16098557334382843204.a]

end A007584

/-! ## A007584.P11424948520115492285

`∑[A218471(n)-n]`
-/

namespace A007584.P11424948520115492285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218471 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007584.P11424948520115492285

namespace A007584

/-- `∑[A218471(n)-n]` -/
def P11424948520115492285.Spec : Prop :=
  ∀ n, P11424948520115492285.a n = A007584 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11424948520115492285.correct : P11424948520115492285.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007584] [A007584.P11424948520115492285.f1, A007584.P11424948520115492285.a, A007584.P4702603288148869977.a] [A218471, A218471.P15875399518389417074.a]

end A007584

/-!
# A007585: 10-gonal (or decagonal) pyramidal numbers: a(n) = n*(n + 1)*(8*n - 5)/6.

The programs for A007585, the canonical program `A007585.P2735823859502521581` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007585 has offset 0).

The definition of A007585 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(n+1)*(8*n-5)/6` (program `A007585.P3168451677321719123`, by `A007585.P3168451677321719123.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A007585.P12630664139668022239

`ogf((x+7x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A007585.P12630664139668022239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 7] [1, -4, 6, -4, 1] n

end

end A007585.P12630664139668022239

namespace A007585

/-- `ogf((x+7x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P12630664139668022239.Spec : Prop :=
  ∀ n, P12630664139668022239.a n = A007585 n

/-- Found by the tactic `generating_function`. -/
theorem P12630664139668022239.correct : P12630664139668022239.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A007585, Nat.add_sub_cancel, A007585.P12630664139668022239.a, A007585.P2735823859502521581.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A007585

/-! ## A007585.P11484315572355731487

`(8*n-5)*C(n+1, 2)/3`
-/

namespace A007585.P11484315572355731487
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((8 * n : ℤ) - 5) * (Nat.choose (n + 1) 2 : ℤ) : ℚ) / 3

end

end A007585.P11484315572355731487

namespace A007585

/-- `(8*n-5)*C(n+1, 2)/3` -/
def P11484315572355731487.Spec : Prop :=
  ∀ n, P11484315572355731487.a n = (A007585 n : ℚ)

end A007585

/-! ## A007585.P17290386323499968677

`C(n+2, 3)+7*C(n+1, 3)`
-/

namespace A007585.P17290386323499968677
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) 3 + 7 * Nat.choose (n + 1) 3

end

end A007585.P17290386323499968677

namespace A007585

/-- `C(n+2, 3)+7*C(n+1, 3)` -/
def P17290386323499968677.Spec : Prop :=
  ∀ n, (P17290386323499968677.a n : ℤ) = A007585 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P17290386323499968677.correct : P17290386323499968677.Spec := by
  sequence_tactic Tactics.offset_window_closers [A007585] [A007585.P17290386323499968677.a, A007585.P2735823859502521581.a] []

end A007585

/-! ## A007585.P3168451677321719123

`n*(n+1)*(8*n-5)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A007585.P3168451677321719123
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n * (n + 1) : ℤ) * ((8 * n : ℤ) - 5) : ℚ) / 6

end

end A007585.P3168451677321719123

namespace A007585

/-- `n*(n+1)*(8*n-5)/6` -/
def P3168451677321719123.Spec : Prop :=
  ∀ n, P3168451677321719123.a n = (A007585 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P3168451677321719123.correct : P3168451677321719123.Spec := by
  intro n
  induction n with
  | zero => simp [A007585, A007585.P3168451677321719123.a, A007585.P2735823859502521581.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A007585, Nat.add_sub_cancel, A007585.P3168451677321719123.a, A007585.P2735823859502521581.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A007585

/-! ## A007585.P2735823859502521581

`a(n-1)+n*(4*n-3)` with `a(0)=0`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007585

/-- `a(n-1)+n*(4*n-3)` -/
def P2735823859502521581.Spec : Prop :=
  ∀ n, P2735823859502521581.a n = A007585 n

theorem P2735823859502521581.correct : P2735823859502521581.Spec := by
  intro n
  simp only [A007585]

end A007585

/-! ## A007585.P12623659595875230732

`∑{#}[n-1, (n-#)*(8*#+1)]`
-/

namespace A007585.P12623659595875230732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((n : ℤ) - (k : ℤ)) * (8 * k + 1 : ℤ)

end

end A007585.P12623659595875230732

namespace A007585

/-- `∑{#}[n-1, (n-#)*(8*#+1)]` -/
def P12623659595875230732.Spec : Prop :=
  ∀ n, P12623659595875230732.a n = A007585 n

end A007585

/-! ## A007585.P11060064081220069229

`C(n, 2)+C(Δ[n²], 3)`
-/

namespace A007585.P11060064081220069229
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 + Nat.choose ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat 3

end

end A007585.P11060064081220069229

namespace A007585

/-- `C(n, 2)+C(Δ[n²], 3)` -/
def P11060064081220069229.Spec : Prop :=
  ∀ n, (P11060064081220069229.a n : ℤ) = A007585 n

end A007585

/-! ## A007585.P16910485107799786781

`∑[8*C(n, 2)]+∑[n]`
-/

namespace A007585.P16910485107799786781
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * Nat.choose n 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A007585.P16910485107799786781

namespace A007585

/-- `∑[8*C(n, 2)]+∑[n]` -/
def P16910485107799786781.Spec : Prop :=
  ∀ n, (P16910485107799786781.a n : ℤ) = A007585 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16910485107799786781.correct : P16910485107799786781.Spec := by
  sequence_tactic Tactics.keepers_merged [A007585] [A007585.P16910485107799786781.f1, A007585.P16910485107799786781.f2, A007585.P16910485107799786781.a, A007585.P2735823859502521581.a] []

end A007585

/-! ## A007585.P18370912139447723725

`∑[∑[a(n-1)+8]]` with `a(0)=0, a(1)=1`
-/

namespace A007585.P18370912139447723725
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  f2 (n - 1) + 8

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007585.P18370912139447723725

namespace A007585

/-- `∑[∑[a(n-1)+8]]` -/
def P18370912139447723725.Spec : Prop :=
  ∀ n, (P18370912139447723725.a n : ℤ) = A007585 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18370912139447723725.correct : P18370912139447723725.Spec := by
  sequence_tactic Tactics.keepers_merged [A007585] [A007585.P18370912139447723725.f2, A007585.P18370912139447723725.f1, A007585.P18370912139447723725.a, A007585.P2735823859502521581.a] []

end A007585

/-! ## A007585.P18214066313487622885

`∑[7-∑[a(n-1)-8]]` with `a(0)=7`
-/

namespace A007585.P18214066313487622885
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [7] fun n f2 =>
  f2 (n - 1) - 8

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007585.P18214066313487622885

namespace A007585

/-- `∑[7-∑[a(n-1)-8]]` -/
def P18214066313487622885.Spec : Prop :=
  ∀ n, P18214066313487622885.a n = A007585 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18214066313487622885.correct : P18214066313487622885.Spec := by
  sequence_tactic Tactics.keepers_merged [A007585] [A007585.P18214066313487622885.f2, A007585.P18214066313487622885.f1, A007585.P18214066313487622885.a, A007585.P2735823859502521581.a] []

end A007585

/-! ## A007585.P16496627521081853108

`floor(a(n-1)-n*(3-4*n))` with `a(0)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A007585.P16496627521081853108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) - (n : ℤ) * (3 - (4 * n : ℤ))

end

end A007585.P16496627521081853108

namespace A007585

/-- `floor(a(n-1)-n*(3-4*n))` -/
def P16496627521081853108.Spec : Prop :=
  ∀ n, P16496627521081853108.a n = A007585 n

/-- Found by the tactic `unfold_ring`. -/
theorem P16496627521081853108.correct : P16496627521081853108.Spec := by
  intro n
  simp only [A007585, Nat.add_sub_cancel, A007585.P16496627521081853108.a, A007585.P2735823859502521581.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A007585

/-! ## A007585.P1326667451363710592

`(2*n)²-(2*n-(a(n-1)-n))` with `a(0)=0`
-/

namespace A007585.P1326667451363710592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ((2 * n) ^ 2 : ℤ) - ((2 * n : ℤ) - (a (n - 1) - (n : ℤ)))

end

end A007585.P1326667451363710592

namespace A007585

/-- `(2*n)²-(2*n-(a(n-1)-n))` -/
def P1326667451363710592.Spec : Prop :=
  ∀ n, P1326667451363710592.a n = A007585 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1326667451363710592.correct : P1326667451363710592.Spec := by
  sequence_tactic Tactics.keepers_merged [A007585] [A007585.P1326667451363710592.a, A007585.P2735823859502521581.a] []

end A007585

/-! ## A007585.P4664501819687324934

`∑[A001107(n)]`
-/

namespace A007585.P4664501819687324934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001107 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007585.P4664501819687324934

namespace A007585

/-- `∑[A001107(n)]` -/
def P4664501819687324934.Spec : Prop :=
  ∀ n, P4664501819687324934.a n = A007585 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4664501819687324934.correct : P4664501819687324934.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007585] [A007585.P4664501819687324934.f1, A007585.P4664501819687324934.a, A007585.P2735823859502521581.a] [A001107, A001107.P15766833630772781234.a]

end A007585

/-! ## A007585.P1245143296931077704

`∑[A054552(n)-1]`
-/

namespace A007585.P1245143296931077704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054552 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007585.P1245143296931077704

namespace A007585

/-- `∑[A054552(n)-1]` -/
def P1245143296931077704.Spec : Prop :=
  ∀ n, P1245143296931077704.a n = A007585 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1245143296931077704.correct : P1245143296931077704.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007585] [A007585.P1245143296931077704.f1, A007585.P1245143296931077704.a, A007585.P2735823859502521581.a] [A054552, A054552.P9181386657183712970.a]

end A007585

/-! ## A007585.P2723632013266734031

`∑[A139271(n)/2]`
-/

namespace A007585.P2723632013266734031
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139271 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007585.P2723632013266734031

namespace A007585

/-- `∑[A139271(n)/2]` -/
def P2723632013266734031.Spec : Prop :=
  ∀ n, P2723632013266734031.a n = (A007585 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2723632013266734031.correct : P2723632013266734031.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007585] [A007585.P2723632013266734031.f1, A007585.P2723632013266734031.a, A007585.P2735823859502521581.a] [A139271, A139271.P9268409364969855600.a]

end A007585

/-! ## A007585.P7342379884902460195

`∑[A152767(n)/3]`
-/

namespace A007585.P7342379884902460195
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152767 n : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007585.P7342379884902460195

namespace A007585

/-- `∑[A152767(n)/3]` -/
def P7342379884902460195.Spec : Prop :=
  ∀ n, P7342379884902460195.a n = (A007585 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7342379884902460195.correct : P7342379884902460195.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007585] [A007585.P7342379884902460195.f1, A007585.P7342379884902460195.a, A007585.P2735823859502521581.a] [A152767, A152767.P6665928962877378068.a]

end A007585

/-! ## A007585.P1992460809755157003

`∑[A002939(n)-n]`
-/

namespace A007585.P1992460809755157003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002939 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007585.P1992460809755157003

namespace A007585

/-- `∑[A002939(n)-n]` -/
def P1992460809755157003.Spec : Prop :=
  ∀ n, P1992460809755157003.a n = A007585 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1992460809755157003.correct : P1992460809755157003.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007585] [A007585.P1992460809755157003.f1, A007585.P1992460809755157003.a, A007585.P2735823859502521581.a] [A002939, A002939.P11095602872349887610.a]

end A007585

/-! ## A007585.P14026380982423443039

`A268684(n)-∑[n]`
-/

namespace A007585.P14026380982423443039
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268684 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A007585.P14026380982423443039

namespace A007585

/-- `A268684(n)-∑[n]` -/
def P14026380982423443039.Spec : Prop :=
  ∀ n, P14026380982423443039.a n = A007585 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14026380982423443039.correct : P14026380982423443039.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007585] [A007585.P14026380982423443039.f1, A007585.P14026380982423443039.a, A007585.P2735823859502521581.a] [A268684, A268684.P10617599458103783090.f1, A268684.P10617599458103783090.a]

end A007585

/-! ## A007585.P16644374003201614315

`A051925(n)+n^3`
-/

namespace A007585.P16644374003201614315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051925 n + (n ^ 3 : ℤ)

end

end A007585.P16644374003201614315

namespace A007585

/-- `A051925(n)+n^3` -/
def P16644374003201614315.Spec : Prop :=
  ∀ n, P16644374003201614315.a n = A007585 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16644374003201614315.correct : P16644374003201614315.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007585] [A007585.P16644374003201614315.a, A007585.P2735823859502521581.a] [A051925, A051925.P17489283095479781563.a]

end A007585

/-! ## A007585.P815931474628994744

`A000447(n)+C(n, 2)`
-/

namespace A007585.P815931474628994744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000447 n + (Nat.choose n 2 : ℤ)

end

end A007585.P815931474628994744

namespace A007585

/-- `A000447(n)+C(n, 2)` -/
def P815931474628994744.Spec : Prop :=
  ∀ n, P815931474628994744.a n = A007585 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P815931474628994744.correct : P815931474628994744.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007585] [A007585.P815931474628994744.a, A007585.P2735823859502521581.a] [A000447, A000447.P17250821094733215500.a]

end A007585

/-!
# A007586: 11-gonal (or hendecagonal) pyramidal numbers: a(n) = n*(n+1)*(3*n-2)/2.

The programs for A007586, the canonical program `A007586.P12384902928216137703` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007586 has offset 0).

The definition of A007586 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(n+1)*(3*n-2)/2` (program `A007586.P13846817365448932907`, by `A007586.P13846817365448932907.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A007586.P8303929677102601695

`ogf((x+8x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A007586.P8303929677102601695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 8] [1, -4, 6, -4, 1] n

end

end A007586.P8303929677102601695

namespace A007586

/-- `ogf((x+8x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P8303929677102601695.Spec : Prop :=
  ∀ n, P8303929677102601695.a n = A007586 n

/-- Found by the tactic `generating_function`. -/
theorem P8303929677102601695.correct : P8303929677102601695.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A007586, Nat.add_sub_cancel, A007586.P8303929677102601695.a, A007586.P12384902928216137703.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A007586

/-! ## A007586.P13846817365448932907

`n*(n+1)*(3*n-2)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A007586.P13846817365448932907
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n * (n + 1) : ℤ) * ((3 * n : ℤ) - 2) : ℚ) / 2

end

end A007586.P13846817365448932907

namespace A007586

/-- `n*(n+1)*(3*n-2)/2` -/
def P13846817365448932907.Spec : Prop :=
  ∀ n, P13846817365448932907.a n = (A007586 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P13846817365448932907.correct : P13846817365448932907.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A007586, Nat.add_sub_cancel, A007586.P13846817365448932907.a, A007586.P12384902928216137703.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A007586, Nat.add_sub_cancel, A007586.P13846817365448932907.a, A007586.P12384902928216137703.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A007586

/-! ## A007586.P12384902928216137703

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=12, a(3)=42`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007586

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P12384902928216137703.Spec : Prop :=
  ∀ n, P12384902928216137703.a n = A007586 n

theorem P12384902928216137703.correct : P12384902928216137703.Spec := by
  intro n
  simp only [A007586]

end A007586

/-! ## A007586.P17079563330950090970

`∑{#}[n-1, (n-#)*(9*#+1)]`
-/

namespace A007586.P17079563330950090970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((n : ℤ) - (k : ℤ)) * (9 * k + 1 : ℤ)

end

end A007586.P17079563330950090970

namespace A007586

/-- `∑{#}[n-1, (n-#)*(9*#+1)]` -/
def P17079563330950090970.Spec : Prop :=
  ∀ n, P17079563330950090970.a n = A007586 n

end A007586

/-! ## A007586.P7567272129239917143

`∑[9*C(n, 2)+n]`
-/

namespace A007586.P7567272129239917143
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 * Nat.choose n 2 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007586.P7567272129239917143

namespace A007586

/-- `∑[9*C(n, 2)+n]` -/
def P7567272129239917143.Spec : Prop :=
  ∀ n, (P7567272129239917143.a n : ℤ) = A007586 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7567272129239917143.correct : P7567272129239917143.Spec := by
  sequence_tactic Tactics.keepers_merged [A007586] [A007586.P7567272129239917143.f1, A007586.P7567272129239917143.a, A007586.P12384902928216137703.a] []

end A007586

/-! ## A007586.P3751081098247608467

`∑[∑[a(n-1)+9]]` with `a(0)=0, a(1)=1`
-/

namespace A007586.P3751081098247608467
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  f2 (n - 1) + 9

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007586.P3751081098247608467

namespace A007586

/-- `∑[∑[a(n-1)+9]]` -/
def P3751081098247608467.Spec : Prop :=
  ∀ n, (P3751081098247608467.a n : ℤ) = A007586 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3751081098247608467.correct : P3751081098247608467.Spec := by
  sequence_tactic Tactics.keepers_merged [A007586] [A007586.P3751081098247608467.f2, A007586.P3751081098247608467.f1, A007586.P3751081098247608467.a, A007586.P12384902928216137703.a] []

end A007586

/-! ## A007586.P7573838501629594602

`∑[∑[ogf((x+8x^2)/(1-2x+x^2))]]`
-/

namespace A007586.P7573838501629594602
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 8] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007586.P7573838501629594602

namespace A007586

/-- `∑[∑[ogf((x+8x^2)/(1-2x+x^2))]]` -/
def P7573838501629594602.Spec : Prop :=
  ∀ n, P7573838501629594602.a n = A007586 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7573838501629594602.correct : P7573838501629594602.Spec := by
  sequence_tactic Tactics.keepers_merged [A007586] [A007586.P7573838501629594602.f2, A007586.P7573838501629594602.f1, A007586.P7573838501629594602.a, A007586.P12384902928216137703.a] []

end A007586

/-! ## A007586.P14449264640818596707

`∑[8-∑[a(n-1)-9]]` with `a(0)=8`
-/

namespace A007586.P14449264640818596707
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [8] fun n f2 =>
  f2 (n - 1) - 9

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007586.P14449264640818596707

namespace A007586

/-- `∑[8-∑[a(n-1)-9]]` -/
def P14449264640818596707.Spec : Prop :=
  ∀ n, P14449264640818596707.a n = A007586 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14449264640818596707.correct : P14449264640818596707.Spec := by
  sequence_tactic Tactics.keepers_merged [A007586] [A007586.P14449264640818596707.f2, A007586.P14449264640818596707.f1, A007586.P14449264640818596707.a, A007586.P12384902928216137703.a] []

end A007586

/-! ## A007586.P7418584107105675306

`(3*n+4)*C(n, 2)+n`
-/

namespace A007586.P7418584107105675306
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (3 * n + 4) * Nat.choose n 2 + n

end

end A007586.P7418584107105675306

namespace A007586

/-- `(3*n+4)*C(n, 2)+n` -/
def P7418584107105675306.Spec : Prop :=
  ∀ n, (P7418584107105675306.a n : ℤ) = A007586 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7418584107105675306.correct : P7418584107105675306.Spec := by
  sequence_tactic Tactics.keepers_merged [A007586] [A007586.P7418584107105675306.a, A007586.P12384902928216137703.a] []

end A007586

/-! ## A007586.P1646793935696981490

`∑[A051682(n)]`
-/

namespace A007586.P1646793935696981490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051682 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007586.P1646793935696981490

namespace A007586

/-- `∑[A051682(n)]` -/
def P1646793935696981490.Spec : Prop :=
  ∀ n, P1646793935696981490.a n = A007586 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1646793935696981490.correct : P1646793935696981490.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007586] [A007586.P1646793935696981490.f1, A007586.P1646793935696981490.a, A007586.P12384902928216137703.a] [A051682, A051682.P17765818912879362649.a]

end A007586

/-! ## A007586.P6298301058707101257

`∑[A117625(n)-1]`
-/

namespace A007586.P6298301058707101257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117625 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007586.P6298301058707101257

namespace A007586

/-- `∑[A117625(n)-1]` -/
def P6298301058707101257.Spec : Prop :=
  ∀ n, P6298301058707101257.a n = A007586 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6298301058707101257.correct : P6298301058707101257.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007586] [A007586.P6298301058707101257.f1, A007586.P6298301058707101257.a, A007586.P12384902928216137703.a] [A117625, A117625.P16162906607060122270.a]

end A007586

/-! ## A007586.P435397564670144293

`∑[A152995(n)/2]`
-/

namespace A007586.P435397564670144293
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152995 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007586.P435397564670144293

namespace A007586

/-- `∑[A152995(n)/2]` -/
def P435397564670144293.Spec : Prop :=
  ∀ n, P435397564670144293.a n = (A007586 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P435397564670144293.correct : P435397564670144293.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007586] [A007586.P435397564670144293.f1, A007586.P435397564670144293.a, A007586.P12384902928216137703.a] [A152995, A152995.P15675158223399843988.a]

end A007586

/-! ## A007586.P4174578048453783989

`∑[A153783(n)/3]`
-/

namespace A007586.P4174578048453783989
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153783 n : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007586.P4174578048453783989

namespace A007586

/-- `∑[A153783(n)/3]` -/
def P4174578048453783989.Spec : Prop :=
  ∀ n, P4174578048453783989.a n = (A007586 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4174578048453783989.correct : P4174578048453783989.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007586] [A007586.P4174578048453783989.f1, A007586.P4174578048453783989.a, A007586.P12384902928216137703.a] [A153783, A153783.P13852090379155657572.a]

end A007586

/-! ## A007586.P7298299495283309375

`∑[A062708(n)-n]`
-/

namespace A007586.P7298299495283309375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062708 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007586.P7298299495283309375

namespace A007586

/-- `∑[A062708(n)-n]` -/
def P7298299495283309375.Spec : Prop :=
  ∀ n, P7298299495283309375.a n = A007586 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7298299495283309375.correct : P7298299495283309375.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007586] [A007586.P7298299495283309375.f1, A007586.P7298299495283309375.a, A007586.P12384902928216137703.a] [A062708, A062708.P5225757423091398055.a]

end A007586

/-! ## A007586.P15590970592023970327

`n*(A005449(n)-1)`
-/

namespace A007586.P15590970592023970327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A005449 n - 1)

end

end A007586.P15590970592023970327

namespace A007586

/-- `n*(A005449(n)-1)` -/
def P15590970592023970327.Spec : Prop :=
  ∀ n, P15590970592023970327.a n = A007586 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15590970592023970327.correct : P15590970592023970327.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007586] [A007586.P15590970592023970327.a, A007586.P12384902928216137703.a] [A005449, A005449.P12864083839943164145.a]

end A007586

/-! ## A007586.P12390230572055784258

`A083127(n)/2+n`
-/

namespace A007586.P12390230572055784258
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A083127 n : ℚ) / 2 + (n : ℚ)

end

end A007586.P12390230572055784258

namespace A007586

/-- `A083127(n)/2+n` -/
def P12390230572055784258.Spec : Prop :=
  ∀ n, P12390230572055784258.a n = (A007586 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P12390230572055784258.correct : P12390230572055784258.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A007586, Nat.add_sub_cancel, A007586.P12390230572055784258.a, A007586.P12384902928216137703.a, A083127, A083127.P13350646007919024394.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A007586, Nat.add_sub_cancel, A007586.P12390230572055784258.a, A007586.P12384902928216137703.a, A083127, A083127.P13350646007919024394.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A007586

/-! ## A007586.P4063763499128434971

`n*(A104249(n)-2)`
-/

namespace A007586.P4063763499128434971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A104249 n - 2)

end

end A007586.P4063763499128434971

namespace A007586

/-- `n*(A104249(n)-2)` -/
def P4063763499128434971.Spec : Prop :=
  ∀ n, P4063763499128434971.a n = A007586 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4063763499128434971.correct : P4063763499128434971.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007586] [A007586.P4063763499128434971.a, A007586.P12384902928216137703.a] [A104249, A104249.P14664189962821564658.a]

end A007586

/-! ## A007586.P17074145852924729206

`A294315(n)/2-n`
-/

namespace A007586.P17074145852924729206
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A294315 n : ℚ) / 2 - (n : ℚ)

end

end A007586.P17074145852924729206

namespace A007586

/-- `A294315(n)/2-n` -/
def P17074145852924729206.Spec : Prop :=
  ∀ n, P17074145852924729206.a n = (A007586 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P17074145852924729206.correct : P17074145852924729206.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A007586, Nat.add_sub_cancel, A007586.P17074145852924729206.a, A007586.P12384902928216137703.a, A294315, A294315.P3866111110080714343.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A007586, Nat.add_sub_cancel, A007586.P17074145852924729206.a, A007586.P12384902928216137703.a, A294315, A294315.P3866111110080714343.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A007586

/-! ## A007586.P13441240929250992253

`abs(∑[n]*A112335(n))`
-/

namespace A007586.P13441240929250992253
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A112335 n|

end

end A007586.P13441240929250992253

namespace A007586

/-- `abs(∑[n]*A112335(n))` -/
def P13441240929250992253.Spec : Prop :=
  ∀ n, P13441240929250992253.a n = A007586 n

end A007586

/-! ## A007586.P9848718554860416008

`∑[A180223(n)-n²]`
-/

namespace A007586.P9848718554860416008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180223 n - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007586.P9848718554860416008

namespace A007586

/-- `∑[A180223(n)-n²]` -/
def P9848718554860416008.Spec : Prop :=
  ∀ n, P9848718554860416008.a n = A007586 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9848718554860416008.correct : P9848718554860416008.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007586] [A007586.P9848718554860416008.f1, A007586.P9848718554860416008.a, A007586.P12384902928216137703.a] [A180223, A180223.P16620297182991990532.a]

end A007586

/-!
# A007587: 12-gonal (or dodecagonal) pyramidal numbers: a(n) = n*(n+1)*(10*n-7)/6.

The programs for A007587, the canonical program `A007587.P15660605891021761356` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007587 has offset 0).

The definition of A007587 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(n+1)*(10*n-7)/6` (program `A007587.P11614431624068428319`, by `A007587.P11614431624068428319.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A007587.P9421387191446326115

`ogf((x+9x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A007587.P9421387191446326115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 9] [1, -4, 6, -4, 1] n

end

end A007587.P9421387191446326115

namespace A007587

/-- `ogf((x+9x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P9421387191446326115.Spec : Prop :=
  ∀ n, P9421387191446326115.a n = A007587 n

/-- Found by the tactic `generating_function`. -/
theorem P9421387191446326115.correct : P9421387191446326115.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A007587, Nat.add_sub_cancel, A007587.P9421387191446326115.a, A007587.P15660605891021761356.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A007587

/-! ## A007587.P4181675695979670200

`(10*n-7)*C(n+1, 2)/3`
-/

namespace A007587.P4181675695979670200
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((10 * n : ℤ) - 7) * (Nat.choose (n + 1) 2 : ℤ) : ℚ) / 3

end

end A007587.P4181675695979670200

namespace A007587

/-- `(10*n-7)*C(n+1, 2)/3` -/
def P4181675695979670200.Spec : Prop :=
  ∀ n, P4181675695979670200.a n = (A007587 n : ℚ)

end A007587

/-! ## A007587.P11614431624068428319

`n*(n+1)*(10*n-7)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A007587.P11614431624068428319
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n * (n + 1) : ℤ) * ((10 * n : ℤ) - 7) : ℚ) / 6

end

end A007587.P11614431624068428319

namespace A007587

/-- `n*(n+1)*(10*n-7)/6` -/
def P11614431624068428319.Spec : Prop :=
  ∀ n, P11614431624068428319.a n = (A007587 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P11614431624068428319.correct : P11614431624068428319.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A007587, Nat.add_sub_cancel, A007587.P11614431624068428319.a, A007587.P15660605891021761356.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A007587, Nat.add_sub_cancel, A007587.P11614431624068428319.a, A007587.P15660605891021761356.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A007587

/-! ## A007587.P15660605891021761356

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=13, a(3)=46`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007587

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P15660605891021761356.Spec : Prop :=
  ∀ n, P15660605891021761356.a n = A007587 n

theorem P15660605891021761356.correct : P15660605891021761356.Spec := by
  intro n
  simp only [A007587]

end A007587

/-! ## A007587.P14279057650786965230

`∑[10*C(n, 2)+n]`
-/

namespace A007587.P14279057650786965230
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * Nat.choose n 2 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007587.P14279057650786965230

namespace A007587

/-- `∑[10*C(n, 2)+n]` -/
def P14279057650786965230.Spec : Prop :=
  ∀ n, (P14279057650786965230.a n : ℤ) = A007587 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14279057650786965230.correct : P14279057650786965230.Spec := by
  sequence_tactic Tactics.keepers_merged [A007587] [A007587.P14279057650786965230.f1, A007587.P14279057650786965230.a, A007587.P15660605891021761356.a] []

end A007587

/-! ## A007587.P5941912555871723808

`∑[∑[a(n-1)+10]]` with `a(0)=0, a(1)=1`
-/

namespace A007587.P5941912555871723808
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  f2 (n - 1) + 10

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007587.P5941912555871723808

namespace A007587

/-- `∑[∑[a(n-1)+10]]` -/
def P5941912555871723808.Spec : Prop :=
  ∀ n, (P5941912555871723808.a n : ℤ) = A007587 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5941912555871723808.correct : P5941912555871723808.Spec := by
  sequence_tactic Tactics.keepers_merged [A007587] [A007587.P5941912555871723808.f2, A007587.P5941912555871723808.f1, A007587.P5941912555871723808.a, A007587.P15660605891021761356.a] []

end A007587

/-! ## A007587.P10324706087548364930

`∑[9-∑[a(n-1)-10]]` with `a(0)=9`
-/

namespace A007587.P10324706087548364930
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [9] fun n f2 =>
  f2 (n - 1) - 10

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007587.P10324706087548364930

namespace A007587

/-- `∑[9-∑[a(n-1)-10]]` -/
def P10324706087548364930.Spec : Prop :=
  ∀ n, P10324706087548364930.a n = A007587 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10324706087548364930.correct : P10324706087548364930.Spec := by
  sequence_tactic Tactics.keepers_merged [A007587] [A007587.P10324706087548364930.f2, A007587.P10324706087548364930.f1, A007587.P10324706087548364930.a, A007587.P15660605891021761356.a] []

end A007587

/-! ## A007587.P5034661010084376127

`10*C(n+1, 3)+C(n+1, 2)`
-/

namespace A007587.P5034661010084376127
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * Nat.choose (n + 1) 3 + Nat.choose (n + 1) 2

end

end A007587.P5034661010084376127

namespace A007587

/-- `10*C(n+1, 3)+C(n+1, 2)` -/
def P5034661010084376127.Spec : Prop :=
  ∀ n, (P5034661010084376127.a n : ℤ) = A007587 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5034661010084376127.correct : P5034661010084376127.Spec := by
  sequence_tactic Tactics.keepers_merged [A007587] [A007587.P5034661010084376127.a, A007587.P15660605891021761356.a] []

end A007587

/-! ## A007587.P14058602632975779093

`a(n-1)+n*(5*n-4)` with `a(0)=0`
-/

namespace A007587.P14058602632975779093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (n : ℤ) * ((5 * n : ℤ) - 4)

end

end A007587.P14058602632975779093

namespace A007587

/-- `a(n-1)+n*(5*n-4)` -/
def P14058602632975779093.Spec : Prop :=
  ∀ n, P14058602632975779093.a n = A007587 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14058602632975779093.correct : P14058602632975779093.Spec := by
  sequence_tactic Tactics.keepers_merged [A007587] [A007587.P14058602632975779093.a, A007587.P15660605891021761356.a] []

end A007587

/-! ## A007587.P10818460723606531056

`∑[A051624(n)]`
-/

namespace A007587.P10818460723606531056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051624 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007587.P10818460723606531056

namespace A007587

/-- `∑[A051624(n)]` -/
def P10818460723606531056.Spec : Prop :=
  ∀ n, P10818460723606531056.a n = A007587 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10818460723606531056.correct : P10818460723606531056.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007587] [A007587.P10818460723606531056.f1, A007587.P10818460723606531056.a, A007587.P15660605891021761356.a] [A051624, A051624.P2353499915457724243.a]

end A007587

/-! ## A007587.P5895653290339442776

`∑[A190816(n)-1]`
-/

namespace A007587.P5895653290339442776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190816 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007587.P5895653290339442776

namespace A007587

/-- `∑[A190816(n)-1]` -/
def P5895653290339442776.Spec : Prop :=
  ∀ n, P5895653290339442776.a n = A007587 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5895653290339442776.correct : P5895653290339442776.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007587] [A007587.P5895653290339442776.f1, A007587.P5895653290339442776.a, A007587.P15660605891021761356.a] [A190816, A190816.P8283183310090663644.a]

end A007587

/-! ## A007587.P16274390594544056356

`∑[A152965(n)/2]`
-/

namespace A007587.P16274390594544056356
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152965 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007587.P16274390594544056356

namespace A007587

/-- `∑[A152965(n)/2]` -/
def P16274390594544056356.Spec : Prop :=
  ∀ n, P16274390594544056356.a n = (A007587 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16274390594544056356.correct : P16274390594544056356.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007587] [A007587.P16274390594544056356.f1, A007587.P16274390594544056356.a, A007587.P15660605891021761356.a] [A152965, A152965.P8792226006321906066.a]

end A007587

/-! ## A007587.P7765321036295713944

`∑[A153448(n)/3]`
-/

namespace A007587.P7765321036295713944
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153448 n : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007587.P7765321036295713944

namespace A007587

/-- `∑[A153448(n)/3]` -/
def P7765321036295713944.Spec : Prop :=
  ∀ n, P7765321036295713944.a n = (A007587 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7765321036295713944.correct : P7765321036295713944.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007587] [A007587.P7765321036295713944.f1, A007587.P7765321036295713944.a, A007587.P15660605891021761356.a] [A153448, A153448.P13695387970658973347.a]

end A007587

/-! ## A007587.P5208245897733669641

`∑[A135706(n)-n]`
-/

namespace A007587.P5208245897733669641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135706 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007587.P5208245897733669641

namespace A007587

/-- `∑[A135706(n)-n]` -/
def P5208245897733669641.Spec : Prop :=
  ∀ n, P5208245897733669641.a n = A007587 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5208245897733669641.correct : P5208245897733669641.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007587] [A007587.P5208245897733669641.f1, A007587.P5208245897733669641.a, A007587.P15660605891021761356.a] [A135706, A135706.P11401560679944584335.a]

end A007587

/-! ## A007587.P11993510273887263501

`A004466(n)+C(n, 2)`
-/

namespace A007587.P11993510273887263501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004466 n + (Nat.choose n 2 : ℤ)

end

end A007587.P11993510273887263501

namespace A007587

/-- `A004466(n)+C(n, 2)` -/
def P11993510273887263501.Spec : Prop :=
  ∀ n, P11993510273887263501.a n = A007587 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11993510273887263501.correct : P11993510273887263501.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007587] [A007587.P11993510273887263501.a, A007587.P15660605891021761356.a] [A004466, A004466.P11767468550851547535.a]

end A007587

/-! ## A007587.P249966641429993176

`∑[A139267(n)-n²]`
-/

namespace A007587.P249966641429993176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139267 n - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007587.P249966641429993176

namespace A007587

/-- `∑[A139267(n)-n²]` -/
def P249966641429993176.Spec : Prop :=
  ∀ n, P249966641429993176.a n = A007587 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P249966641429993176.correct : P249966641429993176.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007587] [A007587.P249966641429993176.f1, A007587.P249966641429993176.a, A007587.P15660605891021761356.a] [A139267, A139267.P13870518576682485828.a]

end A007587

/-! ## A007587.P1761399814146149230

`2*A002413(n)-∑[n]`
-/

namespace A007587.P1761399814146149230
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002413 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A007587.P1761399814146149230

namespace A007587

/-- `2*A002413(n)-∑[n]` -/
def P1761399814146149230.Spec : Prop :=
  ∀ n, P1761399814146149230.a n = A007587 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1761399814146149230.correct : P1761399814146149230.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007587] [A007587.P1761399814146149230.f1, A007587.P1761399814146149230.a, A007587.P15660605891021761356.a] [A002413, A002413.P712612398417191463.a]

end A007587

/-! ## A007587.P8342728566873529329

`A035005(n)-a(n-1)+n` with `a(0)=0`
-/

namespace A007587.P8342728566873529329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A035005 n - a (n - 1) + (n : ℤ)

end

end A007587.P8342728566873529329

namespace A007587

/-- `A035005(n)-a(n-1)+n` -/
def P8342728566873529329.Spec : Prop :=
  ∀ n, P8342728566873529329.a n = A007587 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8342728566873529329.correct : P8342728566873529329.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007587] [A007587.P8342728566873529329.a, A007587.P15660605891021761356.a] [A035005, A035005.P12524543425735432829.a]

end A007587

/-! ## A007587.P9367904963106957011

`∑[A145995(n+1)]-(n+1)²`
-/

namespace A007587.P9367904963106957011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145995 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((n + 1) ^ 2 : ℤ)

end

end A007587.P9367904963106957011

namespace A007587

/-- `∑[A145995(n+1)]-(n+1)²` -/
def P9367904963106957011.Spec : Prop :=
  ∀ n, P9367904963106957011.a n = A007587 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9367904963106957011.correct : P9367904963106957011.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007587] [A007587.P9367904963106957011.f1, A007587.P9367904963106957011.a, A007587.P15660605891021761356.a] [A145995, A145995.P7477718694786758229.a]

end A007587

/-! ## A007587.P13708688558015365435

`A005581(n)+A004188(n)`
-/

namespace A007587.P13708688558015365435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005581 n + A004188 n

end

end A007587.P13708688558015365435

namespace A007587

/-- `A005581(n)+A004188(n)` -/
def P13708688558015365435.Spec : Prop :=
  ∀ n, P13708688558015365435.a n = A007587 n

end A007587

/-!
# A007588: Stella octangula numbers: a(n) = n*(2*n^2 - 1).

The programs for A007588, the canonical program `A007588.P13302891266756921093` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007588 has offset 0).

The definition of A007588 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(2*n²-1)` (program `A007588.P13302891266756921093`, by `A007588.P13302891266756921093.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A007588.P13302891266756921093

`n*(2*n²-1)`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007588

/-- `n*(2*n²-1)` -/
def P13302891266756921093.Spec : Prop :=
  ∀ n, P13302891266756921093.a n = A007588 n

theorem P13302891266756921093.correct : P13302891266756921093.Spec := by
  intro n
  simp only [A007588]

end A007588

/-! ## A007588.P16308109896595821053

`ogf((x+10x^2+x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A007588.P16308109896595821053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 10, 1] [1, -4, 6, -4, 1] n

end

end A007588.P16308109896595821053

namespace A007588

/-- `ogf((x+10x^2+x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P16308109896595821053.Spec : Prop :=
  ∀ n, P16308109896595821053.a n = A007588 n

/-- Found by the tactic `generating_function`. -/
theorem P16308109896595821053.correct : P16308109896595821053.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A007588, Nat.add_sub_cancel, A007588.P16308109896595821053.a, A007588.P13302891266756921093.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A007588

/-! ## A007588.P1920172703717806554

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=14, a(3)=51`
-/

namespace A007588.P1920172703717806554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 14, 51] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A007588.P1920172703717806554

namespace A007588

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P1920172703717806554.Spec : Prop :=
  ∀ n, P1920172703717806554.a n = A007588 n

/-- Found by the tactic `recursion_induction`. -/
theorem P1920172703717806554.correct : P1920172703717806554.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A007588, Nat.add_sub_cancel, A007588.P1920172703717806554.a, A007588.P13302891266756921093.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A007588, Nat.add_sub_cancel, A007588.P1920172703717806554.a, A007588.P13302891266756921093.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A007588

/-! ## A007588.P13845925670079124290

`A004188(n)+A135503(n)`
-/

namespace A007588.P13845925670079124290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004188 n + A135503 n

end

end A007588.P13845925670079124290

namespace A007588

/-- `A004188(n)+A135503(n)` -/
def P13845925670079124290.Spec : Prop :=
  ∀ n, P13845925670079124290.a n = A007588 n

end A007588

/-! ## A007588.P9684066113714179008

`A061317(n)-A005843(n)`
-/

namespace A007588.P9684066113714179008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061317 n - A005843 n

end

end A007588.P9684066113714179008

namespace A007588

/-- `A061317(n)-A005843(n)` -/
def P9684066113714179008.Spec : Prop :=
  ∀ n, P9684066113714179008.a n = A007588 n

/-- Found by the tactic `unfold_references`. -/
theorem P9684066113714179008.correct : P9684066113714179008.Spec := by
  intro n
  simp only [A007588, Nat.add_sub_cancel, A007588.P9684066113714179008.a, A007588.P13302891266756921093.a, A005843, A005843.P3167286115683555970.a, A061317, A061317.P8488168899613189018.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007588

/-! ## A007588.P13086189894574432103

`Δ[C(n²-n, 2)]`
-/

namespace A007588.P13086189894574432103
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((n ^ 2 : ℤ) - (n : ℤ)).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A007588.P13086189894574432103

namespace A007588

/-- `Δ[C(n²-n, 2)]` -/
def P13086189894574432103.Spec : Prop :=
  ∀ n, P13086189894574432103.a n = A007588 n

end A007588

/-! ## A007588.P6610403435101826797

`-Δ[-C(n*(n-1), 2)]`
-/

namespace A007588.P6610403435101826797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(Nat.choose ((n : ℤ) * ((n : ℤ) - 1)).toNat 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f1 (n + 1) - f1 n)

end

end A007588.P6610403435101826797

namespace A007588

/-- `-Δ[-C(n*(n-1), 2)]` -/
def P6610403435101826797.Spec : Prop :=
  ∀ n, P6610403435101826797.a n = A007588 n

end A007588

/-! ## A007588.P15141510775449352619

`n*∑[a(n-1)+4]` with `a(0)=-1, a(1)=2`
-/

namespace A007588.P15141510775449352619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1, 2] fun n f1 =>
  f1 (n - 1) + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A007588.P15141510775449352619

namespace A007588

/-- `n*∑[a(n-1)+4]` -/
def P15141510775449352619.Spec : Prop :=
  ∀ n, P15141510775449352619.a n = A007588 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15141510775449352619.correct : P15141510775449352619.Spec := by
  sequence_tactic Tactics.keepers_merged [A007588] [A007588.P15141510775449352619.f1, A007588.P15141510775449352619.a, A007588.P13302891266756921093.a] []

end A007588

/-! ## A007588.P5171361804101820114

`n*(1-∑[a(n-1)-4])` with `a(0)=2`
-/

namespace A007588.P5171361804101820114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  f1 (n - 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (1 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A007588.P5171361804101820114

namespace A007588

/-- `n*(1-∑[a(n-1)-4])` -/
def P5171361804101820114.Spec : Prop :=
  ∀ n, P5171361804101820114.a n = A007588 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5171361804101820114.correct : P5171361804101820114.Spec := by
  sequence_tactic Tactics.keepers_merged [A007588] [A007588.P5171361804101820114.f1, A007588.P5171361804101820114.a, A007588.P13302891266756921093.a] []

end A007588

/-! ## A007588.P5706732157974980389

`Δ[(1-n)^4-a(n-1)]` with `a(0)=0`
-/

namespace A007588.P5706732157974980389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (1 - (n : ℤ)) ^ 4 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A007588.P5706732157974980389

namespace A007588

/-- `Δ[(1-n)^4-a(n-1)]` -/
def P5706732157974980389.Spec : Prop :=
  ∀ n, P5706732157974980389.a n = A007588 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5706732157974980389.correct : P5706732157974980389.Spec := by
  sequence_tactic Tactics.keepers_merged [A007588] [A007588.P5706732157974980389.f1, A007588.P5706732157974980389.a, A007588.P13302891266756921093.a] []

end A007588

/-! ## A007588.P9200474602312737325

`Δ[(n-1)²²]-a(n-1)` with `a(0)=0`
-/

namespace A007588.P9200474602312737325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n : ℤ) - 1) ^ 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  f1 (n + 1) - f1 n - a (n - 1)

end

end A007588.P9200474602312737325

namespace A007588

/-- `Δ[(n-1)²²]-a(n-1)` -/
def P9200474602312737325.Spec : Prop :=
  ∀ n, P9200474602312737325.a n = A007588 n

/-- Found by the tactic `induction_first_order`. -/
theorem P9200474602312737325.correct : P9200474602312737325.Spec := by
  intro n
  induction n with
  | zero => simp [A007588, A007588.P9200474602312737325.f1, A007588.P9200474602312737325.a, A007588.P13302891266756921093.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A007588, Nat.add_sub_cancel, A007588.P9200474602312737325.f1, A007588.P9200474602312737325.a, A007588.P13302891266756921093.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A007588

/-! ## A007588.P16307004765964141779

`n*(2*n*n-gcd(n, a(n-1)))` with `a(0)=0`
-/

namespace A007588.P16307004765964141779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n : ℤ) * ((2 * n * n : ℤ) - (Int.gcd (n : ℤ) (a (n - 1)) : ℤ))

end

end A007588.P16307004765964141779

namespace A007588

/-- `n*(2*n*n-gcd(n, a(n-1)))` -/
def P16307004765964141779.Spec : Prop :=
  ∀ n, P16307004765964141779.a n = A007588 n

end A007588

/-! ## A007588.P10160884617905594595

`sqrt(A277792(n))`
-/

namespace A007588.P10160884617905594595
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A277792 n : ℝ)

end

end A007588.P10160884617905594595

namespace A007588

/-- `sqrt(A277792(n))` -/
def P10160884617905594595.Spec : Prop :=
  ∀ n, P10160884617905594595.a n = (A007588 n : ℝ)

end A007588

/-! ## A007588.P7637249994927777971

`A144138(n)/4`
-/

namespace A007588.P7637249994927777971
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144138 n : ℚ) / 4

end

end A007588.P7637249994927777971

namespace A007588

/-- `A144138(n)/4` -/
def P7637249994927777971.Spec : Prop :=
  ∀ n, P7637249994927777971.a n = (A007588 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7637249994927777971.correct : P7637249994927777971.Spec := by
  intro n
  simp only [A007588, Nat.add_sub_cancel, A007588.P7637249994927777971.a, A007588.P13302891266756921093.a, A144138, A144138.P7220908367457548337.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007588

/-! ## A007588.P8808278276506812036

`A033431(n)-n`
-/

namespace A007588.P8808278276506812036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033431 n - (n : ℤ)

end

end A007588.P8808278276506812036

namespace A007588

/-- `A033431(n)-n` -/
def P8808278276506812036.Spec : Prop :=
  ∀ n, P8808278276506812036.a n = A007588 n

/-- Found by the tactic `unfold_references`. -/
theorem P8808278276506812036.correct : P8808278276506812036.Spec := by
  intro n
  simp only [A007588, Nat.add_sub_cancel, A007588.P8808278276506812036.a, A007588.P13302891266756921093.a, A033431, A033431.P14261726496554658204.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007588

/-! ## A007588.P10829733550025335537

`A033562(n)-(n+1)`
-/

namespace A007588.P10829733550025335537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033562 n - (n + 1 : ℤ)

end

end A007588.P10829733550025335537

namespace A007588

/-- `A033562(n)-(n+1)` -/
def P10829733550025335537.Spec : Prop :=
  ∀ n, P10829733550025335537.a n = A007588 n

/-- Found by the tactic `unfold_references`. -/
theorem P10829733550025335537.correct : P10829733550025335537.Spec := by
  intro n
  simp only [A007588, Nat.add_sub_cancel, A007588.P10829733550025335537.a, A007588.P13302891266756921093.a, A033562, A033562.P8318221385347379331.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007588

/-! ## A007588.P1868980451535422840

`2*A000578(n)-n`
-/

namespace A007588.P1868980451535422840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000578 n - (n : ℤ)

end

end A007588.P1868980451535422840

namespace A007588

/-- `2*A000578(n)-n` -/
def P1868980451535422840.Spec : Prop :=
  ∀ n, P1868980451535422840.a n = A007588 n

/-- Found by the tactic `unfold_references`. -/
theorem P1868980451535422840.correct : P1868980451535422840.Spec := by
  intro n
  simp only [A007588, Nat.add_sub_cancel, A007588.P1868980451535422840.a, A007588.P13302891266756921093.a, A000578, A000578.P12162961755414704816.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007588

/-! ## A007588.P3414216204620602708

`A061317(n)-2*n`
-/

namespace A007588.P3414216204620602708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061317 n - (2 * n : ℤ)

end

end A007588.P3414216204620602708

namespace A007588

/-- `A061317(n)-2*n` -/
def P3414216204620602708.Spec : Prop :=
  ∀ n, P3414216204620602708.a n = A007588 n

/-- Found by the tactic `unfold_references`. -/
theorem P3414216204620602708.correct : P3414216204620602708.Spec := by
  intro n
  simp only [A007588, Nat.add_sub_cancel, A007588.P3414216204620602708.a, A007588.P13302891266756921093.a, A061317, A061317.P8488168899613189018.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007588

/-! ## A007588.P10773590813494199273

`(A144129(n)+n)/2`
-/

namespace A007588.P10773590813494199273
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144129 n + (n : ℤ) : ℚ) / 2

end

end A007588.P10773590813494199273

namespace A007588

/-- `(A144129(n)+n)/2` -/
def P10773590813494199273.Spec : Prop :=
  ∀ n, P10773590813494199273.a n = (A007588 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10773590813494199273.correct : P10773590813494199273.Spec := by
  intro n
  simp only [A007588, Nat.add_sub_cancel, A007588.P10773590813494199273.a, A007588.P13302891266756921093.a, A144129, A144129.P2880121179738500010.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007588

/-! ## A007588.P6597338617349105852

`A272871(n)/2+n`
-/

namespace A007588.P6597338617349105852
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A272871 n : ℚ) / 2 + (n : ℚ)

end

end A007588.P6597338617349105852

namespace A007588

/-- `A272871(n)/2+n` -/
def P6597338617349105852.Spec : Prop :=
  ∀ n, P6597338617349105852.a n = (A007588 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6597338617349105852.correct : P6597338617349105852.Spec := by
  intro n
  simp only [A007588, Nat.add_sub_cancel, A007588.P6597338617349105852.a, A007588.P13302891266756921093.a, A272871, A272871.P8216137526329413230.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A007588

/-!
# A007589: Dodecahedral surface numbers: a(0)=0, a(1)=1, a(2)=20, thereafter 2*((3*n-7)^2 + 21).

The programs for A007589, the canonical program `A007589.P1550727732646614464` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007589 has offset 0).

The definition of A007589 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A007589.P5670887087434385196

`ogf((x+17x^2-7x^3+x^4+24x^5)/(1-3x+3x^2-x^3))`
-/

namespace A007589.P5670887087434385196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 17, -7, 1, 24] [1, -3, 3, -1] n

end

end A007589.P5670887087434385196

namespace A007589

/-- `ogf((x+17x^2-7x^3+x^4+24x^5)/(1-3x+3x^2-x^3))` -/
def P5670887087434385196.Spec : Prop :=
  ∀ n, P5670887087434385196.a n = A007589 n

/-- Found by the tactic `generating_function`. -/
theorem P5670887087434385196.correct : P5670887087434385196.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A007589, Nat.add_sub_cancel, A007589.P5670887087434385196.a, A007589.P1550727732646614464.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A007589

/-! ## A007589.P1550727732646614464

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=0, a(1)=1, a(2)=20, a(3)=50, a(4)=92, a(5)=170`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007589

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P1550727732646614464.Spec : Prop :=
  ∀ n, P1550727732646614464.a n = A007589 n

theorem P1550727732646614464.correct : P1550727732646614464.Spec := by
  intro n
  simp only [A007589]

end A007589

/-!
# A007590: a(n) = floor(n^2/2).

The programs for A007590, the canonical program `A007590.P9530274664467440414` is in `Seq.B000.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007590 has offset 0).

The definition of A007590 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n²/2)` (program `A007590.P9530274664467440414`, by `A007590.P9530274664467440414.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A007590.P9530274664467440414

`floor(n²/2)`

The canonical program, it is in `Seq.B000.C001`.
-/

namespace A007590

/-- `floor(n²/2)` -/
def P9530274664467440414.Spec : Prop :=
  ∀ n, P9530274664467440414.a n = A007590 n

theorem P9530274664467440414.correct : P9530274664467440414.Spec := by
  intro n
  simp only [A007590]

end A007590

/-! ## A007590.P9953143362355540257

`C(n, 2)+floor(n/2)`
-/

namespace A007590.P9953143362355540257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℤ) + ⌊(n : ℚ) / 2⌋

end

end A007590.P9953143362355540257

namespace A007590

/-- `C(n, 2)+floor(n/2)` -/
def P9953143362355540257.Spec : Prop :=
  ∀ n, P9953143362355540257.a n = A007590 n

end A007590

/-! ## A007590.P5072491491255887261

`ogf(2x^2/(1-2x+2x^3-x^4))`
-/

namespace A007590.P5072491491255887261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2] [1, -2, 0, 2, -1] n

end

end A007590.P5072491491255887261

namespace A007590

/-- `ogf(2x^2/(1-2x+2x^3-x^4))` -/
def P5072491491255887261.Spec : Prop :=
  ∀ n, P5072491491255887261.a n = A007590 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P5072491491255887261.correct : P5072491491255887261.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A007590, Nat.add_sub_cancel, A007590.P5072491491255887261.a, A007590.P9530274664467440414.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl⟩ : ∃ k, m = 2 * k ∨ m = 2 * k + 1 := ⟨m / 2, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A007590

/-! ## A007590.P16090620642373116046

`n*(n-1)-a(n-1)` with `a(0)=0`
-/

namespace A007590.P16090620642373116046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n : ℤ) * ((n : ℤ) - 1) - a (n - 1)

end

end A007590.P16090620642373116046

namespace A007590

/-- `n*(n-1)-a(n-1)` -/
def P16090620642373116046.Spec : Prop :=
  ∀ n, P16090620642373116046.a n = A007590 n

end A007590

/-! ## A007590.P12670485400904638565

`a(n-1)+a(n-2)-a(n-3)+2` with `a(0)=0, a(1)=0, a(2)=2`
-/

namespace A007590.P12670485400904638565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 2] fun n a =>
  a (n - 1) + a (n - 2) - a (n - 3) + 2

end

end A007590.P12670485400904638565

namespace A007590

/-- `a(n-1)+a(n-2)-a(n-3)+2` -/
def P12670485400904638565.Spec : Prop :=
  ∀ n, P12670485400904638565.a n = A007590 n

end A007590

/-! ## A007590.P17672352743667108125

`2*A002620(n)`
-/

namespace A007590.P17672352743667108125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002620 n

end

end A007590.P17672352743667108125

namespace A007590

/-- `2*A002620(n)` -/
def P17672352743667108125.Spec : Prop :=
  ∀ n, P17672352743667108125.a n = A007590 n

end A007590

/-! ## A007590.P8017373456918358705

`n²-A000982(n)`
-/

namespace A007590.P8017373456918358705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - A000982 n

end

end A007590.P8017373456918358705

namespace A007590

/-- `n²-A000982(n)` -/
def P8017373456918358705.Spec : Prop :=
  ∀ n, P8017373456918358705.a n = A007590 n

end A007590

/-! ## A007590.P13692089855647752313

`A099392(n+1)-1`
-/

namespace A007590.P13692089855647752313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099392 (n + 1) - 1

end

end A007590.P13692089855647752313

namespace A007590

/-- `A099392(n+1)-1` -/
def P13692089855647752313.Spec : Prop :=
  ∀ n, P13692089855647752313.a n = A007590 n

end A007590

/-! ## A007590.P17653505003301705473

`∑[and(n, -2)]`
-/

namespace A007590.P17653505003301705473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007590.P17653505003301705473

namespace A007590

/-- `∑[and(n, -2)]` -/
def P17653505003301705473.Spec : Prop :=
  ∀ n, P17653505003301705473.a n = A007590 n

end A007590

/-! ## A007590.P1243849261012462825

`∑[or(1, n)-1]`
-/

namespace A007590.P1243849261012462825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007590.P1243849261012462825

namespace A007590

/-- `∑[or(1, n)-1]` -/
def P1243849261012462825.Spec : Prop :=
  ∀ n, P1243849261012462825.a n = A007590 n

end A007590

/-! ## A007590.P8573462984566892458

`∑[xor(1, or(1, n))]`
-/

namespace A007590.P8573462984566892458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (Nat.lor 1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007590.P8573462984566892458

namespace A007590

/-- `∑[xor(1, or(1, n))]` -/
def P8573462984566892458.Spec : Prop :=
  ∀ n, (P8573462984566892458.a n : ℤ) = A007590 n

end A007590

/-! ## A007590.P14393402707267290902

`∑[n-n%2]`
-/

namespace A007590.P14393402707267290902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((n % 2 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007590.P14393402707267290902

namespace A007590

/-- `∑[n-n%2]` -/
def P14393402707267290902.Spec : Prop :=
  ∀ n, P14393402707267290902.a n = A007590 n

end A007590

/-! ## A007590.P223070580797344833

`∑[fp[Δ[lcm(2, n)]]]`
-/

namespace A007590.P223070580797344833
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007590.P223070580797344833

namespace A007590

/-- `∑[fp[Δ[lcm(2, n)]]]` -/
def P223070580797344833.Spec : Prop :=
  ∀ n, (P223070580797344833.a n : ℤ) = A007590 n

end A007590

/-! ## A007590.P15088166901476583874

`and(-2, n²)/2`
-/

namespace A007590.P15088166901476583874
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (-2) (n ^ 2 : ℤ) : ℚ) / 2

end

end A007590.P15088166901476583874

namespace A007590

/-- `and(-2, n²)/2` -/
def P15088166901476583874.Spec : Prop :=
  ∀ n, P15088166901476583874.a n = (A007590 n : ℚ)

end A007590

/-! ## A007590.P12670799270838053357

`∑[fp[or(1, n)+1]]`
-/

namespace A007590.P12670799270838053357
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007590.P12670799270838053357

namespace A007590

/-- `∑[fp[or(1, n)+1]]` -/
def P12670799270838053357.Spec : Prop :=
  ∀ n, (P12670799270838053357.a n : ℤ) = A007590 n

end A007590

/-! ## A007590.P7947132153904573516

`∑[fp[xor(1, n)+1]]`
-/

namespace A007590.P7947132153904573516
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007590.P7947132153904573516

namespace A007590

/-- `∑[fp[xor(1, n)+1]]` -/
def P7947132153904573516.Spec : Prop :=
  ∀ n, (P7947132153904573516.a n : ℤ) = A007590 n

end A007590

/-! ## A007590.P5598433284083690458

`∑[xor(n, n²%2)]`
-/

namespace A007590.P5598433284083690458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (n ^ 2 % 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007590.P5598433284083690458

namespace A007590

/-- `∑[xor(n, n²%2)]` -/
def P5598433284083690458.Spec : Prop :=
  ∀ n, (P5598433284083690458.a n : ℤ) = A007590 n

end A007590

/-! ## A007590.P6605619872211946897

`∑[fp[gcd(2, n)+n]]`
-/

namespace A007590.P6605619872211946897
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A007590.P6605619872211946897

namespace A007590

/-- `∑[fp[gcd(2, n)+n]]` -/
def P6605619872211946897.Spec : Prop :=
  ∀ n, (P6605619872211946897.a n : ℤ) = A007590 n

end A007590

/-! ## A007590.P14413784916073749626

`(or(1, n²)-1)/2`
-/

namespace A007590.P14413784916073749626
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.lor 1 (n ^ 2) : ℤ) - 1 : ℚ) / 2

end

end A007590.P14413784916073749626

namespace A007590

/-- `(or(1, n²)-1)/2` -/
def P14413784916073749626.Spec : Prop :=
  ∀ n, P14413784916073749626.a n = (A007590 n : ℚ)

end A007590

/-! ## A007590.P12873950998059731798

`xor(1, or(1, n²))/2`
-/

namespace A007590.P12873950998059731798
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 (Nat.lor 1 (n ^ 2)) : ℚ) / 2

end

end A007590.P12873950998059731798

namespace A007590

/-- `xor(1, or(1, n²))/2` -/
def P12873950998059731798.Spec : Prop :=
  ∀ n, P12873950998059731798.a n = (A007590 n : ℚ)

end A007590

/-!
# A007591: Numbers k such that k^2 + 4 is prime.

The programs for A007591, there is no canonical definition to state claims against.
-/

/-! ## A007591.P8128013805415734170

`sqrt(A005473(1+n)-4)`
-/

namespace A007591.P8128013805415734170
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A005473 (1 + n) - 4 : ℝ)

end

end A007591.P8128013805415734170

/-! ## A007591.P11927137589411816902

`sqrt(and(A005473(n+1), -5))`
-/

namespace A007591.P11927137589411816902
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Int.land (A005473 (n + 1)) (-5) : ℝ)

end

end A007591.P11927137589411816902

/-! ## A007591.P16595748004260667468

`A089747(2+n)-1`
-/

namespace A007591.P16595748004260667468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089747 (2 + n) - 1

end

end A007591.P16595748004260667468

/-! ## A007591.P4645019621978238348

`A000265(floor(sqrt(A005473(n+1))))`
-/

namespace A007591.P4645019621978238348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (Int.sqrt (A005473 (n + 1))).toNat

end

end A007591.P4645019621978238348

/-! ## A007591.P8382370480840738472

`A093178(floor(sqrt(A005473(n+1))))`
-/

namespace A007591.P8382370480840738472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093178 (Int.sqrt (A005473 (n + 1))).toNat

end

end A007591.P8382370480840738472

/-! ## A007591.P3761976464799693990

`A014681(A089747(n+2))`
-/

namespace A007591.P3761976464799693990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (A089747 (n + 2)).toNat

end

end A007591.P3761976464799693990

/-! ## A007591.P1695168823961549786

`A026741(floor(sqrt(A005473(n+1))))`
-/

namespace A007591.P1695168823961549786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (Int.sqrt (A005473 (n + 1))).toNat

end

end A007591.P1695168823961549786

/-! ## A007591.P7303451273137276262

`A106609(floor(sqrt(A005473(n+1))))`
-/

namespace A007591.P7303451273137276262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106609 (Int.sqrt (A005473 (n + 1))).toNat

end

end A007591.P7303451273137276262

/-! ## A007591.P11698039647006027291

`eq[A040000(n), A069003(n+1)]+1`
-/

namespace A007591.P11698039647006027291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069003 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A007591.P11698039647006027291

/-! ## A007591.P12614224569350456032

`record[(2*n+1)/A130148(A069003(2*n+1))]`
-/

namespace A007591.P12614224569350456032
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℚ) / (A130148 (A069003 (2 * n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A007591.P12614224569350456032

/-! ## A007591.P2938104848100899034

`A004442(eq[A040000(n), A069003(n+1)])`
-/

namespace A007591.P2938104848100899034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069003 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A007591.P2938104848100899034

/-! ## A007591.P14588101950908179522

`A109613(eq[A040000(n), A069003(n+1)])`
-/

namespace A007591.P14588101950908179522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069003 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A007591.P14588101950908179522

/-! ## A007591.P7668362306451930761

`A141310(eq[A040000(n), A069003(n+1)])`
-/

namespace A007591.P7668362306451930761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069003 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A007591.P7668362306451930761

/-! ## A007591.P3163461308774287059

`sqrt(p?[n²+4]-4)`
-/

namespace A007591.P3163461308774287059
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 4

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - 4 : ℝ)

end

end A007591.P3163461308774287059

/-! ## A007591.P13131795118766748757

`sqrt(xor(4, p?[n²+4]))`
-/

namespace A007591.P13131795118766748757
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 4

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Nat.xor 4 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)) : ℝ)

end

end A007591.P13131795118766748757

/-! ## A007591.P4000013308137991774

`eq[1, ∑{e}[n²+4, #]]`
-/

namespace A007591.P4000013308137991774
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 4

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A007591.P4000013308137991774

/-! ## A007591.P1104440113320142772

`lt[∑{e}[n²+4, #], 2]`
-/

namespace A007591.P1104440113320142772
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 4

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A007591.P1104440113320142772

/-!
# A007592: Hyperperfect numbers: k = m*(sigma(k) - k - 1) + 1 for some m > 1.

The programs for A007592, there is no canonical definition to state claims against.
-/

/-! ## A007592.P5851232169085876327

`∩[or(1, A034897(n+1)), A034897(n+1)]`
-/

namespace A007592.P5851232169085876327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A034897 (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034897 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007592.P5851232169085876327

/-! ## A007592.P212142234782006963

`∩[A034897(n+1), A339963(n+1)]`
-/

namespace A007592.P212142234782006963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034897 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339963 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007592.P212142234782006963

/-! ## A007592.P6666050962623124258

`record[A000265(A034897(n+2))]`
-/

namespace A007592.P6666050962623124258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A034897 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A007592.P6666050962623124258

/-! ## A007592.P13521460546073402665

`filter[A034897(n+1), A322980(#)]`
-/

namespace A007592.P13521460546073402665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034897 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322980 (f1 j).toNat = 1) n)

end

end A007592.P13521460546073402665

/-! ## A007592.P10223914886327942112

`filter[A034897(n+1), A355816(#)]`
-/

namespace A007592.P10223914886327942112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034897 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355816 (f1 j).toNat = 1) n)

end

end A007592.P10223914886327942112

/-!
# A007593: 2-hyperperfect numbers: n = 2*(sigma(n) - n - 1) + 1.

The programs for A007593, there is no canonical definition to state claims against.
-/

/-! ## A007593.P10538575466444222319

`floor((A014232(n+1)+1)²/3)`
-/

namespace A007593.P10538575466444222319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((A014232 (n + 1) + 1) ^ 2 : ℚ) / 3⌋

end

end A007593.P10538575466444222319

/-!
# A007595: a(n) = C_n / 2 if n is even or ( C_n + C_((n-1)/2) ) / 2 if n is odd, where C = Catalan numbers (A000108).

The programs for A007595, the canonical program `A007595.P10207835623394486568` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007595 has offset 1).

The definition of A007595 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 172 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A007595.P14144484916826653137

`A046342(n)-A056711(n)`
-/

namespace A007595.P14144484916826653137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046342 n - A056711 n

end

end A007595.P14144484916826653137

namespace A007595

/-- `A046342(n)-A056711(n)` -/
def P14144484916826653137.Spec : Prop :=
  ∀ n, P14144484916826653137.a n = A007595 (n + 1)

end A007595

/-! ## A007595.P13489008626043020254

`A071724(n)-A275206(n)`
-/

namespace A007595.P13489008626043020254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071724 n - A275206 n

end

end A007595.P13489008626043020254

namespace A007595

/-- `A071724(n)-A275206(n)` -/
def P13489008626043020254.Spec : Prop :=
  ∀ n, P13489008626043020254.a n = A007595 (n + 1)

end A007595

/-! ## A007595.P10820889967452400594

`A126120(n)+A000150(n+1)`
-/

namespace A007595.P10820889967452400594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126120 n + A000150 (n + 1)

end

end A007595.P10820889967452400594

namespace A007595

/-- `A126120(n)+A000150(n+1)` -/
def P10820889967452400594.Spec : Prop :=
  ∀ n, P10820889967452400594.a n = A007595 (n + 1)

end A007595

/-! ## A007595.P2967361287587800115

`A007123(n+2)-A037952(n)`
-/

namespace A007595.P2967361287587800115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007123 (n + 2) - A037952 n

end

end A007595.P2967361287587800115

namespace A007595

/-- `A007123(n+2)-A037952(n)` -/
def P2967361287587800115.Spec : Prop :=
  ∀ n, P2967361287587800115.a n = A007595 (n + 1)

end A007595

/-! ## A007595.P10207835623394486568

`A007123(n+2)-Δ[A001405(n)]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A007595

/-- `A007123(n+2)-Δ[A001405(n)]` -/
def P10207835623394486568.Spec : Prop :=
  ∀ n, P10207835623394486568.a n = A007595 (n + 1)

theorem P10207835623394486568.correct : P10207835623394486568.Spec := by
  intro n
  simp only [A007595, Nat.add_sub_cancel]

end A007595

/-! ## A007595.P17696598140075067860

`(A126120(n)+record[A097331(n)])/2`
-/

namespace A007595.P17696598140075067860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097331 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126120 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / 2

end

end A007595.P17696598140075067860

namespace A007595

/-- `(A126120(n)+record[A097331(n)])/2` -/
def P17696598140075067860.Spec : Prop :=
  ∀ n, P17696598140075067860.a n = (A007595 (n + 1) : ℚ)

end A007595

/-! ## A007595.P9188714540932497324

`A000108(n+1)-A000150(n+1)`
-/

namespace A007595.P9188714540932497324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (n + 1) - A000150 (n + 1)

end

end A007595.P9188714540932497324

namespace A007595

/-- `A000108(n+1)-A000150(n+1)` -/
def P9188714540932497324.Spec : Prop :=
  ∀ n, P9188714540932497324.a n = A007595 (n + 1)

end A007595

/-! ## A007595.P119175028795107460

`A022553(n+1)-A005354(n+2)`
-/

namespace A007595.P119175028795107460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022553 (n + 1) - A005354 (n + 2)

end

end A007595.P119175028795107460

namespace A007595

/-- `A022553(n+1)-A005354(n+2)` -/
def P119175028795107460.Spec : Prop :=
  ∀ n, P119175028795107460.a n = A007595 (n + 1)

end A007595

/-! ## A007595.P2527139048938936678

`(A097331(n+1)+A000108(n+1))/2`
-/

namespace A007595.P2527139048938936678
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097331 (n + 1) + A000108 (n + 1) : ℚ) / 2

end

end A007595.P2527139048938936678

namespace A007595

/-- `(A097331(n+1)+A000108(n+1))/2` -/
def P2527139048938936678.Spec : Prop :=
  ∀ n, P2527139048938936678.a n = (A007595 (n + 1) : ℚ)

end A007595

/-! ## A007595.P1859548043127382141

`A208355(2*(n+1))-A000150(n+1)`
-/

namespace A007595.P1859548043127382141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208355 (2 * (n + 1)) - A000150 (n + 1)

end

end A007595.P1859548043127382141

namespace A007595

/-- `A208355(2*(n+1))-A000150(n+1)` -/
def P1859548043127382141.Spec : Prop :=
  ∀ n, P1859548043127382141.a n = A007595 (n + 1)

end A007595

/-! ## A007595.P91211739407784809

`(A000108(n+1)-A210628(n+1))/2`
-/

namespace A007595.P91211739407784809
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000108 (n + 1) - A210628 (n + 1) : ℚ) / 2

end

end A007595.P91211739407784809

namespace A007595

/-- `(A000108(n+1)-A210628(n+1))/2` -/
def P91211739407784809.Spec : Prop :=
  ∀ n, P91211739407784809.a n = (A007595 (n + 1) : ℚ)

end A007595

/-! ## A007595.P6051486550447638776

`A000063(2*n+5)-A000150(n+1)`
-/

namespace A007595.P6051486550447638776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000063 (2 * n + 5) - A000150 (n + 1)

end

end A007595.P6051486550447638776

namespace A007595

/-- `A000063(2*n+5)-A000150(n+1)` -/
def P6051486550447638776.Spec : Prop :=
  ∀ n, P6051486550447638776.a n = A007595 (n + 1)

end A007595

/-! ## A007595.P13740566553906250995

`(A208355(2*(n+1))+A097331(n+1))/2`
-/

namespace A007595.P13740566553906250995
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208355 (2 * (n + 1)) + A097331 (n + 1) : ℚ) / 2

end

end A007595.P13740566553906250995

namespace A007595

/-- `(A208355(2*(n+1))+A097331(n+1))/2` -/
def P13740566553906250995.Spec : Prop :=
  ∀ n, P13740566553906250995.a n = (A007595 (n + 1) : ℚ)

end A007595

/-! ## A007595.P5012245455133993351

`A000108(n+1)+A001405(n)-A007123(n+2)`
-/

namespace A007595.P5012245455133993351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (n + 1) + (A001405 n - A007123 (n + 2))

end

end A007595.P5012245455133993351

namespace A007595

/-- `A000108(n+1)+A001405(n)-A007123(n+2)` -/
def P5012245455133993351.Spec : Prop :=
  ∀ n, P5012245455133993351.a n = A007595 (n + 1)

end A007595

/-! ## A007595.P15098139885136086858

`A007123(n+2)+A001405(n)-A001405(n+1)`
-/

namespace A007595.P15098139885136086858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007123 (n + 2) + (A001405 n - A001405 (n + 1))

end

end A007595.P15098139885136086858

namespace A007595

/-- `A007123(n+2)+A001405(n)-A001405(n+1)` -/
def P15098139885136086858.Spec : Prop :=
  ∀ n, P15098139885136086858.a n = A007595 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P15098139885136086858.correct : P15098139885136086858.Spec := by
  intro n
  simp only [A007595, Nat.add_sub_cancel, A007595.P15098139885136086858.a, A007595.P10207835623394486568.f1, A007595.P10207835623394486568.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A007595

/-! ## A007595.P9887610573306933060

`A007123(n+2)+A201686(n)-A201686(n+1)`
-/

namespace A007595.P9887610573306933060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007123 (n + 2) + (A201686 n - A201686 (n + 1))

end

end A007595.P9887610573306933060

namespace A007595

/-- `A007123(n+2)+A201686(n)-A201686(n+1)` -/
def P9887610573306933060.Spec : Prop :=
  ∀ n, P9887610573306933060.a n = A007595 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9887610573306933060.correct : P9887610573306933060.Spec := by
  intro n
  simp only [A007595, Nat.add_sub_cancel, A007595.P9887610573306933060.a, A007595.P10207835623394486568.f1, A007595.P10207835623394486568.a, A001405, A001405.P5205018418992951678.a, A007123, A007123.P7395828226839827993.a, A201686, A201686.P5560453005708353295.a, A000108, A000108.P17551949696095299361.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A007595

/-! ## A007595.P9060233056926046684

`A071684(n+1)+A071688(n+1)-A000150(n+1)`
-/

namespace A007595.P9060233056926046684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071684 (n + 1) + (A071688 (n + 1) - A000150 (n + 1))

end

end A007595.P9060233056926046684

namespace A007595

/-- `A071684(n+1)+A071688(n+1)-A000150(n+1)` -/
def P9060233056926046684.Spec : Prop :=
  ∀ n, P9060233056926046684.a n = A007595 (n + 1)

end A007595

/-! ## A007595.P4151845970887557604

`A005654(n+1)-A005656(n+2)`
-/

namespace A007595.P4151845970887557604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005654 (n + 1) - A005656 (n + 2)

end

end A007595.P4151845970887557604

namespace A007595

/-- `A005654(n+1)-A005656(n+2)` -/
def P4151845970887557604.Spec : Prop :=
  ∀ n, P4151845970887557604.a n = A007595 (n + 1)

end A007595

/-! ## A007595.P7817276374623764087

`A072506(A212342(n+1))`
-/

namespace A007595.P7817276374623764087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072506 (A212342 (n + 1)).toNat

end

end A007595.P7817276374623764087

namespace A007595

/-- `A072506(A212342(n+1))` -/
def P7817276374623764087.Spec : Prop :=
  ∀ n, P7817276374623764087.a n = A007595 (n + 1)

end A007595

/-! ## A007595.P11436663688361771537

`A132892(A058331(n))`
-/

namespace A007595.P11436663688361771537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132892 (A058331 n).toNat

end

end A007595.P11436663688361771537

namespace A007595

/-- `A132892(A058331(n))` -/
def P11436663688361771537.Spec : Prop :=
  ∀ n, P11436663688361771537.a n = A007595 (n + 1)

end A007595

/-!
# A007597: Strobogrammatic primes.

The programs for A007597, there is no canonical definition to state claims against.
-/

/-! ## A007597.P1915004922377634829

`∩[A000787(n+1), A018847(n+1)]`
-/

namespace A007597.P1915004922377634829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000787 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018847 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007597.P1915004922377634829

/-! ## A007597.P13388463561557419309

`∩[A018847(n+1), A051791(n+1)]`
-/

namespace A007597.P13388463561557419309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018847 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051791 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007597.P13388463561557419309

/-! ## A007597.P12858313879279240116

`∩[A000787(n+1), A080788(n+1)]`
-/

namespace A007597.P12858313879279240116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000787 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080788 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007597.P12858313879279240116

/-! ## A007597.P7672628831741787629

`∩[A018847(n+1), A080788(n+1)]`
-/

namespace A007597.P7672628831741787629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018847 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080788 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007597.P7672628831741787629

/-! ## A007597.P14444532518600831988

`∩[A051791(n+1), A080788(n+1)]`
-/

namespace A007597.P14444532518600831988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051791 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080788 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007597.P14444532518600831988

/-! ## A007597.P9926312155993047240

`∩[A018846(n+1), A080788(n+1)]`
-/

namespace A007597.P9926312155993047240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018846 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080788 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007597.P9926312155993047240

/-! ## A007597.P5748536839848058765

`∩[A000787(n+1), A057770(n+1)]`
-/

namespace A007597.P5748536839848058765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000787 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057770 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007597.P5748536839848058765

/-! ## A007597.P440084797200178045

`∩[A018846(n+1), A057770(n+1)]`
-/

namespace A007597.P440084797200178045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018846 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057770 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007597.P440084797200178045

/-! ## A007597.P15942283382001528000

`∩[A018847(n+1), A057770(n+1)]`
-/

namespace A007597.P15942283382001528000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018847 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057770 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007597.P15942283382001528000

/-! ## A007597.P13996768254197970535

`∩[A051791(n+1), A057770(n+1)]`
-/

namespace A007597.P13996768254197970535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051791 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057770 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A007597.P13996768254197970535

/-!
# A007598: Squared Fibonacci numbers: a(n) = F(n)^2 where F = A000045.

The programs for A007598, the canonical program `A007598.P12226372241189459830` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A007598 has offset 0).

The definition of A007598 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(n)²` (program `A007598.P12226372241189459830`, by `A007598.P12226372241189459830.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A007598.P1468373735435054940

`ogf((x-x^2)/(1-2x-2x^2+x^3))`
-/

namespace A007598.P1468373735435054940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -1] [1, -2, -2, 1] n

end

end A007598.P1468373735435054940

namespace A007598

/-- `ogf((x-x^2)/(1-2x-2x^2+x^3))` -/
def P1468373735435054940.Spec : Prop :=
  ∀ n, P1468373735435054940.a n = A007598 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1468373735435054940.correct : P1468373735435054940.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007598] [A007598.P1468373735435054940.a, A007598.P12226372241189459830.a] [A000045, A000045.P11838749114346432762.a]

end A007598

/-! ## A007598.P9940810952435345628

`2*a(n-1)+2*a(n-2)-a(n-3)` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A007598.P9940810952435345628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  2 * a (n - 1) + 2 * a (n - 2) - a (n - 3)

end

end A007598.P9940810952435345628

namespace A007598

/-- `2*a(n-1)+2*a(n-2)-a(n-3)` -/
def P9940810952435345628.Spec : Prop :=
  ∀ n, P9940810952435345628.a n = A007598 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9940810952435345628.correct : P9940810952435345628.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007598] [A007598.P9940810952435345628.a, A007598.P12226372241189459830.a] [A000045, A000045.P11838749114346432762.a]

end A007598

/-! ## A007598.P12226372241189459830

`A000045(n)²`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A007598

/-- `A000045(n)²` -/
def P12226372241189459830.Spec : Prop :=
  ∀ n, P12226372241189459830.a n = A007598 n

theorem P12226372241189459830.correct : P12226372241189459830.Spec := by
  intro n
  simp only [A007598]

end A007598

/-! ## A007598.P6257752665556249600

`A000045(2*n-2)+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A007598.P6257752665556249600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A000045 (2 * n - 2) + a (n - 2)

end

end A007598.P6257752665556249600

namespace A007598

/-- `A000045(2*n-2)+a(n-2)` -/
def P6257752665556249600.Spec : Prop :=
  ∀ n, P6257752665556249600.a n = A007598 n

end A007598

/-! ## A007598.P10732689247892470508

`A000045(n)*A000045(n)`
-/

namespace A007598.P10732689247892470508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * A000045 n

end

end A007598.P10732689247892470508

namespace A007598

/-- `A000045(n)*A000045(n)` -/
def P10732689247892470508.Spec : Prop :=
  ∀ n, P10732689247892470508.a n = A007598 n

/-- Found by the tactic `unfold_ring`. -/
theorem P10732689247892470508.correct : P10732689247892470508.Spec := by
  intro n
  simp only [A007598, Nat.add_sub_cancel, A007598.P10732689247892470508.a, A007598.P12226372241189459830.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A007598

/-! ## A007598.P12483465707658089948

`(A005248(n)-2*(-1)^n)/5`
-/

namespace A007598.P12483465707658089948
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005248 n - 2 * (-1) ^ n : ℚ) / 5

end

end A007598.P12483465707658089948

namespace A007598

/-- `(A005248(n)-2*(-1)^n)/5` -/
def P12483465707658089948.Spec : Prop :=
  ∀ n, P12483465707658089948.a n = (A007598 n : ℚ)

end A007598

/-! ## A007598.P18123230600040269362

`round(ϕ^n/sqrt(5))²`
-/

namespace A007598.P18123230600040269362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.goldenRatio ^ n / Real.sqrt (5 : ℝ)) ^ 2

end

end A007598.P18123230600040269362

namespace A007598

/-- `round(ϕ^n/sqrt(5))²` -/
def P18123230600040269362.Spec : Prop :=
  ∀ n, P18123230600040269362.a n = A007598 n

end A007598

/-! ## A007598.P11918552813327727701

`Δ[floor(ϕ*a(n-1))]²` with `a(0)=2, a(1)=2`
-/

namespace A007598.P11918552813327727701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n f1 =>
  ⌊Real.goldenRatio * (f1 (n - 1) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A007598.P11918552813327727701

namespace A007598

/-- `Δ[floor(ϕ*a(n-1))]²` -/
def P11918552813327727701.Spec : Prop :=
  ∀ n, P11918552813327727701.a n = A007598 n

end A007598

/-! ## A007598.P13886440013353551702

`Δ[a(n-2)+a(n-1)]²` with `a(0)=1, a(1)=1`
-/

namespace A007598.P13886440013353551702
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 2) + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2

end

end A007598.P13886440013353551702

namespace A007598

/-- `Δ[a(n-2)+a(n-1)]²` -/
def P13886440013353551702.Spec : Prop :=
  ∀ n, P13886440013353551702.a n = A007598 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13886440013353551702.correct : P13886440013353551702.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007598] [A007598.P13886440013353551702.f1, A007598.P13886440013353551702.a, A007598.P12226372241189459830.a] [A000045, A000045.P11838749114346432762.a]

end A007598

/-! ## A007598.P8866978826041899615

`∑[a(n-2)+a(n-1)]²` with `a(0)=0, a(1)=1, a(2)=0`
-/

namespace A007598.P8866978826041899615
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 0] fun n f1 =>
  f1 (n - 2) + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A007598.P8866978826041899615

namespace A007598

/-- `∑[a(n-2)+a(n-1)]²` -/
def P8866978826041899615.Spec : Prop :=
  ∀ n, (P8866978826041899615.a n : ℤ) = A007598 n

end A007598

/-! ## A007598.P4913108760309352883

`(sqrt(a(n-2))+sqrt(a(n-1)))²` with `a(0)=0, a(1)=1`
-/

namespace A007598.P4913108760309352883
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [0, 1] fun n a =>
  (Real.sqrt (a (n - 2)) + Real.sqrt (a (n - 1))) ^ 2

end

end A007598.P4913108760309352883

namespace A007598

/-- `(sqrt(a(n-2))+sqrt(a(n-1)))²` -/
def P4913108760309352883.Spec : Prop :=
  ∀ n, P4913108760309352883.a n = (A007598 n : ℝ)

end A007598

/-! ## A007598.P8654625385559329270

`Δ[Δ[a(n-2)-a(n-1)]]²` with `a(0)=3, a(1)=2`
-/

namespace A007598.P8654625385559329270
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 2] fun n f2 =>
  f2 (n - 2) - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A007598.P8654625385559329270

namespace A007598

/-- `Δ[Δ[a(n-2)-a(n-1)]]²` -/
def P8654625385559329270.Spec : Prop :=
  ∀ n, P8654625385559329270.a n = A007598 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8654625385559329270.correct : P8654625385559329270.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007598] [A007598.P8654625385559329270.f2, A007598.P8654625385559329270.f1, A007598.P8654625385559329270.a, A007598.P12226372241189459830.a] [A000045, A000045.P11838749114346432762.a]

end A007598

/-! ## A007598.P14447816054095253605

`record[a(n-2)-a(n-1)]-a(n-1)` with `a(0)=0, a(1)=1`
-/

namespace A007598.P14447816054095253605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - a (n - 1)

end

end A007598.P14447816054095253605

namespace A007598

/-- `record[a(n-2)-a(n-1)]-a(n-1)` -/
def P14447816054095253605.Spec : Prop :=
  ∀ n, P14447816054095253605.a n = A007598 n

end A007598

/-! ## A007598.P5589573260473172079

`2*(a(n-1)+a(n-2))-a(n-3)` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A007598.P5589573260473172079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  2 * (a (n - 1) + a (n - 2)) - a (n - 3)

end

end A007598.P5589573260473172079

namespace A007598

/-- `2*(a(n-1)+a(n-2))-a(n-3)` -/
def P5589573260473172079.Spec : Prop :=
  ∀ n, P5589573260473172079.a n = A007598 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5589573260473172079.correct : P5589573260473172079.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007598] [A007598.P5589573260473172079.a, A007598.P12226372241189459830.a] [A000045, A000045.P11838749114346432762.a]

end A007598

/-! ## A007598.P11785214951930570275

`3*a(n-1)-a(n-2)-2*(-1)^n` with `a(0)=0, a(1)=1`
-/

namespace A007598.P11785214951930570275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  3 * a (n - 1) - a (n - 2) - 2 * (-1) ^ n

end

end A007598.P11785214951930570275

namespace A007598

/-- `3*a(n-1)-a(n-2)-2*(-1)^n` -/
def P11785214951930570275.Spec : Prop :=
  ∀ n, P11785214951930570275.a n = A007598 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11785214951930570275.correct : P11785214951930570275.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A007598] [A007598.P11785214951930570275.a, A007598.P12226372241189459830.a] [A000045, A000045.P11838749114346432762.a]

end A007598

/-! ## A007598.P13248634793521964885

`A245306(n)-1`
-/

namespace A007598.P13248634793521964885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245306 n - 1

end

end A007598.P13248634793521964885

namespace A007598

/-- `A245306(n)-1` -/
def P13248634793521964885.Spec : Prop :=
  ∀ n, P13248634793521964885.a n = A007598 n

/-- Found by the tactic `unfold_references`. -/
theorem P13248634793521964885.correct : P13248634793521964885.Spec := by
  intro n
  simp only [A007598, Nat.add_sub_cancel, A007598.P13248634793521964885.a, A007598.P12226372241189459830.a, A000045, A000045.P11838749114346432762.a, A245306, A245306.P10470454293037442129.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007598

/-! ## A007598.P14931400148299846583

`A175395(n)/2`
-/

namespace A007598.P14931400148299846583
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A175395 n : ℚ) / 2

end

end A007598.P14931400148299846583

namespace A007598

/-- `A175395(n)/2` -/
def P14931400148299846583.Spec : Prop :=
  ∀ n, P14931400148299846583.a n = (A007598 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14931400148299846583.correct : P14931400148299846583.Spec := by
  intro n
  simp only [A007598, Nat.add_sub_cancel, A007598.P14931400148299846583.a, A007598.P12226372241189459830.a, A000045, A000045.P11838749114346432762.a, A175395, A175395.P1994188799197197583.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007598

/-! ## A007598.P13907468502965481636

`Δ[A107387(n+1)]`
-/

namespace A007598.P13907468502965481636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107387 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A007598.P13907468502965481636

namespace A007598

/-- `Δ[A107387(n+1)]` -/
def P13907468502965481636.Spec : Prop :=
  ∀ n, P13907468502965481636.a n = A007598 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P13907468502965481636.correct : P13907468502965481636.Spec := by
  sequence_tactic Tactics.window7_closers_references [A007598] [A007598.P13907468502965481636.f1, A007598.P13907468502965481636.a, A007598.P12226372241189459830.a] [A000045, A000045.P11838749114346432762.a, A107387, A107387.P1656422882121895073.a]

end A007598

/-! ## A007598.P4309995624215263361

`A295672(2*(n+2))`
-/

namespace A007598.P4309995624215263361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295672 (2 * (n + 2))

end

end A007598.P4309995624215263361

namespace A007598

/-- `A295672(2*(n+2))` -/
def P4309995624215263361.Spec : Prop :=
  ∀ n, P4309995624215263361.a n = A007598 n

end A007598

/-! ## A007598.P5965861967162601655

`(A382845(n)+1)/2`
-/

namespace A007598.P5965861967162601655
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A382845 n + 1 : ℚ) / 2

end

end A007598.P5965861967162601655

namespace A007598

/-- `(A382845(n)+1)/2` -/
def P5965861967162601655.Spec : Prop :=
  ∀ n, P5965861967162601655.a n = (A007598 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5965861967162601655.correct : P5965861967162601655.Spec := by
  intro n
  simp only [A007598, Nat.add_sub_cancel, A007598.P5965861967162601655.a, A007598.P12226372241189459830.a, A000045, A000045.P11838749114346432762.a, A382845, A382845.P16632734929146409984.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A007598

