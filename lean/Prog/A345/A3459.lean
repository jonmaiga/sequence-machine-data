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
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C051
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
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
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers
import Tactics.common_recurrence
import Tactics.generating_function
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A345901: a(n) is the largest k such that the tribonacci word A080843 contains a block of length k*n that is an abelian k-th power.

The programs for A345901, there is no canonical definition to state claims against.
-/

/-! ## A345901.P748514212252016394

`A286544(gcd(A000930(n), A270619(n)))`
-/

namespace A345901.P748514212252016394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286544 (Int.gcd (A000930 n) (A270619 n))

end

end A345901.P748514212252016394

/-!
# A345902: a(0) = 1; for n >= 1, a(n) = A004185(a(n-1)*n).

The programs for A345902, there is no canonical definition to state claims against.
-/

/-! ## A345902.P13852552315180830607

`A004185(a(n-1)*n)` with `a(0)=1, a(1)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A345902.P13852552315180830607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A004185 (a (n - 1) * (n : ℤ)).toNat

end

end A345902.P13852552315180830607

/-! ## A345902.P10885178069362538646

`A165370(A055012(n*a(n-1)))` with `a(0)=1`
-/

namespace A345902.P10885178069362538646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A165370 (A055012 ((n : ℤ) * a (n - 1)).toNat).toNat

end

end A345902.P10885178069362538646

/-!
# A345903: The succession of prime and nonprime terms is kept when you consider the sequence formed by the successive sums a(n) + a(n+1). This is the lexicographically earliest sequence of distinct positive terms with this property.

The programs for A345903, there is no canonical definition to state claims against.
-/

/-! ## A345903.P6055684269185118581

`A262388(n+1)+A121373(A000079(n))`
-/

namespace A345903.P6055684269185118581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262388 (n + 1) + A121373 (A000079 n).toNat

end

end A345903.P6055684269185118581

/-!
# A345905: Primes p such that 11*p is the concatenation of an emirp and its reverse.

The programs for A345905, there is no canonical definition to state claims against.
-/

/-! ## A345905.P17748427781468901023

`record[A240453(A006567(n+3))]`
-/

namespace A345905.P17748427781468901023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240453 (A006567 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A345905.P17748427781468901023

/-! ## A345905.P3659172682109429236

`p?[A066492(A006567(n+1))]`
-/

namespace A345905.P3659172682109429236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066492 (A006567 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A345905.P3659172682109429236

/-! ## A345905.P12100554247274407671

`p?[A066492(eq[n, A178546(n)])]`
-/

namespace A345905.P12100554247274407671
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178546 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066492 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A345905.P12100554247274407671

/-! ## A345905.P17523124029611210394

`p?[A066492(p?[A068893(n+1)])]`
-/

namespace A345905.P17523124029611210394
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068893 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066492 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A345905.P17523124029611210394

/-! ## A345905.P16596914459231770247

`p?[A066492(p?[A350867(n+1)])]`
-/

namespace A345905.P16596914459231770247
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350867 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066492 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A345905.P16596914459231770247

/-!
# A345906: Numbers with at least 4 digits such that any 3-digit substring forms a prime number.

The programs for A345906, there is no canonical definition to state claims against.
-/

/-! ## A345906.P8866942486927096591

`A267277(n+1)+A094636(A249335(2*(n+1)))`
-/

namespace A345906.P8866942486927096591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267277 (n + 1) + A094636 (A249335 (2 * (n + 1))).toNat

end

end A345906.P8866942486927096591

/-! ## A345906.P16997069416512691008

`A037477(A043633(n+1))+A007953(A208676(n))`
-/

namespace A345906.P16997069416512691008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037477 (A043633 (n + 1)).toNat + A007953 (A208676 n).toNat

end

end A345906.P16997069416512691008

/-!
# A345907: Triangle giving the main antidiagonals of the matrices counting integer compositions by length and alternating sum (A345197).

The programs for A345907, there is no canonical definition to state claims against.
-/

/-! ## A345907.P16003938065973286289

`A178487(A134146(n+1)*A180983(n+1))`
-/

namespace A345907.P16003938065973286289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178487 (A134146 (n + 1) * A180983 (n + 1)).toNat

end

end A345907.P16003938065973286289

/-! ## A345907.P15137840384983878405

`and(A005136(A309086(n)), A033185(n+1))`
-/

namespace A345907.P15137840384983878405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A005136 (A309086 n).toNat) (A033185 (n + 1))

end

end A345907.P15137840384983878405

/-!
# A345908: Traces of the matrices (A345197) counting integer compositions by length and alternating sum.

The programs for A345908, there is no canonical definition to state claims against.
-/

/-! ## A345908.P12398407345351822767

`abs(Δ[A163493(abs(1-n))])`
-/

namespace A345908.P12398407345351822767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163493 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A345908.P12398407345351822767

/-! ## A345908.P5030314229280932106

`A391450(n)-A159909(A213044(n))`
-/

namespace A345908.P5030314229280932106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391450 n - A159909 (A213044 n).toNat

end

end A345908.P5030314229280932106

/-!
# A345909: Numbers k such that the k-th composition in standard order (row k of A066099) has alternating sum 1.

The programs for A345909, the canonical program `A345909.P9109467703785145948` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345909 has offset 1).

The definition of A345909 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1275 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A345909.P9109467703785145948

`eq[1, A124754(n)]`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A345909

/-- `eq[1, A124754(n)]` -/
def P9109467703785145948.Spec : Prop :=
  ∀ n, (P9109467703785145948.a n : ℤ) = A345909 (n + 1)

theorem P9109467703785145948.correct : P9109467703785145948.Spec := by
  intro n
  simp only [A345909, Nat.add_sub_cancel]

end A345909

/-! ## A345909.P12643225449335868647

`eq[1, A145037(A006068(n))]`
-/

namespace A345909.P12643225449335868647
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145037 (A006068 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345909.P12643225449335868647

namespace A345909

/-- `eq[1, A145037(A006068(n))]` -/
def P12643225449335868647.Spec : Prop :=
  ∀ n, (P12643225449335868647.a n : ℤ) = A345909 (n + 1)

end A345909

/-! ## A345909.P14051939637535419002

`filter[A004442(n), A124754(#)]`
-/

namespace A345909.P14051939637535419002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A124754 (f1 j).toNat = 1) n)

end

end A345909.P14051939637535419002

namespace A345909

/-- `filter[A004442(n), A124754(#)]` -/
def P14051939637535419002.Spec : Prop :=
  ∀ n, P14051939637535419002.a n = A345909 (n + 1)

end A345909

/-! ## A345909.P1361815427084439594

`filter[A153152(n), A124754(#)]`
-/

namespace A345909.P1361815427084439594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A124754 (f1 j).toNat = 1) n)

end

end A345909.P1361815427084439594

namespace A345909

/-- `filter[A153152(n), A124754(#)]` -/
def P1361815427084439594.Spec : Prop :=
  ∀ n, P1361815427084439594.a n = A345909 (n + 1)

end A345909

/-! ## A345909.P10832110903248457741

`eq[-A010059(n), A085144(n)]`
-/

namespace A345909.P10832110903248457741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A010059 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345909.P10832110903248457741

namespace A345909

/-- `eq[-A010059(n), A085144(n)]` -/
def P10832110903248457741.Spec : Prop :=
  ∀ n, (P10832110903248457741.a n : ℤ) = A345909 (n + 1)

end A345909

/-! ## A345909.P5631047670261365447

`eq[A346633(n)+1, A209281(n+1)]`
-/

namespace A345909.P5631047670261365447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346633 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209281 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345909.P5631047670261365447

namespace A345909

/-- `eq[A346633(n)+1, A209281(n+1)]` -/
def P5631047670261365447.Spec : Prop :=
  ∀ n, (P5631047670261365447.a n : ℤ) = A345909 (n + 1)

end A345909

/-! ## A345909.P11369961788864915205

`eq[A346633(n)+2, A089215(n+1)]`
-/

namespace A345909.P11369961788864915205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346633 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089215 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345909.P11369961788864915205

namespace A345909

/-- `eq[A346633(n)+2, A089215(n+1)]` -/
def P11369961788864915205.Spec : Prop :=
  ∀ n, (P11369961788864915205.a n : ℤ) = A345909 (n + 1)

end A345909

/-! ## A345909.P6403570148464876004

`eq[0, A037861(A038558(n))]`
-/

namespace A345909.P6403570148464876004
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037861 (A038558 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345909.P6403570148464876004

namespace A345909

/-- `eq[0, A037861(A038558(n))]` -/
def P6403570148464876004.Spec : Prop :=
  ∀ n, (P6403570148464876004.a n : ℤ) = A345909 (n + 1)

end A345909

/-! ## A345909.P423772396790142866

`eq[1, A085144(A000069(n+1))]`
-/

namespace A345909.P423772396790142866
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (A000069 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345909.P423772396790142866

namespace A345909

/-- `eq[1, A085144(A000069(n+1))]` -/
def P423772396790142866.Spec : Prop :=
  ∀ n, (P423772396790142866.a n : ℤ) = A345909 (n + 1)

end A345909

/-! ## A345909.P12962084962488407152

`eq[1, A085144(eq[1, A010060(n)])]`
-/

namespace A345909.P12962084962488407152
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (SequenceMachineLib.nth (fun j => (f3 j : ℤ) = f4 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345909.P12962084962488407152

namespace A345909

/-- `eq[1, A085144(eq[1, A010060(n)])]` -/
def P12962084962488407152.Spec : Prop :=
  ∀ n, (P12962084962488407152.a n : ℤ) = A345909 (n + 1)

end A345909

/-! ## A345909.P13447888571792853434

`eq[1, A085144(eq[2, A001285(n)])]`
-/

namespace A345909.P13447888571792853434
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (SequenceMachineLib.nth (fun j => (f3 j : ℤ) = f4 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345909.P13447888571792853434

namespace A345909

/-- `eq[1, A085144(eq[2, A001285(n)])]` -/
def P13447888571792853434.Spec : Prop :=
  ∀ n, (P13447888571792853434.a n : ℤ) = A345909 (n + 1)

end A345909

/-! ## A345909.P13552591866696124022

`eq[0, A037861(A268716(n))]`
-/

namespace A345909.P13552591866696124022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037861 (A268716 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345909.P13552591866696124022

namespace A345909

/-- `eq[0, A037861(A268716(n))]` -/
def P13552591866696124022.Spec : Prop :=
  ∀ n, (P13552591866696124022.a n : ℤ) = A345909 (n + 1)

end A345909

/-!
# A345910: Numbers k such that the k-th composition in standard order (row k of A066099) has alternating sum -1.

The programs for A345910, the canonical program `A345910.P5191742223116614398` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345910 has offset 1).

The definition of A345910 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1078 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A345910.P5191742223116614398

`eq[1, -A124754(n)]`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A345910

/-- `eq[1, -A124754(n)]` -/
def P5191742223116614398.Spec : Prop :=
  ∀ n, (P5191742223116614398.a n : ℤ) = A345910 (n + 1)

theorem P5191742223116614398.correct : P5191742223116614398.Spec := by
  intro n
  simp only [A345910, Nat.add_sub_cancel]

end A345910

/-! ## A345910.P4994151929090518971

`eq[A124754(n), A260196(n)]`
-/

namespace A345910.P4994151929090518971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124754 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260196 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345910.P4994151929090518971

namespace A345910

/-- `eq[A124754(n), A260196(n)]` -/
def P4994151929090518971.Spec : Prop :=
  ∀ n, (P4994151929090518971.a n : ℤ) = A345910 (n + 1)

end A345910

/-! ## A345910.P17933038943155984578

`eq[0, A124754(A000069(n+1))]`
-/

namespace A345910.P17933038943155984578
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124754 (A000069 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345910.P17933038943155984578

namespace A345910

/-- `eq[0, A124754(A000069(n+1))]` -/
def P17933038943155984578.Spec : Prop :=
  ∀ n, (P17933038943155984578.a n : ℤ) = A345910 (n + 1)

end A345910

/-! ## A345910.P9858984787178127862

`eq[1, A145037(A006068(n))+2]`
-/

namespace A345910.P9858984787178127862
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145037 (A006068 n).toNat + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345910.P9858984787178127862

namespace A345910

/-- `eq[1, A145037(A006068(n))+2]` -/
def P9858984787178127862.Spec : Prop :=
  ∀ n, (P9858984787178127862.a n : ℤ) = A345910 (n + 1)

end A345910

/-! ## A345910.P13837053783885362689

`eq[A124754(n), A153881(n+1)]`
-/

namespace A345910.P13837053783885362689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124754 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153881 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345910.P13837053783885362689

namespace A345910

/-- `eq[A124754(n), A153881(n+1)]` -/
def P13837053783885362689.Spec : Prop :=
  ∀ n, (P13837053783885362689.a n : ℤ) = A345910 (n + 1)

end A345910

/-! ## A345910.P18395877454378384449

`eq[A089215(n+1), A346633(n)]`
-/

namespace A345910.P18395877454378384449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089215 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346633 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345910.P18395877454378384449

namespace A345910

/-- `eq[A089215(n+1), A346633(n)]` -/
def P18395877454378384449.Spec : Prop :=
  ∀ n, (P18395877454378384449.a n : ℤ) = A345910 (n + 1)

end A345910

/-! ## A345910.P1636391653209390724

`eq[1, A000038(n)-A124754(n)]`
-/

namespace A345910.P1636391653209390724
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n - A124754 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345910.P1636391653209390724

namespace A345910

/-- `eq[1, A000038(n)-A124754(n)]` -/
def P1636391653209390724.Spec : Prop :=
  ∀ n, (P1636391653209390724.a n : ℤ) = A345910 (n + 1)

end A345910

/-! ## A345910.P5713112638609802233

`eq[2, A113679(n)*A124754(n)]`
-/

namespace A345910.P5713112638609802233
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113679 n * A124754 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345910.P5713112638609802233

namespace A345910

/-- `eq[2, A113679(n)*A124754(n)]` -/
def P5713112638609802233.Spec : Prop :=
  ∀ n, (P5713112638609802233.a n : ℤ) = A345910 (n + 1)

end A345910

/-! ## A345910.P4383093151465142006

`eq[2, A085144(A001969(n+1))]`
-/

namespace A345910.P4383093151465142006
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (A001969 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345910.P4383093151465142006

namespace A345910

/-- `eq[2, A085144(A001969(n+1))]` -/
def P4383093151465142006.Spec : Prop :=
  ∀ n, (P4383093151465142006.a n : ℤ) = A345910 (n + 1)

end A345910

/-! ## A345910.P4352125928708805858

`eq[2, A037861(A268716(n))]`
-/

namespace A345910.P4352125928708805858
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037861 (A268716 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345910.P4352125928708805858

namespace A345910

/-- `eq[2, A037861(A268716(n))]` -/
def P4352125928708805858.Spec : Prop :=
  ∀ n, (P4352125928708805858.a n : ℤ) = A345910 (n + 1)

end A345910

/-!
# A345911: Numbers k such that the k-th composition in standard order (row k of A066099) has reverse-alternating sum 1.

The programs for A345911, the canonical program `A345911.P6770222177973440436` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345911 has offset 1).

The definition of A345911 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1275 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A345911.P6770222177973440436

`eq[0, A124754(2*n+1)]`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A345911

/-- `eq[0, A124754(2*n+1)]` -/
def P6770222177973440436.Spec : Prop :=
  ∀ n, (P6770222177973440436.a n : ℤ) = A345911 (n + 1)

theorem P6770222177973440436.correct : P6770222177973440436.Spec := by
  intro n
  simp only [A345911, Nat.add_sub_cancel]

end A345911

/-! ## A345911.P2685404470845842148

`eq[A010059(n), A085144(n)]`
-/

namespace A345911.P2685404470845842148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345911.P2685404470845842148

namespace A345911

/-- `eq[A010059(n), A085144(n)]` -/
def P2685404470845842148.Spec : Prop :=
  ∀ n, (P2685404470845842148.a n : ℤ) = A345911 (n + 1)

end A345911

/-! ## A345911.P5817117253911907477

`eq[-A124754(n), A106400(n)]`
-/

namespace A345911.P5817117253911907477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A124754 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106400 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345911.P5817117253911907477

namespace A345911

/-- `eq[-A124754(n), A106400(n)]` -/
def P5817117253911907477.Spec : Prop :=
  ∀ n, (P5817117253911907477.a n : ℤ) = A345911 (n + 1)

end A345911

/-! ## A345911.P6091073950487846302

`eq[1, A085144(n)+A010060(n)]`
-/

namespace A345911.P6091073950487846302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 n + A010060 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345911.P6091073950487846302

namespace A345911

/-- `eq[1, A085144(n)+A010060(n)]` -/
def P6091073950487846302.Spec : Prop :=
  ∀ n, (P6091073950487846302.a n : ℤ) = A345911 (n + 1)

end A345911

/-! ## A345911.P8681994685378955236

`eq[2, A085144(n)+A001285(n)]`
-/

namespace A345911.P8681994685378955236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 n + A001285 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345911.P8681994685378955236

namespace A345911

/-- `eq[2, A085144(n)+A001285(n)]` -/
def P8681994685378955236.Spec : Prop :=
  ∀ n, (P8681994685378955236.a n : ℤ) = A345911 (n + 1)

end A345911

/-! ## A345911.P4943083073148198514

`eq[1, A085144(n*A001285(n))]`
-/

namespace A345911.P4943083073148198514
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 ((n : ℤ) * A001285 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345911.P4943083073148198514

namespace A345911

/-- `eq[1, A085144(n*A001285(n))]` -/
def P4943083073148198514.Spec : Prop :=
  ∀ n, (P4943083073148198514.a n : ℤ) = A345911 (n + 1)

end A345911

/-! ## A345911.P4155489065879862784

`lt[abs(A145037(A006068(2*n+1))), 1]`
-/

namespace A345911.P4155489065879862784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A145037 (A006068 (2 * n + 1)).toNat|

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A345911.P4155489065879862784

namespace A345911

/-- `lt[abs(A145037(A006068(2*n+1))), 1]` -/
def P4155489065879862784.Spec : Prop :=
  ∀ n, (P4155489065879862784.a n : ℤ) = A345911 (n + 1)

end A345911

/-! ## A345911.P15572268131412339972

`eq[A209281(2*(n+1)), A346633(2*n+1)]`
-/

namespace A345911.P15572268131412339972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209281 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346633 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345911.P15572268131412339972

namespace A345911

/-- `eq[A209281(2*(n+1)), A346633(2*n+1)]` -/
def P15572268131412339972.Spec : Prop :=
  ∀ n, (P15572268131412339972.a n : ℤ) = A345911 (n + 1)

end A345911

/-! ## A345911.P9681857624322402102

`eq[1, A085144(A001969(2*(n+1)))]`
-/

namespace A345911.P9681857624322402102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (A001969 (2 * (n + 1))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345911.P9681857624322402102

namespace A345911

/-- `eq[1, A085144(A001969(2*(n+1)))]` -/
def P9681857624322402102.Spec : Prop :=
  ∀ n, (P9681857624322402102.a n : ℤ) = A345911 (n + 1)

end A345911

/-! ## A345911.P6035229872641304214

`eq[1, A037861(A268716(2*n+1))]`
-/

namespace A345911.P6035229872641304214
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037861 (A268716 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345911.P6035229872641304214

namespace A345911

/-- `eq[1, A037861(A268716(2*n+1))]` -/
def P6035229872641304214.Spec : Prop :=
  ∀ n, (P6035229872641304214.a n : ℤ) = A345911 (n + 1)

end A345911

/-!
# A345912: Numbers k such that the k-th composition in standard order (row k of A066099) has reverse-alternating sum -1.

The programs for A345912, the canonical program `A345912.P4097594024932819424` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345912 has offset 1).

The definition of A345912 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1078 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A345912.P13484537422054175202

`eq[floor(acot(n)), A124754(2*n)]`
-/

namespace A345912.P13484537422054175202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (n : ℝ)⌋

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124754 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345912.P13484537422054175202

namespace A345912

/-- `eq[floor(acot(n)), A124754(2*n)]` -/
def P13484537422054175202.Spec : Prop :=
  ∀ n, (P13484537422054175202.a n : ℤ) = A345912 (n + 1)

end A345912

/-! ## A345912.P4097594024932819424

`eq[0, A124754(A004277(n))]`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A345912

/-- `eq[0, A124754(A004277(n))]` -/
def P4097594024932819424.Spec : Prop :=
  ∀ n, (P4097594024932819424.a n : ℤ) = A345912 (n + 1)

theorem P4097594024932819424.correct : P4097594024932819424.Spec := by
  intro n
  simp only [A345912, Nat.add_sub_cancel]

end A345912

/-! ## A345912.P9013436412742220444

`eq[A106400(n), A124754(n)]`
-/

namespace A345912.P9013436412742220444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106400 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124754 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345912.P9013436412742220444

namespace A345912

/-- `eq[A106400(n), A124754(n)]` -/
def P9013436412742220444.Spec : Prop :=
  ∀ n, (P9013436412742220444.a n : ℤ) = A345912 (n + 1)

end A345912

/-! ## A345912.P869104395424596660

`eq[-A001285(n), A085144(n)]`
-/

namespace A345912.P869104395424596660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A001285 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345912.P869104395424596660

namespace A345912

/-- `eq[-A001285(n), A085144(n)]` -/
def P869104395424596660.Spec : Prop :=
  ∀ n, (P869104395424596660.a n : ℤ) = A345912 (n + 1)

end A345912

/-! ## A345912.P14324656689254450695

`eq[A085144(n)+2, A010059(n)]`
-/

namespace A345912.P14324656689254450695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345912.P14324656689254450695

namespace A345912

/-- `eq[A085144(n)+2, A010059(n)]` -/
def P14324656689254450695.Spec : Prop :=
  ∀ n, (P14324656689254450695.a n : ℤ) = A345912 (n + 1)

end A345912

/-! ## A345912.P2570743195188922039

`eq[A000007(n), A124754(2*n)]`
-/

namespace A345912.P2570743195188922039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124754 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345912.P2570743195188922039

namespace A345912

/-- `eq[A000007(n), A124754(2*n)]` -/
def P2570743195188922039.Spec : Prop :=
  ∀ n, (P2570743195188922039.a n : ℤ) = A345912 (n + 1)

end A345912

/-! ## A345912.P325059612031907163

`eq[A000038(n), A124754(2*n)]`
-/

namespace A345912.P325059612031907163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124754 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345912.P325059612031907163

namespace A345912

/-- `eq[A000038(n), A124754(2*n)]` -/
def P325059612031907163.Spec : Prop :=
  ∀ n, (P325059612031907163.a n : ℤ) = A345912 (n + 1)

end A345912

/-! ## A345912.P5020245306527031891

`eq[0, A124754(A017077(n))]`
-/

namespace A345912.P5020245306527031891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124754 (A017077 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345912.P5020245306527031891

namespace A345912

/-- `eq[0, A124754(A017077(n))]` -/
def P5020245306527031891.Spec : Prop :=
  ∀ n, (P5020245306527031891.a n : ℤ) = A345912 (n + 1)

end A345912

/-! ## A345912.P12363116520301235625

`lt[A037861(A006068(2*n))², 1]`
-/

namespace A345912.P12363116520301235625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037861 (A006068 (2 * n)).toNat ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A345912.P12363116520301235625

namespace A345912

/-- `lt[A037861(A006068(2*n))², 1]` -/
def P12363116520301235625.Spec : Prop :=
  ∀ n, (P12363116520301235625.a n : ℤ) = A345912 (n + 1)

end A345912

/-! ## A345912.P11548926200992495552

`eq[1, A085144(A001969(2*n+1))]`
-/

namespace A345912.P11548926200992495552
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (A001969 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345912.P11548926200992495552

namespace A345912

/-- `eq[1, A085144(A001969(2*n+1))]` -/
def P11548926200992495552.Spec : Prop :=
  ∀ n, (P11548926200992495552.a n : ℤ) = A345912 (n + 1)

end A345912

/-!
# A345913: Numbers k such that the k-th composition in standard order (row k of A066099) has alternating sum >= 0.

The programs for A345913, the canonical program `A345913.P3500601508409132344` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345913 has offset 1).

The definition of A345913 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A345913.P3500601508409132344

`lt[-1, A124754(n)]`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A345913

/-- `lt[-1, A124754(n)]` -/
def P3500601508409132344.Spec : Prop :=
  ∀ n, (P3500601508409132344.a n : ℤ) = A345913 (n + 1)

theorem P3500601508409132344.correct : P3500601508409132344.Spec := by
  intro n
  simp only [A345913, Nat.add_sub_cancel]

end A345913

/-! ## A345913.P790914207010147024

`comp[A345919(1+n)]`
-/

namespace A345913.P790914207010147024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345919 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A345913.P790914207010147024

namespace A345913

/-- `comp[A345919(1+n)]` -/
def P790914207010147024.Spec : Prop :=
  ∀ n, (P790914207010147024.a n : ℤ) = A345913 (n + 1)

end A345913

/-! ## A345913.P4088130316120378897

`∪[A344619(n+1), A345917(n+1)]`
-/

namespace A345913.P4088130316120378897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344619 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345917 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345913.P4088130316120378897

namespace A345913

/-- `∪[A344619(n+1), A345917(n+1)]` -/
def P4088130316120378897.Spec : Prop :=
  ∀ n, (P4088130316120378897.a n : ℤ) = A345913 (n + 1)

end A345913

/-! ## A345913.P2491325693586336557

`lt[0, a(floor(n/2))-A106400(n)]` with `a(0)=1`
-/

namespace A345913.P2491325693586336557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 ⌊(n : ℚ) / 2⌋.toNat - A106400 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345913.P2491325693586336557

namespace A345913

/-- `lt[0, a(floor(n/2))-A106400(n)]` -/
def P2491325693586336557.Spec : Prop :=
  ∀ n, (P2491325693586336557.a n : ℤ) = A345913 (n + 1)

end A345913

/-! ## A345913.P11569331624311431643

`lt[n, 4^A209281(n+1)]`
-/

namespace A345913.P11569331624311431643
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) ^ (A209281 (n + 1) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A345913.P11569331624311431643

namespace A345913

/-- `lt[n, 4^A209281(n+1)]` -/
def P11569331624311431643.Spec : Prop :=
  ∀ n, (P11569331624311431643.a n : ℤ) = A345913 (n + 1)

end A345913

/-! ## A345913.P10514040219947864546

`lt[n, A000302(A209281(n+1))]`
-/

namespace A345913.P10514040219947864546
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000302 (A209281 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345913.P10514040219947864546

namespace A345913

/-- `lt[n, A000302(A209281(n+1))]` -/
def P10514040219947864546.Spec : Prop :=
  ∀ n, (P10514040219947864546.a n : ℤ) = A345913 (n + 1)

end A345913

/-! ## A345913.P17287817175378255677

`lt[A085144(A001969(n+1)), 2]`
-/

namespace A345913.P17287817175378255677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (A001969 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A345913.P17287817175378255677

namespace A345913

/-- `lt[A085144(A001969(n+1)), 2]` -/
def P17287817175378255677.Spec : Prop :=
  ∀ n, (P17287817175378255677.a n : ℤ) = A345913 (n + 1)

end A345913

/-! ## A345913.P3092743741340331695

`lt[A037861(A268716(n)), 2]`
-/

namespace A345913.P3092743741340331695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037861 (A268716 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A345913.P3092743741340331695

namespace A345913

/-- `lt[A037861(A268716(n)), 2]` -/
def P3092743741340331695.Spec : Prop :=
  ∀ n, (P3092743741340331695.a n : ℤ) = A345913 (n + 1)

end A345913

/-!
# A345914: Numbers k such that the k-th composition in standard order (row k of A066099) has reverse-alternating sum >= 0.

The programs for A345914, the canonical program `A345914.P8644614562020067810` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345914 has offset 1).

The definition of A345914 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A345914.P8644614562020067810

`lt[-1, (-1)^n*a(floor(n/2))+1]` with `a(0)=0`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A345914

/-- `lt[-1, (-1)^n*a(floor(n/2))+1]` -/
def P8644614562020067810.Spec : Prop :=
  ∀ n, (P8644614562020067810.a n : ℤ) = A345914 (n + 1)

theorem P8644614562020067810.correct : P8644614562020067810.Spec := by
  intro n
  simp only [A345914, Nat.add_sub_cancel]

end A345914

/-! ## A345914.P2320111917615415610

`comp[lt[a(floor(n/2))/(-1)^n+1, 0]]` with `a(0)=0`
-/

namespace A345914.P2320111917615415610
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [0] fun n f2 =>
  f2 ⌊(n : ℚ) / 2⌋.toNat / ((-1) ^ n : ℚ) + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℚ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A345914.P2320111917615415610

namespace A345914

/-- `comp[lt[a(floor(n/2))/(-1)^n+1, 0]]` -/
def P2320111917615415610.Spec : Prop :=
  ∀ n, (P2320111917615415610.a n : ℤ) = A345914 (n + 1)

end A345914

/-! ## A345914.P15323389817776418709

`comp[lt[1, (-1)^n*a(floor(n/2))-2]]` with `a(0)=0`
-/

namespace A345914.P15323389817776418709
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f3 =>
  (-1) ^ n * f3 ⌊(n : ℚ) / 2⌋.toNat - 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A345914.P15323389817776418709

namespace A345914

/-- `comp[lt[1, (-1)^n*a(floor(n/2))-2]]` -/
def P15323389817776418709.Spec : Prop :=
  ∀ n, (P15323389817776418709.a n : ℤ) = A345914 (n + 1)

end A345914

/-! ## A345914.P12339029285669309564

`comp[A345920(n+1)]`
-/

namespace A345914.P12339029285669309564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345920 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A345914.P12339029285669309564

namespace A345914

/-- `comp[A345920(n+1)]` -/
def P12339029285669309564.Spec : Prop :=
  ∀ n, (P12339029285669309564.a n : ℤ) = A345914 (n + 1)

end A345914

/-! ## A345914.P15340500850656357347

`comp[record[A345920(A328477(n))]]`
-/

namespace A345914.P15340500850656357347
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345920 (A328477 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A345914.P15340500850656357347

namespace A345914

/-- `comp[record[A345920(A328477(n))]]` -/
def P15340500850656357347.Spec : Prop :=
  ∀ n, (P15340500850656357347.a n : ℤ) = A345914 (n + 1)

end A345914

/-! ## A345914.P3227431393240932922

`∪[A344619(n+1), A345918(n+1)]`
-/

namespace A345914.P3227431393240932922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344619 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345918 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345914.P3227431393240932922

namespace A345914

/-- `∪[A344619(n+1), A345918(n+1)]` -/
def P3227431393240932922.Spec : Prop :=
  ∀ n, (P3227431393240932922.a n : ℤ) = A345914 (n + 1)

end A345914

/-! ## A345914.P9318082168949713212

`lt[-1, a(floor(n/2))*A033999(n)+1]` with `a(0)=0`
-/

namespace A345914.P9318082168949713212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  f2 ⌊(n : ℚ) / 2⌋.toNat * A033999 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A345914.P9318082168949713212

namespace A345914

/-- `lt[-1, a(floor(n/2))*A033999(n)+1]` -/
def P9318082168949713212.Spec : Prop :=
  ∀ n, (P9318082168949713212.a n : ℤ) = A345914 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9318082168949713212.correct : P9318082168949713212.Spec := by
  sequence_tactic Tactics.unfold_references [A345914] [A345914.P9318082168949713212.f1, A345914.P9318082168949713212.f2, A345914.P9318082168949713212.a, A345914.P8644614562020067810.f1, A345914.P8644614562020067810.f2, A345914.P8644614562020067810.a] [A033999, A033999.P17703899380244199787.a] {features := []}

end A345914

/-! ## A345914.P10136438932856592271

`lt[-A001285(n), A085144(n)]`
-/

namespace A345914.P10136438932856592271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A001285 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A345914.P10136438932856592271

namespace A345914

/-- `lt[-A001285(n), A085144(n)]` -/
def P10136438932856592271.Spec : Prop :=
  ∀ n, (P10136438932856592271.a n : ℤ) = A345914 (n + 1)

end A345914

/-! ## A345914.P2570296396667301525

`lt[n, A102376(A341916(n))]`
-/

namespace A345914.P2570296396667301525
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102376 (A341916 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345914.P2570296396667301525

namespace A345914

/-- `lt[n, A102376(A341916(n))]` -/
def P2570296396667301525.Spec : Prop :=
  ∀ n, (P2570296396667301525.a n : ℤ) = A345914 (n + 1)

end A345914

/-! ## A345914.P9120329705454433547

`comp[record[A345920(A286622(n))]]`
-/

namespace A345914.P9120329705454433547
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345920 (A286622 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A345914.P9120329705454433547

namespace A345914

/-- `comp[record[A345920(A286622(n))]]` -/
def P9120329705454433547.Spec : Prop :=
  ∀ n, (P9120329705454433547.a n : ℤ) = A345914 (n + 1)

end A345914

/-!
# A345915: Numbers k such that the k-th composition in standard order (row k of A066099) has alternating sum <= 0.

The programs for A345915, the canonical program `A345915.P11247341152074568179` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345915 has offset 1).

The definition of A345915 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A345915.P11247341152074568179

`∪[A344619(n+1), A345919(n+1)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A345915

/-- `∪[A344619(n+1), A345919(n+1)]` -/
def P11247341152074568179.Spec : Prop :=
  ∀ n, (P11247341152074568179.a n : ℤ) = A345915 (n + 1)

theorem P11247341152074568179.correct : P11247341152074568179.Spec := by
  intro n
  simp only [A345915, Nat.add_sub_cancel]

end A345915

/-! ## A345915.P2321526769124859870

`comp[A345917(n+1)]`
-/

namespace A345915.P2321526769124859870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345917 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A345915.P2321526769124859870

namespace A345915

/-- `comp[A345917(n+1)]` -/
def P2321526769124859870.Spec : Prop :=
  ∀ n, (P2321526769124859870.a n : ℤ) = A345915 (n + 1)

end A345915

/-! ## A345915.P14915185089709736410

`lt[A124754(n), 1]`
-/

namespace A345915.P14915185089709736410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124754 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A345915.P14915185089709736410

namespace A345915

/-- `lt[A124754(n), 1]` -/
def P14915185089709736410.Spec : Prop :=
  ∀ n, (P14915185089709736410.a n : ℤ) = A345915 (n + 1)

end A345915

/-! ## A345915.P14308579537680292101

`lt[a(floor(n/2))-A106400(n), 1]` with `a(0)=0`
-/

namespace A345915.P14308579537680292101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 ⌊(n : ℚ) / 2⌋.toNat - A106400 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A345915.P14308579537680292101

namespace A345915

/-- `lt[a(floor(n/2))-A106400(n), 1]` -/
def P14308579537680292101.Spec : Prop :=
  ∀ n, (P14308579537680292101.a n : ℤ) = A345915 (n + 1)

end A345915

/-! ## A345915.P8587765980687606140

`lt[A115516(A006068(n)), 1]`
-/

namespace A345915.P8587765980687606140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115516 (A006068 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A345915.P8587765980687606140

namespace A345915

/-- `lt[A115516(A006068(n)), 1]` -/
def P8587765980687606140.Spec : Prop :=
  ∀ n, (P8587765980687606140.a n : ℤ) = A345915 (n + 1)

end A345915

/-! ## A345915.P8953806804979248317

`comp[A003188(A072600(n+1))]`
-/

namespace A345915.P8953806804979248317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003188 (A072600 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A345915.P8953806804979248317

namespace A345915

/-- `comp[A003188(A072600(n+1))]` -/
def P8953806804979248317.Spec : Prop :=
  ∀ n, (P8953806804979248317.a n : ℤ) = A345915 (n + 1)

end A345915

/-! ## A345915.P1579208826462919010

`lt[A085144(lt[A106400(n), 0]), 1]`
-/

namespace A345915.P1579208826462919010
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106400 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f4 j : ℤ)) n

end

end A345915.P1579208826462919010

namespace A345915

/-- `lt[A085144(lt[A106400(n), 0]), 1]` -/
def P1579208826462919010.Spec : Prop :=
  ∀ n, (P1579208826462919010.a n : ℤ) = A345915 (n + 1)

end A345915

/-! ## A345915.P8103080768438870535

`lt[A085144(lt[1, A001285(n)]), 1]`
-/

namespace A345915.P8103080768438870535
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f4 j : ℤ)) n

end

end A345915.P8103080768438870535

namespace A345915

/-- `lt[A085144(lt[1, A001285(n)]), 1]` -/
def P8103080768438870535.Spec : Prop :=
  ∀ n, (P8103080768438870535.a n : ℤ) = A345915 (n + 1)

end A345915

/-! ## A345915.P16252540686675843474

`lt[A085144(lt[A010059(n), 1]), 1]`
-/

namespace A345915.P16252540686675843474
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f4 j : ℤ)) n

end

end A345915.P16252540686675843474

namespace A345915

/-- `lt[A085144(lt[A010059(n), 1]), 1]` -/
def P16252540686675843474.Spec : Prop :=
  ∀ n, (P16252540686675843474.a n : ℤ) = A345915 (n + 1)

end A345915

/-! ## A345915.P15869666477422487001

`lt[0, A037861(A268716(n))]`
-/

namespace A345915.P15869666477422487001
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037861 (A268716 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345915.P15869666477422487001

namespace A345915

/-- `lt[0, A037861(A268716(n))]` -/
def P15869666477422487001.Spec : Prop :=
  ∀ n, (P15869666477422487001.a n : ℤ) = A345915 (n + 1)

end A345915

/-!
# A345916: Numbers k such that the k-th composition in standard order (row k of A066099) has reverse-alternating sum <= 0.

The programs for A345916, the canonical program `A345916.P4383245463920812347` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345916 has offset 1).

The definition of A345916 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A345916.P4383245463920812347

`lt[(-1)^n*a(floor(n/2))+1, 1]` with `a(0)=0`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A345916

/-- `lt[(-1)^n*a(floor(n/2))+1, 1]` -/
def P4383245463920812347.Spec : Prop :=
  ∀ n, (P4383245463920812347.a n : ℤ) = A345916 (n + 1)

theorem P4383245463920812347.correct : P4383245463920812347.Spec := by
  intro n
  simp only [A345916, Nat.add_sub_cancel]

end A345916

/-! ## A345916.P12176275377043832064

`lt[a(floor(n/2))/(-1)^n+1, 1]` with `a(0)=0`
-/

namespace A345916.P12176275377043832064
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 ⌊(n : ℚ) / 2⌋.toNat / ((-1) ^ n : ℚ) + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A345916.P12176275377043832064

namespace A345916

/-- `lt[a(floor(n/2))/(-1)^n+1, 1]` -/
def P12176275377043832064.Spec : Prop :=
  ∀ n, (P12176275377043832064.a n : ℤ) = A345916 (n + 1)

end A345916

/-! ## A345916.P1855411086548972166

`∪[A344619(n+1), A345920(n+1)]`
-/

namespace A345916.P1855411086548972166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344619 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345920 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345916.P1855411086548972166

namespace A345916

/-- `∪[A344619(n+1), A345920(n+1)]` -/
def P1855411086548972166.Spec : Prop :=
  ∀ n, (P1855411086548972166.a n : ℤ) = A345916 (n + 1)

end A345916

/-! ## A345916.P4123157058738050208

`comp[A345918(n+1)]`
-/

namespace A345916.P4123157058738050208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345918 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A345916.P4123157058738050208

namespace A345916

/-- `comp[A345918(n+1)]` -/
def P4123157058738050208.Spec : Prop :=
  ∀ n, (P4123157058738050208.a n : ℤ) = A345916 (n + 1)

end A345916

/-! ## A345916.P6383368470186693749

`lt[A085144(n), char[xor(n, 2*n)]]`
-/

namespace A345916.P6383368470186693749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A345916.P6383368470186693749

namespace A345916

/-- `lt[A085144(n), char[xor(n, 2*n)]]` -/
def P6383368470186693749.Spec : Prop :=
  ∀ n, (P6383368470186693749.a n : ℤ) = A345916 (n + 1)

end A345916

/-! ## A345916.P7629918426161515644

`lt[a(floor(n/2))*A033999(n)+1, 1]` with `a(0)=0`
-/

namespace A345916.P7629918426161515644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 ⌊(n : ℚ) / 2⌋.toNat * A033999 n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A345916.P7629918426161515644

namespace A345916

/-- `lt[a(floor(n/2))*A033999(n)+1, 1]` -/
def P7629918426161515644.Spec : Prop :=
  ∀ n, (P7629918426161515644.a n : ℤ) = A345916 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7629918426161515644.correct : P7629918426161515644.Spec := by
  sequence_tactic Tactics.unfold_references [A345916] [A345916.P7629918426161515644.f1, A345916.P7629918426161515644.f2, A345916.P7629918426161515644.a, A345916.P4383245463920812347.f1, A345916.P4383245463920812347.f2, A345916.P4383245463920812347.a] [A033999, A033999.P17703899380244199787.a] {features := []}

end A345916

/-! ## A345916.P10461375069383719325

`lt[1-a(floor(n/2))*A165326(n), 1]` with `a(0)=0`
-/

namespace A345916.P10461375069383719325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  1 - f1 ⌊(n : ℚ) / 2⌋.toNat * A165326 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A345916.P10461375069383719325

namespace A345916

/-- `lt[1-a(floor(n/2))*A165326(n), 1]` -/
def P10461375069383719325.Spec : Prop :=
  ∀ n, (P10461375069383719325.a n : ℤ) = A345916 (n + 1)

end A345916

/-! ## A345916.P2503995918305758709

`lt[A085144(n), A010059(n)]`
-/

namespace A345916.P2503995918305758709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A345916.P2503995918305758709

namespace A345916

/-- `lt[A085144(n), A010059(n)]` -/
def P2503995918305758709.Spec : Prop :=
  ∀ n, (P2503995918305758709.a n : ℤ) = A345916 (n + 1)

end A345916

/-! ## A345916.P14928733674034365165

`lt[A085144(n), cos(A001285(n))]`
-/

namespace A345916.P14928733674034365165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cos (A001285 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A345916.P14928733674034365165

namespace A345916

/-- `lt[A085144(n), cos(A001285(n))]` -/
def P14928733674034365165.Spec : Prop :=
  ∀ n, (P14928733674034365165.a n : ℤ) = A345916 (n + 1)

end A345916

/-! ## A345916.P9406516247823802875

`lt[A085144(n), sin(A106400(n))]`
-/

namespace A345916.P9406516247823802875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sin (A106400 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A345916.P9406516247823802875

namespace A345916

/-- `lt[A085144(n), sin(A106400(n))]` -/
def P9406516247823802875.Spec : Prop :=
  ∀ n, (P9406516247823802875.a n : ℤ) = A345916 (n + 1)

end A345916

/-! ## A345916.P822874545497090963

`lt[A085144(n)+A010060(n), 1]`
-/

namespace A345916.P822874545497090963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 n + A010060 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A345916.P822874545497090963

namespace A345916

/-- `lt[A085144(n)+A010060(n), 1]` -/
def P822874545497090963.Spec : Prop :=
  ∀ n, (P822874545497090963.a n : ℤ) = A345916 (n + 1)

end A345916

/-! ## A345916.P15959357454572180276

`lt[A145037(A153154(n)), 1]`
-/

namespace A345916.P15959357454572180276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145037 (A153154 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A345916.P15959357454572180276

namespace A345916

/-- `lt[A145037(A153154(n)), 1]` -/
def P15959357454572180276.Spec : Prop :=
  ∀ n, (P15959357454572180276.a n : ℤ) = A345916 (n + 1)

end A345916

/-!
# A345917: Numbers k such that the k-th composition in standard order (row k of A066099) has alternating sum > 0.

The programs for A345917, the canonical program `A345917.P14187292202420239137` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345917 has offset 1).

The definition of A345917 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A345917.P14187292202420239137

`comp[A345915(1+n)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A345917

/-- `comp[A345915(1+n)]` -/
def P14187292202420239137.Spec : Prop :=
  ∀ n, (P14187292202420239137.a n : ℤ) = A345917 (n + 1)

theorem P14187292202420239137.correct : P14187292202420239137.Spec := by
  intro n
  simp only [A345917, Nat.add_sub_cancel]

end A345917

/-! ## A345917.P622103559827882107

`lt[0, A124754(n)]`
-/

namespace A345917.P622103559827882107
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124754 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345917.P622103559827882107

namespace A345917

/-- `lt[0, A124754(n)]` -/
def P622103559827882107.Spec : Prop :=
  ∀ n, (P622103559827882107.a n : ℤ) = A345917 (n + 1)

end A345917

/-! ## A345917.P3811678977420717808

`∩[A345913(n+1), A345921(n+1)]`
-/

namespace A345917.P3811678977420717808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345913 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345921 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345917.P3811678977420717808

namespace A345917

/-- `∩[A345913(n+1), A345921(n+1)]` -/
def P3811678977420717808.Spec : Prop :=
  ∀ n, (P3811678977420717808.a n : ℤ) = A345917 (n + 1)

end A345917

/-! ## A345917.P13461619961213186974

`lt[0, a(floor(n/2))-A106400(n)]` with `a(0)=0`
-/

namespace A345917.P13461619961213186974
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  f2 ⌊(n : ℚ) / 2⌋.toNat - A106400 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345917.P13461619961213186974

namespace A345917

/-- `lt[0, a(floor(n/2))-A106400(n)]` -/
def P13461619961213186974.Spec : Prop :=
  ∀ n, (P13461619961213186974.a n : ℤ) = A345917 (n + 1)

end A345917

/-! ## A345917.P4369205480484022739

`lt[2*n+1, 4^A209281(n+1)]`
-/

namespace A345917.P4369205480484022739
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) ^ (A209281 (n + 1) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A345917.P4369205480484022739

namespace A345917

/-- `lt[2*n+1, 4^A209281(n+1)]` -/
def P4369205480484022739.Spec : Prop :=
  ∀ n, (P4369205480484022739.a n : ℤ) = A345917 (n + 1)

end A345917

/-! ## A345917.P366288238895670574

`lt[A037861(A006068(n)), 0]`
-/

namespace A345917.P366288238895670574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037861 (A006068 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A345917.P366288238895670574

namespace A345917

/-- `lt[A037861(A006068(n)), 0]` -/
def P366288238895670574.Spec : Prop :=
  ∀ n, (P366288238895670574.a n : ℤ) = A345917 (n + 1)

end A345917

/-! ## A345917.P3924140636371905894

`lt[A037861(A268716(n)), 1]`
-/

namespace A345917.P3924140636371905894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037861 (A268716 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A345917.P3924140636371905894

namespace A345917

/-- `lt[A037861(A268716(n)), 1]` -/
def P3924140636371905894.Spec : Prop :=
  ∀ n, (P3924140636371905894.a n : ℤ) = A345917 (n + 1)

end A345917

/-! ## A345917.P16101042242571451321

`lt[1, A085144(lt[2, A268727(n)])]`
-/

namespace A345917.P16101042242571451321
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268727 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (SequenceMachineLib.nth (fun j => (f3 j : ℤ) < f4 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345917.P16101042242571451321

namespace A345917

/-- `lt[1, A085144(lt[2, A268727(n)])]` -/
def P16101042242571451321.Spec : Prop :=
  ∀ n, (P16101042242571451321.a n : ℤ) = A345917 (n + 1)

end A345917

/-! ## A345917.P9945726778185596679

`lt[0, A195017(A057335(n))]`
-/

namespace A345917.P9945726778185596679
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195017 (A057335 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345917.P9945726778185596679

namespace A345917

/-- `lt[0, A195017(A057335(n))]` -/
def P9945726778185596679.Spec : Prop :=
  ∀ n, (P9945726778185596679.a n : ℤ) = A345917 (n + 1)

end A345917

/-!
# A345918: Numbers k such that the k-th composition in standard order (row k of A066099) has reverse-alternating sum > 0.

The programs for A345918, the canonical program `A345918.P8360854850388057639` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345918 has offset 1).

The definition of A345918 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A345918.P8360854850388057639

`lt[0, (-1)^n*a(floor(n/2))+1]` with `a(0)=0`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A345918

/-- `lt[0, (-1)^n*a(floor(n/2))+1]` -/
def P8360854850388057639.Spec : Prop :=
  ∀ n, (P8360854850388057639.a n : ℤ) = A345918 (n + 1)

theorem P8360854850388057639.correct : P8360854850388057639.Spec := by
  intro n
  simp only [A345918, Nat.add_sub_cancel]

end A345918

/-! ## A345918.P3986652042285703274

`lt[0, a(floor(n/2))/(-1)^n+1]` with `a(0)=0`
-/

namespace A345918.P3986652042285703274
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℚ := SequenceMachineLib.rec [0] fun n f2 =>
  f2 ⌊(n : ℚ) / 2⌋.toNat / ((-1) ^ n : ℚ) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A345918.P3986652042285703274

namespace A345918

/-- `lt[0, a(floor(n/2))/(-1)^n+1]` -/
def P3986652042285703274.Spec : Prop :=
  ∀ n, (P3986652042285703274.a n : ℤ) = A345918 (n + 1)

end A345918

/-! ## A345918.P7290456787595567622

`comp[A345916(1+n)]`
-/

namespace A345918.P7290456787595567622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345916 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A345918.P7290456787595567622

namespace A345918

/-- `comp[A345916(1+n)]` -/
def P7290456787595567622.Spec : Prop :=
  ∀ n, (P7290456787595567622.a n : ℤ) = A345918 (n + 1)

end A345918

/-! ## A345918.P1323757409936499057

`comp[record[A345916(A328576(n))]]`
-/

namespace A345918.P1323757409936499057
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345916 (A328576 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A345918.P1323757409936499057

namespace A345918

/-- `comp[record[A345916(A328576(n))]]` -/
def P1323757409936499057.Spec : Prop :=
  ∀ n, (P1323757409936499057.a n : ℤ) = A345918 (n + 1)

end A345918

/-! ## A345918.P13594843517391013430

`∩[A345914(n+1), A345921(n+1)]`
-/

namespace A345918.P13594843517391013430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345914 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345921 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345918.P13594843517391013430

namespace A345918

/-- `∩[A345914(n+1), A345921(n+1)]` -/
def P13594843517391013430.Spec : Prop :=
  ∀ n, (P13594843517391013430.a n : ℤ) = A345918 (n + 1)

end A345918

/-! ## A345918.P9717038231376971252

`lt[0, a(floor(n/2))*A033999(n)+1]` with `a(0)=0`
-/

namespace A345918.P9717038231376971252
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  f2 ⌊(n : ℚ) / 2⌋.toNat * A033999 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345918.P9717038231376971252

namespace A345918

/-- `lt[0, a(floor(n/2))*A033999(n)+1]` -/
def P9717038231376971252.Spec : Prop :=
  ∀ n, (P9717038231376971252.a n : ℤ) = A345918 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9717038231376971252.correct : P9717038231376971252.Spec := by
  sequence_tactic Tactics.unfold_references [A345918] [A345918.P9717038231376971252.f1, A345918.P9717038231376971252.f2, A345918.P9717038231376971252.a, A345918.P8360854850388057639.f1, A345918.P8360854850388057639.f2, A345918.P8360854850388057639.a] [A033999, A033999.P17703899380244199787.a] {features := []}

end A345918

/-! ## A345918.P12720952338323139259

`lt[0, 1-a(floor(n/2))*A062157(n)]` with `a(0)=0`
-/

namespace A345918.P12720952338323139259
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  1 - f2 ⌊(n : ℚ) / 2⌋.toNat * A062157 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345918.P12720952338323139259

namespace A345918

/-- `lt[0, 1-a(floor(n/2))*A062157(n)]` -/
def P12720952338323139259.Spec : Prop :=
  ∀ n, (P12720952338323139259.a n : ℤ) = A345918 (n + 1)

end A345918

/-! ## A345918.P16176630562788314357

`lt[-A010060(n), A085144(n)]`
-/

namespace A345918.P16176630562788314357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A010060 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A345918.P16176630562788314357

namespace A345918

/-- `lt[-A010060(n), A085144(n)]` -/
def P16176630562788314357.Spec : Prop :=
  ∀ n, (P16176630562788314357.a n : ℤ) = A345918 (n + 1)

end A345918

/-! ## A345918.P3368225152289731297

`lt[0, 1-a(floor(n/2))*A165326(n)]` with `a(0)=0`
-/

namespace A345918.P3368225152289731297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  1 - f2 ⌊(n : ℚ) / 2⌋.toNat * A165326 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345918.P3368225152289731297

namespace A345918

/-- `lt[0, 1-a(floor(n/2))*A165326(n)]` -/
def P3368225152289731297.Spec : Prop :=
  ∀ n, (P3368225152289731297.a n : ℤ) = A345918 (n + 1)

end A345918

/-! ## A345918.P10399930014783160535

`comp[record[A345916(A328388(n))]]`
-/

namespace A345918.P10399930014783160535
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345916 (A328388 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A345918.P10399930014783160535

namespace A345918

/-- `comp[record[A345916(A328388(n))]]` -/
def P10399930014783160535.Spec : Prop :=
  ∀ n, (P10399930014783160535.a n : ℤ) = A345918 (n + 1)

end A345918

/-!
# A345919: Numbers k such that the k-th composition in standard order (row k of A066099) has alternating sum < 0.

The programs for A345919, the canonical program `A345919.P8084840679565092442` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345919 has offset 1).

The definition of A345919 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5201 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A345919.P8084840679565092442

`lt[A124754(n), 0]`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A345919

/-- `lt[A124754(n), 0]` -/
def P8084840679565092442.Spec : Prop :=
  ∀ n, (P8084840679565092442.a n : ℤ) = A345919 (n + 1)

theorem P8084840679565092442.correct : P8084840679565092442.Spec := by
  intro n
  simp only [A345919, Nat.add_sub_cancel]

end A345919

/-! ## A345919.P1693946286377210072

`eq[1, A000005(floor(2^A124754(n))+1)]`
-/

namespace A345919.P1693946286377210072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (⌊(2 : ℚ) ^ (A124754 n : ℤ)⌋ + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345919.P1693946286377210072

namespace A345919

/-- `eq[1, A000005(floor(2^A124754(n))+1)]` -/
def P1693946286377210072.Spec : Prop :=
  ∀ n, (P1693946286377210072.a n : ℤ) = A345919 (n + 1)

end A345919

/-! ## A345919.P11999165112564533538

`comp[A345913(n+1)]`
-/

namespace A345919.P11999165112564533538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345913 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A345919.P11999165112564533538

namespace A345919

/-- `comp[A345913(n+1)]` -/
def P11999165112564533538.Spec : Prop :=
  ∀ n, (P11999165112564533538.a n : ℤ) = A345919 (n + 1)

end A345919

/-! ## A345919.P5189924886826611934

`∩[A345915(n+1), A345921(n+1)]`
-/

namespace A345919.P5189924886826611934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345915 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345921 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345919.P5189924886826611934

namespace A345919

/-- `∩[A345915(n+1), A345921(n+1)]` -/
def P5189924886826611934.Spec : Prop :=
  ∀ n, (P5189924886826611934.a n : ℤ) = A345919 (n + 1)

end A345919

/-! ## A345919.P17656127478153138515

`lt[4^A209281(1+n), n]`
-/

namespace A345919.P17656127478153138515
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) ^ (A209281 (1 + n) : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A345919.P17656127478153138515

namespace A345919

/-- `lt[4^A209281(1+n), n]` -/
def P17656127478153138515.Spec : Prop :=
  ∀ n, (P17656127478153138515.a n : ℤ) = A345919 (n + 1)

end A345919

/-! ## A345919.P13018249284960089716

`lt[a(floor(n/2))-A106400(n), 0]` with `a(0)=0`
-/

namespace A345919.P13018249284960089716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 ⌊(n : ℚ) / 2⌋.toNat - A106400 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A345919.P13018249284960089716

namespace A345919

/-- `lt[a(floor(n/2))-A106400(n), 0]` -/
def P13018249284960089716.Spec : Prop :=
  ∀ n, (P13018249284960089716.a n : ℤ) = A345919 (n + 1)

end A345919

/-! ## A345919.P13269121036399896298

`lt[A145037(A006068(n)), 0]`
-/

namespace A345919.P13269121036399896298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145037 (A006068 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A345919.P13269121036399896298

namespace A345919

/-- `lt[A145037(A006068(n)), 0]` -/
def P13269121036399896298.Spec : Prop :=
  ∀ n, (P13269121036399896298.a n : ℤ) = A345919 (n + 1)

end A345919

/-! ## A345919.P9622633450203141973

`lt[A000302(A209281(n+1)), n]`
-/

namespace A345919.P9622633450203141973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000302 (A209281 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A345919.P9622633450203141973

namespace A345919

/-- `lt[A000302(A209281(n+1)), n]` -/
def P9622633450203141973.Spec : Prop :=
  ∀ n, (P9622633450203141973.a n : ℤ) = A345919 (n + 1)

end A345919

/-! ## A345919.P597720701939465102

`lt[A085144(comp[xor(n, 2*n)]), 0]`
-/

namespace A345919.P597720701939465102
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A345919.P597720701939465102

namespace A345919

/-- `lt[A085144(comp[xor(n, 2*n)]), 0]` -/
def P597720701939465102.Spec : Prop :=
  ∀ n, (P597720701939465102.a n : ℤ) = A345919 (n + 1)

end A345919

/-! ## A345919.P7446373505959345647

`lt[1, A085144(A001969(n+1))]`
-/

namespace A345919.P7446373505959345647
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (A001969 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345919.P7446373505959345647

namespace A345919

/-- `lt[1, A085144(A001969(n+1))]` -/
def P7446373505959345647.Spec : Prop :=
  ∀ n, (P7446373505959345647.a n : ℤ) = A345919 (n + 1)

end A345919

/-! ## A345919.P7606501579957007010

`lt[1, A037861(A268716(n))]`
-/

namespace A345919.P7606501579957007010
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037861 (A268716 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345919.P7606501579957007010

namespace A345919

/-- `lt[1, A037861(A268716(n))]` -/
def P7606501579957007010.Spec : Prop :=
  ∀ n, (P7606501579957007010.a n : ℤ) = A345919 (n + 1)

end A345919

/-! ## A345919.P336622814594172042

`lt[1, A037861(2*A006068(n))]`
-/

namespace A345919.P336622814594172042
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037861 (2 * A006068 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345919.P336622814594172042

namespace A345919

/-- `lt[1, A037861(2*A006068(n))]` -/
def P336622814594172042.Spec : Prop :=
  ∀ n, (P336622814594172042.a n : ℤ) = A345919 (n + 1)

end A345919

/-!
# A345920: Numbers k such that the k-th composition in standard order (row k of A066099) has reverse-alternating sum < 0.

The programs for A345920, the canonical program `A345920.P13379967221933288435` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345920 has offset 1).

The definition of A345920 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A345920.P13379967221933288435

`lt[(-1)^n*a(floor(n/2))+1, 0]` with `a(0)=0`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A345920

/-- `lt[(-1)^n*a(floor(n/2))+1, 0]` -/
def P13379967221933288435.Spec : Prop :=
  ∀ n, (P13379967221933288435.a n : ℤ) = A345920 (n + 1)

theorem P13379967221933288435.correct : P13379967221933288435.Spec := by
  intro n
  simp only [A345920, Nat.add_sub_cancel]

end A345920

/-! ## A345920.P6093454401002449175

`lt[a(floor(n/2))/(-1)^n+1, 0]` with `a(0)=0`
-/

namespace A345920.P6093454401002449175
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 ⌊(n : ℚ) / 2⌋.toNat / ((-1) ^ n : ℚ) + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A345920.P6093454401002449175

namespace A345920

/-- `lt[a(floor(n/2))/(-1)^n+1, 0]` -/
def P6093454401002449175.Spec : Prop :=
  ∀ n, (P6093454401002449175.a n : ℤ) = A345920 (n + 1)

end A345920

/-! ## A345920.P16742768544049657562

`lt[1, (-1)^n*a(floor(n/2))-2]` with `a(0)=0`
-/

namespace A345920.P16742768544049657562
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  (-1) ^ n * f2 ⌊(n : ℚ) / 2⌋.toNat - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345920.P16742768544049657562

namespace A345920

/-- `lt[1, (-1)^n*a(floor(n/2))-2]` -/
def P16742768544049657562.Spec : Prop :=
  ∀ n, (P16742768544049657562.a n : ℤ) = A345920 (n + 1)

end A345920

/-! ## A345920.P17810530879646441723

`lt[1, a(floor(n/2))/(-1)^n-2]` with `a(0)=0`
-/

namespace A345920.P17810530879646441723
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℚ := SequenceMachineLib.rec [0] fun n f2 =>
  f2 ⌊(n : ℚ) / 2⌋.toNat / ((-1) ^ n : ℚ) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A345920.P17810530879646441723

namespace A345920

/-- `lt[1, a(floor(n/2))/(-1)^n-2]` -/
def P17810530879646441723.Spec : Prop :=
  ∀ n, (P17810530879646441723.a n : ℤ) = A345920 (n + 1)

end A345920

/-! ## A345920.P2170787818849506515

`comp[A345914(n+1)]`
-/

namespace A345920.P2170787818849506515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345914 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A345920.P2170787818849506515

namespace A345920

/-- `comp[A345914(n+1)]` -/
def P2170787818849506515.Spec : Prop :=
  ∀ n, (P2170787818849506515.a n : ℤ) = A345920 (n + 1)

end A345920

/-! ## A345920.P17443482288583035518

`∩[A345916(n+1), A345921(n+1)]`
-/

namespace A345920.P17443482288583035518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345916 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345921 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345920.P17443482288583035518

namespace A345920

/-- `∩[A345916(n+1), A345921(n+1)]` -/
def P17443482288583035518.Spec : Prop :=
  ∀ n, (P17443482288583035518.a n : ℤ) = A345920 (n + 1)

end A345920

/-! ## A345920.P15556825320029469585

`lt[a(floor(n/2))*A033999(n)+1, 0]` with `a(0)=0`
-/

namespace A345920.P15556825320029469585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 ⌊(n : ℚ) / 2⌋.toNat * A033999 n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A345920.P15556825320029469585

namespace A345920

/-- `lt[a(floor(n/2))*A033999(n)+1, 0]` -/
def P15556825320029469585.Spec : Prop :=
  ∀ n, (P15556825320029469585.a n : ℤ) = A345920 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15556825320029469585.correct : P15556825320029469585.Spec := by
  sequence_tactic Tactics.unfold_references [A345920] [A345920.P15556825320029469585.f1, A345920.P15556825320029469585.f2, A345920.P15556825320029469585.a, A345920.P13379967221933288435.f1, A345920.P13379967221933288435.f2, A345920.P13379967221933288435.a] [A033999, A033999.P17703899380244199787.a] {features := []}

end A345920

/-! ## A345920.P3071055103442433244

`lt[A010060(n), -A085144(n)]`
-/

namespace A345920.P3071055103442433244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A085144 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A345920.P3071055103442433244

namespace A345920

/-- `lt[A010060(n), -A085144(n)]` -/
def P3071055103442433244.Spec : Prop :=
  ∀ n, (P3071055103442433244.a n : ℤ) = A345920 (n + 1)

end A345920

/-! ## A345920.P16692937464917058990

`lt[A085144(n)+A001285(n), 1]`
-/

namespace A345920.P16692937464917058990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 n + A001285 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A345920.P16692937464917058990

namespace A345920

/-- `lt[A085144(n)+A001285(n), 1]` -/
def P16692937464917058990.Spec : Prop :=
  ∀ n, (P16692937464917058990.a n : ℤ) = A345920 (n + 1)

end A345920

/-! ## A345920.P3308048135762963547

`lt[A085144(n)+1, A010059(n)]`
-/

namespace A345920.P3308048135762963547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A345920.P3308048135762963547

namespace A345920

/-- `lt[A085144(n)+1, A010059(n)]` -/
def P3308048135762963547.Spec : Prop :=
  ∀ n, (P3308048135762963547.a n : ℤ) = A345920 (n + 1)

end A345920

/-! ## A345920.P18046082806686294441

`lt[A102376(A341916(n)), n]`
-/

namespace A345920.P18046082806686294441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102376 (A341916 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A345920.P18046082806686294441

namespace A345920

/-- `lt[A102376(A341916(n)), n]` -/
def P18046082806686294441.Spec : Prop :=
  ∀ n, (P18046082806686294441.a n : ℤ) = A345920 (n + 1)

end A345920

/-!
# A345921: Numbers k such that the k-th composition in standard order (row k of A066099) has alternating sum != 0.

The programs for A345921, the canonical program `A345921.P16733662269777067233` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345921 has offset 1).

The definition of A345921 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A345921.P9884094069856383825

`comp[eq[0, (-1)^n*a(floor(n/2))+1]]` with `a(0)=0`
-/

namespace A345921.P9884094069856383825
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f3 =>
  (-1) ^ n * f3 ⌊(n : ℚ) / 2⌋.toNat + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A345921.P9884094069856383825

namespace A345921

/-- `comp[eq[0, (-1)^n*a(floor(n/2))+1]]` -/
def P9884094069856383825.Spec : Prop :=
  ∀ n, (P9884094069856383825.a n : ℤ) = A345921 (n + 1)

end A345921

/-! ## A345921.P1697401013111940397

`comp[eq[0, a(floor(n/2))/(-1)^n+1]]` with `a(0)=0`
-/

namespace A345921.P1697401013111940397
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℚ := SequenceMachineLib.rec [0] fun n f3 =>
  f3 ⌊(n : ℚ) / 2⌋.toNat / ((-1) ^ n : ℚ) + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℚ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A345921.P1697401013111940397

namespace A345921

/-- `comp[eq[0, a(floor(n/2))/(-1)^n+1]]` -/
def P1697401013111940397.Spec : Prop :=
  ∀ n, (P1697401013111940397.a n : ℤ) = A345921 (n + 1)

end A345921

/-! ## A345921.P9967062412901163068

`comp[A344619(1+n)]`
-/

namespace A345921.P9967062412901163068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344619 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A345921.P9967062412901163068

namespace A345921

/-- `comp[A344619(1+n)]` -/
def P9967062412901163068.Spec : Prop :=
  ∀ n, (P9967062412901163068.a n : ℤ) = A345921 (n + 1)

end A345921

/-! ## A345921.P16733662269777067233

`lt[0, abs(A124754(n))]`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A345921

/-- `lt[0, abs(A124754(n))]` -/
def P16733662269777067233.Spec : Prop :=
  ∀ n, (P16733662269777067233.a n : ℤ) = A345921 (n + 1)

theorem P16733662269777067233.correct : P16733662269777067233.Spec := by
  intro n
  simp only [A345921, Nat.add_sub_cancel]

end A345921

/-! ## A345921.P7890157188996663286

`comp[floor(A345911(n+1)/2)]`
-/

namespace A345921.P7890157188996663286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A345911 (n + 1) : ℚ) / 2⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A345921.P7890157188996663286

namespace A345921

/-- `comp[floor(A345911(n+1)/2)]` -/
def P7890157188996663286.Spec : Prop :=
  ∀ n, (P7890157188996663286.a n : ℤ) = A345921 (n + 1)

end A345921

/-! ## A345921.P15318049250839850633

`eq[0, A000007(abs(A124754(n)))]`
-/

namespace A345921.P15318049250839850633
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 |A124754 n|.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345921.P15318049250839850633

namespace A345921

/-- `eq[0, A000007(abs(A124754(n)))]` -/
def P15318049250839850633.Spec : Prop :=
  ∀ n, (P15318049250839850633.a n : ℤ) = A345921 (n + 1)

end A345921

/-! ## A345921.P16227735771341831233

`eq[0, A000007(A124754(n)²)]`
-/

namespace A345921.P16227735771341831233
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A124754 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345921.P16227735771341831233

namespace A345921

/-- `eq[0, A000007(A124754(n)²)]` -/
def P16227735771341831233.Spec : Prop :=
  ∀ n, (P16227735771341831233.a n : ℤ) = A345921 (n + 1)

end A345921

/-! ## A345921.P3397539908842196087

`∪[A345917(n+1), A345919(n+1)]`
-/

namespace A345921.P3397539908842196087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345917 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345919 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345921.P3397539908842196087

namespace A345921

/-- `∪[A345917(n+1), A345919(n+1)]` -/
def P3397539908842196087.Spec : Prop :=
  ∀ n, (P3397539908842196087.a n : ℤ) = A345921 (n + 1)

end A345921

/-! ## A345921.P7185933132463284104

`∪[A345918(n+1), A345920(n+1)]`
-/

namespace A345921.P7185933132463284104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345918 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345920 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345921.P7185933132463284104

namespace A345921

/-- `∪[A345918(n+1), A345920(n+1)]` -/
def P7185933132463284104.Spec : Prop :=
  ∀ n, (P7185933132463284104.a n : ℤ) = A345921 (n + 1)

end A345921

/-! ## A345921.P5669625548921380266

`lt[0, abs(A145037(A006068(n)))]`
-/

namespace A345921.P5669625548921380266
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A145037 (A006068 n).toNat|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A345921.P5669625548921380266

namespace A345921

/-- `lt[0, abs(A145037(A006068(n)))]` -/
def P5669625548921380266.Spec : Prop :=
  ∀ n, (P5669625548921380266.a n : ℤ) = A345921 (n + 1)

end A345921

/-! ## A345921.P753724763877017277

`A004526(A345916(n+2))`
-/

namespace A345921.P753724763877017277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A345916 (n + 2)).toNat

end

end A345921.P753724763877017277

namespace A345921

/-- `A004526(A345916(n+2))` -/
def P753724763877017277.Spec : Prop :=
  ∀ n, P753724763877017277.a n = A345921 (n + 1)

end A345921

/-! ## A345921.P6927370426101898793

`comp[A004526(A345911(n+1))]`
-/

namespace A345921.P6927370426101898793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A345911 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A345921.P6927370426101898793

namespace A345921

/-- `comp[A004526(A345911(n+1))]` -/
def P6927370426101898793.Spec : Prop :=
  ∀ n, (P6927370426101898793.a n : ℤ) = A345921 (n + 1)

end A345921

/-!
# A345922: Numbers k such that the k-th composition in standard order (row k of A066099) has reverse-alternating sum 2.

The programs for A345922, the canonical program `A345922.P8413798084305217508` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345922 has offset 1).

The definition of A345922 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A345922.P8413798084305217508

`xor(1, A344619(2+n))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A345922

/-- `xor(1, A344619(2+n))` -/
def P8413798084305217508.Spec : Prop :=
  ∀ n, P8413798084305217508.a n = A345922 (n + 1)

theorem P8413798084305217508.correct : P8413798084305217508.Spec := by
  intro n
  simp only [A345922, Nat.add_sub_cancel]

end A345922

/-! ## A345922.P11484376056931338610

`A004442(A344619(2+n))`
-/

namespace A345922.P11484376056931338610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A344619 (2 + n)).toNat

end

end A345922.P11484376056931338610

namespace A345922

/-- `A004442(A344619(2+n))` -/
def P11484376056931338610.Spec : Prop :=
  ∀ n, P11484376056931338610.a n = A345922 (n + 1)

end A345922

/-! ## A345922.P16763966083678674704

`eq[A010059(n)+1, A085144(n)]`
-/

namespace A345922.P16763966083678674704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345922.P16763966083678674704

namespace A345922

/-- `eq[A010059(n)+1, A085144(n)]` -/
def P16763966083678674704.Spec : Prop :=
  ∀ n, (P16763966083678674704.a n : ℤ) = A345922 (n + 1)

end A345922

/-! ## A345922.P457928237945201870

`eq[2, A085144(n)+A010060(n)]`
-/

namespace A345922.P457928237945201870
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 n + A010060 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345922.P457928237945201870

namespace A345922

/-- `eq[2, A085144(n)+A010060(n)]` -/
def P457928237945201870.Spec : Prop :=
  ∀ n, (P457928237945201870.a n : ℤ) = A345922 (n + 1)

end A345922

/-! ## A345922.P1184888736401798272

`eq[3-A001285(n), A085144(n)]`
-/

namespace A345922.P1184888736401798272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A001285 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345922.P1184888736401798272

namespace A345922

/-- `eq[3-A001285(n), A085144(n)]` -/
def P1184888736401798272.Spec : Prop :=
  ∀ n, (P1184888736401798272.a n : ℤ) = A345922 (n + 1)

end A345922

/-! ## A345922.P18190075487211026084

`xor(1, eq[A000007(n), A124754(n)])`
-/

namespace A345922.P18190075487211026084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124754 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A345922.P18190075487211026084

namespace A345922

/-- `xor(1, eq[A000007(n), A124754(n)])` -/
def P18190075487211026084.Spec : Prop :=
  ∀ n, (P18190075487211026084.a n : ℤ) = A345922 (n + 1)

end A345922

/-! ## A345922.P1371316854633256859

`eq[0, A124754(4*n+2)]`
-/

namespace A345922.P1371316854633256859
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124754 (4 * n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345922.P1371316854633256859

namespace A345922

/-- `eq[0, A124754(4*n+2)]` -/
def P1371316854633256859.Spec : Prop :=
  ∀ n, (P1371316854633256859.a n : ℤ) = A345922 (n + 1)

end A345922

/-! ## A345922.P4501289194240199156

`record[gcd(n, A124754(A016825(n)))]`
-/

namespace A345922.P4501289194240199156
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A124754 (A016825 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A345922.P4501289194240199156

namespace A345922

/-- `record[gcd(n, A124754(A016825(n)))]` -/
def P4501289194240199156.Spec : Prop :=
  ∀ n, (P4501289194240199156.a n : ℤ) = A345922 (n + 1)

end A345922

/-! ## A345922.P18352226068729519730

`eq[2, A085144(n*A001285(n))]`
-/

namespace A345922.P18352226068729519730
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 ((n : ℤ) * A001285 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345922.P18352226068729519730

namespace A345922

/-- `eq[2, A085144(n*A001285(n))]` -/
def P18352226068729519730.Spec : Prop :=
  ∀ n, (P18352226068729519730.a n : ℤ) = A345922 (n + 1)

end A345922

/-! ## A345922.P8190207413109557500

`eq[A085144(2*n+1)+2, A254377(2*n+1)]`
-/

namespace A345922.P8190207413109557500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (2 * n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254377 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345922.P8190207413109557500

namespace A345922

/-- `eq[A085144(2*n+1)+2, A254377(2*n+1)]` -/
def P8190207413109557500.Spec : Prop :=
  ∀ n, (P8190207413109557500.a n : ℤ) = A345922 (n + 1)

end A345922

/-!
# A345923: Numbers k such that the k-th composition in standard order (row k of A066099) has reverse-alternating sum -2.

The programs for A345923, the canonical program `A345923.P8916570381197943319` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345923 has offset 1).

The definition of A345923 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 699 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A345923.P8916570381197943319

`eq[2, A106400(n)*A124754(n)]`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A345923

/-- `eq[2, A106400(n)*A124754(n)]` -/
def P8916570381197943319.Spec : Prop :=
  ∀ n, (P8916570381197943319.a n : ℤ) = A345923 (n + 1)

theorem P8916570381197943319.correct : P8916570381197943319.Spec := by
  intro n
  simp only [A345923, Nat.add_sub_cancel]

end A345923

/-! ## A345923.P8066411168150263658

`eq[floor(acot(n)), A124754(4*n)]`
-/

namespace A345923.P8066411168150263658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (n : ℝ)⌋

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124754 (4 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345923.P8066411168150263658

namespace A345923

/-- `eq[floor(acot(n)), A124754(4*n)]` -/
def P8066411168150263658.Spec : Prop :=
  ∀ n, (P8066411168150263658.a n : ℤ) = A345923 (n + 1)

end A345923

/-! ## A345923.P7386162595822024224

`eq[0, A124754(A008574(n))]`
-/

namespace A345923.P7386162595822024224
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124754 (A008574 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345923.P7386162595822024224

namespace A345923

/-- `eq[0, A124754(A008574(n))]` -/
def P7386162595822024224.Spec : Prop :=
  ∀ n, (P7386162595822024224.a n : ℤ) = A345923 (n + 1)

end A345923

/-! ## A345923.P4852503394173345925

`eq[A001285(n)+1, A085144(2*n+1)]`
-/

namespace A345923.P4852503394173345925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345923.P4852503394173345925

namespace A345923

/-- `eq[A001285(n)+1, A085144(2*n+1)]` -/
def P4852503394173345925.Spec : Prop :=
  ∀ n, (P4852503394173345925.a n : ℤ) = A345923 (n + 1)

end A345923

/-! ## A345923.P1374453020087415018

`eq[A010060(n)+2, A085144(2*n+1)]`
-/

namespace A345923.P1374453020087415018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345923.P1374453020087415018

namespace A345923

/-- `eq[A010060(n)+2, A085144(2*n+1)]` -/
def P1374453020087415018.Spec : Prop :=
  ∀ n, (P1374453020087415018.a n : ℤ) = A345923 (n + 1)

end A345923

/-! ## A345923.P14281897233932742921

`eq[A254377(2*n+1)+2, A085144(2*n+1)]`
-/

namespace A345923.P14281897233932742921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254377 (2 * n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345923.P14281897233932742921

namespace A345923

/-- `eq[A254377(2*n+1)+2, A085144(2*n+1)]` -/
def P14281897233932742921.Spec : Prop :=
  ∀ n, (P14281897233932742921.a n : ℤ) = A345923 (n + 1)

end A345923

/-! ## A345923.P2959243095320526098

`eq[2, A085144(A005408(n))-A010060(n)]`
-/

namespace A345923.P2959243095320526098
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (A005408 n).toNat - A010060 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345923.P2959243095320526098

namespace A345923

/-- `eq[2, A085144(A005408(n))-A010060(n)]` -/
def P2959243095320526098.Spec : Prop :=
  ∀ n, (P2959243095320526098.a n : ℤ) = A345923 (n + 1)

end A345923

/-! ## A345923.P16250489193478595196

`eq[2*A124754(A004277(n)), A124754(n)]`
-/

namespace A345923.P16250489193478595196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A124754 (A004277 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124754 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345923.P16250489193478595196

namespace A345923

/-- `eq[2*A124754(A004277(n)), A124754(n)]` -/
def P16250489193478595196.Spec : Prop :=
  ∀ n, (P16250489193478595196.a n : ℤ) = A345923 (n + 1)

end A345923

/-! ## A345923.P13478853829771109156

`eq[A001285(n), A085144(A008586(n)+1)]`
-/

namespace A345923.P13478853829771109156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (A008586 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345923.P13478853829771109156

namespace A345923

/-- `eq[A001285(n), A085144(A008586(n)+1)]` -/
def P13478853829771109156.Spec : Prop :=
  ∀ n, (P13478853829771109156.a n : ℤ) = A345923 (n + 1)

end A345923

/-! ## A345923.P2270566284543623233

`eq[A010059(n), A085144(8*n)]`
-/

namespace A345923.P2270566284543623233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (8 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345923.P2270566284543623233

namespace A345923

/-- `eq[A010059(n), A085144(8*n)]` -/
def P2270566284543623233.Spec : Prop :=
  ∀ n, (P2270566284543623233.a n : ℤ) = A345923 (n + 1)

end A345923

/-!
# A345924: Numbers k such that the k-th composition in standard order (row k of A066099) has alternating sum -2.

The programs for A345924, the canonical program `A345924.P2564784023941049811` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345924 has offset 1).

The definition of A345924 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1728 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A345924.P2564784023941049811

`eq[2, -A124754(n)]`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A345924

/-- `eq[2, -A124754(n)]` -/
def P2564784023941049811.Spec : Prop :=
  ∀ n, (P2564784023941049811.a n : ℤ) = A345924 (n + 1)

theorem P2564784023941049811.correct : P2564784023941049811.Spec := by
  intro n
  simp only [A345924, Nat.add_sub_cancel]

end A345924

/-! ## A345924.P6265334368109556272

`eq[A113679(n), A124754(n)]`
-/

namespace A345924.P6265334368109556272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113679 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124754 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345924.P6265334368109556272

namespace A345924

/-- `eq[A113679(n), A124754(n)]` -/
def P6265334368109556272.Spec : Prop :=
  ∀ n, (P6265334368109556272.a n : ℤ) = A345924 (n + 1)

end A345924

/-! ## A345924.P5304738257229684387

`eq[A124754(n)+2, A000007(n)]`
-/

namespace A345924.P5304738257229684387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124754 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345924.P5304738257229684387

namespace A345924

/-- `eq[A124754(n)+2, A000007(n)]` -/
def P5304738257229684387.Spec : Prop :=
  ∀ n, (P5304738257229684387.a n : ℤ) = A345924 (n + 1)

end A345924

/-! ## A345924.P12735270172649521136

`eq[2, A124754(n)*A260196(n)]`
-/

namespace A345924.P12735270172649521136
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124754 n * A260196 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345924.P12735270172649521136

namespace A345924

/-- `eq[2, A124754(n)*A260196(n)]` -/
def P12735270172649521136.Spec : Prop :=
  ∀ n, (P12735270172649521136.a n : ℤ) = A345924 (n + 1)

end A345924

/-! ## A345924.P13355570676117626975

`eq[A124754(n)+2, A000038(n)²]`
-/

namespace A345924.P13355570676117626975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124754 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345924.P13355570676117626975

namespace A345924

/-- `eq[A124754(n)+2, A000038(n)²]` -/
def P13355570676117626975.Spec : Prop :=
  ∀ n, (P13355570676117626975.a n : ℤ) = A345924 (n + 1)

end A345924

/-! ## A345924.P8986200238898782753

`eq[A089215(n+1)+1, A346633(n)]`
-/

namespace A345924.P8986200238898782753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089215 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346633 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345924.P8986200238898782753

namespace A345924

/-- `eq[A089215(n+1)+1, A346633(n)]` -/
def P8986200238898782753.Spec : Prop :=
  ∀ n, (P8986200238898782753.a n : ℤ) = A345924 (n + 1)

end A345924

/-! ## A345924.P15879758932069523316

`eq[A209281(n+1)+2, A346633(n)]`
-/

namespace A345924.P15879758932069523316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209281 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346633 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345924.P15879758932069523316

namespace A345924

/-- `eq[A209281(n+1)+2, A346633(n)]` -/
def P15879758932069523316.Spec : Prop :=
  ∀ n, (P15879758932069523316.a n : ℤ) = A345924 (n + 1)

end A345924

/-! ## A345924.P2376844179834597158

`eq[2, A037861(A006068(n))]`
-/

namespace A345924.P2376844179834597158
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037861 (A006068 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345924.P2376844179834597158

namespace A345924

/-- `eq[2, A037861(A006068(n))]` -/
def P2376844179834597158.Spec : Prop :=
  ∀ n, (P2376844179834597158.a n : ℤ) = A345924 (n + 1)

end A345924

/-! ## A345924.P13529173450108250018

`eq[3, A037861(A268716(n))]`
-/

namespace A345924.P13529173450108250018
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037861 (A268716 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345924.P13529173450108250018

namespace A345924

/-- `eq[3, A037861(A268716(n))]` -/
def P13529173450108250018.Spec : Prop :=
  ∀ n, (P13529173450108250018.a n : ℤ) = A345924 (n + 1)

end A345924

/-! ## A345924.P6678031866188496763

`eq[3, A085144(A001969(n+1))]`
-/

namespace A345924.P6678031866188496763
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (A001969 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345924.P6678031866188496763

namespace A345924

/-- `eq[3, A085144(A001969(n+1))]` -/
def P6678031866188496763.Spec : Prop :=
  ∀ n, (P6678031866188496763.a n : ℤ) = A345924 (n + 1)

end A345924

/-!
# A345925: Numbers k such that the k-th composition in standard order (row k of A066099) has alternating sum 2.

The programs for A345925, the canonical program `A345925.P5731966015286568086` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345925 has offset 1).

The definition of A345925 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2353 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A345925.P5731966015286568086

`eq[2, A124754(n)]`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A345925

/-- `eq[2, A124754(n)]` -/
def P5731966015286568086.Spec : Prop :=
  ∀ n, (P5731966015286568086.a n : ℤ) = A345925 (n + 1)

theorem P5731966015286568086.correct : P5731966015286568086.Spec := by
  intro n
  simp only [A345925, Nat.add_sub_cancel]

end A345925

/-! ## A345925.P6047814916302183800

`eq[2, A145037(A006068(n))]`
-/

namespace A345925.P6047814916302183800
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145037 (A006068 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345925.P6047814916302183800

namespace A345925

/-- `eq[2, A145037(A006068(n))]` -/
def P6047814916302183800.Spec : Prop :=
  ∀ n, (P6047814916302183800.a n : ℤ) = A345925 (n + 1)

end A345925

/-! ## A345925.P1804469136608378022

`eq[A346633(n)+2, A209281(n+1)]`
-/

namespace A345925.P1804469136608378022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346633 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209281 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345925.P1804469136608378022

namespace A345925

/-- `eq[A346633(n)+2, A209281(n+1)]` -/
def P1804469136608378022.Spec : Prop :=
  ∀ n, (P1804469136608378022.a n : ℤ) = A345925 (n + 1)

end A345925

/-! ## A345925.P2902607597572891024

`eq[2, A085144(A000069(n+1))]`
-/

namespace A345925.P2902607597572891024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (A000069 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345925.P2902607597572891024

namespace A345925

/-- `eq[2, A085144(A000069(n+1))]` -/
def P2902607597572891024.Spec : Prop :=
  ∀ n, (P2902607597572891024.a n : ℤ) = A345925 (n + 1)

end A345925

/-! ## A345925.P14036706178157900991

`eq[1, A037861(A268716(n))+2]`
-/

namespace A345925.P14036706178157900991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037861 (A268716 n).toNat + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345925.P14036706178157900991

namespace A345925

/-- `eq[1, A037861(A268716(n))+2]` -/
def P14036706178157900991.Spec : Prop :=
  ∀ n, (P14036706178157900991.a n : ℤ) = A345925 (n + 1)

end A345925

/-! ## A345925.P3808488206253563140

`eq[2, A085144(eq[1, A010060(n)])]`
-/

namespace A345925.P3808488206253563140
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (SequenceMachineLib.nth (fun j => (f3 j : ℤ) = f4 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345925.P3808488206253563140

namespace A345925

/-- `eq[2, A085144(eq[1, A010060(n)])]` -/
def P3808488206253563140.Spec : Prop :=
  ∀ n, (P3808488206253563140.a n : ℤ) = A345925 (n + 1)

end A345925

/-! ## A345925.P9502779627838316632

`eq[2, A085144(eq[2, A001285(n)])]`
-/

namespace A345925.P9502779627838316632
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (SequenceMachineLib.nth (fun j => (f3 j : ℤ) = f4 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345925.P9502779627838316632

namespace A345925

/-- `eq[2, A085144(eq[2, A001285(n)])]` -/
def P9502779627838316632.Spec : Prop :=
  ∀ n, (P9502779627838316632.a n : ℤ) = A345925 (n + 1)

end A345925

/-! ## A345925.P381660549518233064

`eq[1, A085144(A001969(n+1))+2]`
-/

namespace A345925.P381660549518233064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (A001969 (n + 1)).toNat + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345925.P381660549518233064

namespace A345925

/-- `eq[1, A085144(A001969(n+1))+2]` -/
def P381660549518233064.Spec : Prop :=
  ∀ n, (P381660549518233064.a n : ℤ) = A345925 (n + 1)

end A345925

/-! ## A345925.P9867433281168946643

`eq[2, A085144(A010059(n)+2*n)]`
-/

namespace A345925.P9867433281168946643
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (A010059 n + (2 * n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345925.P9867433281168946643

namespace A345925

/-- `eq[2, A085144(A010059(n)+2*n)]` -/
def P9867433281168946643.Spec : Prop :=
  ∀ n, (P9867433281168946643.a n : ℤ) = A345925 (n + 1)

end A345925

/-! ## A345925.P17474747357813517402

`eq[2, A037861(2*A038558(n))]`
-/

namespace A345925.P17474747357813517402
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037861 (2 * A038558 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345925.P17474747357813517402

namespace A345925

/-- `eq[2, A037861(2*A038558(n))]` -/
def P17474747357813517402.Spec : Prop :=
  ∀ n, (P17474747357813517402.a n : ℤ) = A345925 (n + 1)

end A345925

/-!
# A345926: Number of distinct possible alternating sums of permutations of the multiset of prime indices of n.

The programs for A345926, there is no canonical definition to state claims against.
-/

/-! ## A345926.P15941427728301858362

`A237591(A343943((n+1)²))`
-/

namespace A345926.P15941427728301858362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237591 (A343943 ((n + 1) ^ 2)).toNat

end

end A345926.P15941427728301858362

/-!
# A345927: Alternating sum of the binary expansion of n (row n of A030190). Replace 2^k with (-1)^(A070939(n)-k) in the binary expansion of n (compare to the definition of A065359).

The programs for A345927, the canonical program `A345927.P11668894418822586614` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345927 has offset 0).

The definition of A345927 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A065359, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A345927.P11668894418822586614

`(-1)^(A070939(n)-1)*A065359(n)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A345927

/-- `(-1)^(A070939(n)-1)*A065359(n)` -/
def P11668894418822586614.Spec : Prop :=
  ∀ n, P11668894418822586614.a n = (A345927 n : ℚ)

end A345927

/-! ## A345927.P15568707786924153860

`A065359(A030101(n))`
-/

namespace A345927.P15568707786924153860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065359 (A030101 n).toNat

end

end A345927.P15568707786924153860

namespace A345927

/-- `A065359(A030101(n))` -/
def P15568707786924153860.Spec : Prop :=
  ∀ n, P15568707786924153860.a n = A345927 n

end A345927

/-! ## A345927.P5278050131055364652

`-(A065359(n)/A065359(2^ceil(log2(n+1))))`
-/

namespace A345927.P5278050131055364652
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((A065359 n : ℚ) / (A065359 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌈Real.logb 2 (n + 1 : ℝ)⌉ : ℤ))).toNat : ℚ))

end

end A345927.P5278050131055364652

namespace A345927

/-- `-(A065359(n)/A065359(2^ceil(log2(n+1))))` -/
def P5278050131055364652.Spec : Prop :=
  ∀ n, P5278050131055364652.a n = (A345927 n : ℚ)

end A345927

/-! ## A345927.P5781811240634665013

`A065359(A053644(n))*A065359(n)`
-/

namespace A345927.P5781811240634665013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065359 (A053644 n).toNat * A065359 n

end

end A345927.P5781811240634665013

namespace A345927

/-- `A065359(A053644(n))*A065359(n)` -/
def P5781811240634665013.Spec : Prop :=
  ∀ n, P5781811240634665013.a n = A345927 n

end A345927

/-! ## A345927.P11959776376863969460

`A401409(A378299(n))`
-/

namespace A345927.P11959776376863969460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401409 (A378299 n).toNat

end

end A345927.P11959776376863969460

namespace A345927

/-- `A401409(A378299(n))` -/
def P11959776376863969460.Spec : Prop :=
  ∀ n, P11959776376863969460.a n = A345927 n

end A345927

/-! ## A345927.P9184087062675986620

`A131851(A030101(A000695(n)))`
-/

namespace A345927.P9184087062675986620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131851 (A030101 (A000695 n).toNat).toNat

end

end A345927.P9184087062675986620

namespace A345927

/-- `A131851(A030101(A000695(n)))` -/
def P9184087062675986620.Spec : Prop :=
  ∀ n, P9184087062675986620.a n = A345927 n

end A345927

/-! ## A345927.P17438692238240088982

`A195017(A110765(n))`
-/

namespace A345927.P17438692238240088982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195017 (A110765 n).toNat

end

end A345927.P17438692238240088982

namespace A345927

/-- `A195017(A110765(n))` -/
def P17438692238240088982.Spec : Prop :=
  ∀ n, P17438692238240088982.a n = A345927 n

end A345927

/-!
# A345930: a(n) = A344756(A276086(n)).

The programs for A345930, the canonical program `A345930.P2374197204490005909` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345930 has offset 1).

The definition of A345930 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A345930.P11954797019686071225

`A327860(n+1)/A346469(n+1)`
-/

namespace A345930.P11954797019686071225
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A327860 (n + 1) : ℚ) / (A346469 (n + 1) : ℚ)

end

end A345930.P11954797019686071225

namespace A345930

/-- `A327860(n+1)/A346469(n+1)` -/
def P11954797019686071225.Spec : Prop :=
  ∀ n, P11954797019686071225.a n = (A345930 (n + 1) : ℚ)

end A345930

/-! ## A345930.P11142328128075043462

`A327860(n+1)/gcd(A327860(n+1), A329029(n+1))`
-/

namespace A345930.P11142328128075043462
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A327860 (n + 1) : ℚ) / (Int.gcd (A327860 (n + 1)) (A329029 (n + 1)) : ℚ)

end

end A345930.P11142328128075043462

namespace A345930

/-- `A327860(n+1)/gcd(A327860(n+1), A329029(n+1))` -/
def P11142328128075043462.Spec : Prop :=
  ∀ n, P11142328128075043462.a n = (A345930 (n + 1) : ℚ)

end A345930

/-! ## A345930.P2374197204490005909

`A344756(A276086(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A345930

/-- `A344756(A276086(n+1))` -/
def P2374197204490005909.Spec : Prop :=
  ∀ n, P2374197204490005909.a n = A345930 (n + 1)

theorem P2374197204490005909.correct : P2374197204490005909.Spec := by
  intro n
  simp only [A345930, Nat.add_sub_cancel]

end A345930

/-! ## A345930.P12244462137002771073

`A327860(n+1)/A340070(A276086(n+1))`
-/

namespace A345930.P12244462137002771073
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A327860 (n + 1) : ℚ) / (A340070 (A276086 (n + 1)).toNat : ℚ)

end

end A345930.P12244462137002771073

namespace A345930

/-- `A327860(n+1)/A340070(A276086(n+1))` -/
def P12244462137002771073.Spec : Prop :=
  ∀ n, P12244462137002771073.a n = (A345930 (n + 1) : ℚ)

end A345930

/-! ## A345930.P16306601429255469351

`A003415(A276086(n+1))/A346469(n+1)`
-/

namespace A345930.P16306601429255469351
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003415 (A276086 (n + 1)).toNat : ℚ) / (A346469 (n + 1) : ℚ)

end

end A345930.P16306601429255469351

namespace A345930

/-- `A003415(A276086(n+1))/A346469(n+1)` -/
def P16306601429255469351.Spec : Prop :=
  ∀ n, P16306601429255469351.a n = (A345930 (n + 1) : ℚ)

end A345930

/-!
# A345931: a(n) = gcd(n, A002034(n)), where A002034(n) gives the smallest positive integer k such that n divides k!.

The programs for A345931, there is no canonical definition to state claims against.
-/

/-! ## A345931.P17431994501249768998

`(n+1)/A345933(n+1)`
-/

namespace A345931.P17431994501249768998
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A345933 (n + 1) : ℚ)

end

end A345931.P17431994501249768998

/-! ## A345931.P4931393582440994572

`gcd(n+1, A002034(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A345931.P4931393582440994572
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A002034 (n + 1))

end

end A345931.P4931393582440994572

/-! ## A345931.P832170917191919430

`gcd(n+1, A072480(n+1))`
-/

namespace A345931.P832170917191919430
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A072480 (n + 1))

end

end A345931.P832170917191919430

/-! ## A345931.P11159594171980712029

`A002034(n+1)/A345932(n+1)`
-/

namespace A345931.P11159594171980712029
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002034 (n + 1) : ℚ) / (A345932 (n + 1) : ℚ)

end

end A345931.P11159594171980712029

/-! ## A345931.P15312753943086901508

`gcd(A002034(n+1), A005915(n))`
-/

namespace A345931.P15312753943086901508
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002034 (n + 1)) (A005915 n)

end

end A345931.P15312753943086901508

/-! ## A345931.P2642133351939370257

`gcd(A000027(n+1), A061243(n+1))`
-/

namespace A345931.P2642133351939370257
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000027 (n + 1)) (A061243 (n + 1))

end

end A345931.P2642133351939370257

/-! ## A345931.P4580024968131439812

`(A034699(n+1)-A057110(n+1))/A345932(n+1)`
-/

namespace A345931.P4580024968131439812
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034699 (n + 1) - A057110 (n + 1) : ℚ) / (A345932 (n + 1) : ℚ)

end

end A345931.P4580024968131439812

/-! ## A345931.P2866684243340983268

`gcd(A064760(n+1), A377073(n+1))`
-/

namespace A345931.P2866684243340983268
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A064760 (n + 1)) (A377073 (n + 1))

end

end A345931.P2866684243340983268

/-! ## A345931.P10338049552777069573

`gcd(A064760(n+1), A067911(n+1))`
-/

namespace A345931.P10338049552777069573
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A064760 (n + 1)) (A067911 (n + 1))

end

end A345931.P10338049552777069573

/-! ## A345931.P13713095114470019623

`gcd(A051696(n+1), A064760(n+1))`
-/

namespace A345931.P13713095114470019623
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A051696 (n + 1)) (A064760 (n + 1))

end

end A345931.P13713095114470019623

/-! ## A345931.P14467331601433932262

`gcd(A061243(n+1)+A224327(n+1)², A224327(n+1))`
-/

namespace A345931.P14467331601433932262
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A061243 (n + 1) + A224327 (n + 1) ^ 2) (A224327 (n + 1))

end

end A345931.P14467331601433932262

/-!
# A345932: a(n) = A002034(n) / gcd(n, A002034(n)), where A002034(n) gives the smallest positive integer k such that n divides k!.

The programs for A345932, there is no canonical definition to state claims against.
-/

/-! ## A345932.P3020696052792791549

`A002034(n+1)/A345931(n+1)`
-/

namespace A345932.P3020696052792791549
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002034 (n + 1) : ℚ) / (A345931 (n + 1) : ℚ)

end

end A345932.P3020696052792791549

/-! ## A345932.P6801029697729056955

`A002034(n+1)/gcd(n+1, A002034(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A345932.P6801029697729056955
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002034 (n + 1) : ℚ) / (Int.gcd (n + 1 : ℤ) (A002034 (n + 1)) : ℚ)

end

end A345932.P6801029697729056955

/-! ## A345932.P16960695330992140633

`lcm(A002034(n+1), n+1)/(n+1)`
-/

namespace A345932.P16960695330992140633
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A002034 (n + 1)) (n + 1 : ℤ) : ℚ) / (n + 1 : ℚ)

end

end A345932.P16960695330992140633

/-! ## A345932.P16481679788564686027

`(A122416(n+1)-1)/A345931(n+1)`
-/

namespace A345932.P16481679788564686027
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122416 (n + 1) - 1 : ℚ) / (A345931 (n + 1) : ℚ)

end

end A345932.P16481679788564686027

/-! ## A345932.P8820451736668503297

`∑[A029717(C(2, n)+n)]/A345931(n+1)`
-/

namespace A345932.P8820451736668503297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029717 (Nat.choose 2 n + n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A345931 (n + 1) : ℚ)

end

end A345932.P8820451736668503297

/-! ## A345932.P17755607604248975203

`(A061243(n+1)-(n+1))/A345931(n+1)`
-/

namespace A345932.P17755607604248975203
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061243 (n + 1) - (n + 1 : ℤ) : ℚ) / (A345931 (n + 1) : ℚ)

end

end A345932.P17755607604248975203

/-! ## A345932.P1943016343698188217

`(A064760(n+1)+A000007(n))/A345931(n+1)`
-/

namespace A345932.P1943016343698188217
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064760 (n + 1) + A000007 n : ℚ) / (A345931 (n + 1) : ℚ)

end

end A345932.P1943016343698188217

/-! ## A345932.P9208027775258168529

`(A034699(n+1)-A057110(n+1))/A345931(n+1)`
-/

namespace A345932.P9208027775258168529
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034699 (n + 1) - A057110 (n + 1) : ℚ) / (A345931 (n + 1) : ℚ)

end

end A345932.P9208027775258168529

/-! ## A345932.P11158926224924899875

`(Δ[A029716(n+1)]-A029717(n+1))/A345931(n+1)`
-/

namespace A345932.P11158926224924899875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029716 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n - A029717 (n + 1) : ℚ) / (A345931 (n + 1) : ℚ)

end

end A345932.P11158926224924899875

/-! ## A345932.P3075758421196863349

`gcd(A002034(n+1), A038610(n+1))`
-/

namespace A345932.P3075758421196863349
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002034 (n + 1)) (A038610 (n + 1))

end

end A345932.P3075758421196863349

/-! ## A345932.P8548777937085666789

`gcd(A064760(n+1), A069220(n+1))`
-/

namespace A345932.P8548777937085666789
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A064760 (n + 1)) (A069220 (n + 1))

end

end A345932.P8548777937085666789

/-! ## A345932.P17133631134685147903

`A055231(lcm(A002034(n+1), A053143(n+1)))`
-/

namespace A345932.P17133631134685147903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055231 (Int.lcm (A002034 (n + 1)) (A053143 (n + 1)))

end

end A345932.P17133631134685147903

/-! ## A345932.P10550590030837473110

`gcd(A002034(n+1), A122852(n))`
-/

namespace A345932.P10550590030837473110
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002034 (n + 1)) (A122852 n)

end

end A345932.P10550590030837473110

/-!
# A345933: a(n) = n / gcd(n, A002034(n)), where A002034(n) gives the smallest positive integer k such that n divides k!.

The programs for A345933, there is no canonical definition to state claims against.
-/

/-! ## A345933.P15937604779129775223

`(n+1)/A345931(n+1)`
-/

namespace A345933.P15937604779129775223
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A345931 (n + 1) : ℚ)

end

end A345933.P15937604779129775223

/-! ## A345933.P15462201834557391095

`(n+1)/gcd(n+1, A002034(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A345933.P15462201834557391095
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.gcd (n + 1 : ℤ) (A002034 (n + 1)) : ℚ)

end

end A345933.P15462201834557391095

/-! ## A345933.P10203209191907631299

`(n+1)/gcd(A002034(n+1), A005915(n))`
-/

namespace A345933.P10203209191907631299
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.gcd (A002034 (n + 1)) (A005915 n) : ℚ)

end

end A345933.P10203209191907631299

/-! ## A345933.P5124051463203659494

`(n+1)/A002034(n+1)*A345932(n+1)`
-/

namespace A345933.P5124051463203659494
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A002034 (n + 1) : ℚ) * (A345932 (n + 1) : ℚ)

end

end A345933.P5124051463203659494

/-! ## A345933.P1822020450512841326

`lcm(n+1, A061243(n+1))/A061243(n+1)`
-/

namespace A345933.P1822020450512841326
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (n + 1 : ℤ) (A061243 (n + 1)) : ℚ) / (A061243 (n + 1) : ℚ)

end

end A345933.P1822020450512841326

/-! ## A345933.P14368931111707413461

`A000027(n+1)/gcd(A000027(n+1), A061243(n+1))`
-/

namespace A345933.P14368931111707413461
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000027 (n + 1) : ℚ) / (Int.gcd (A000027 (n + 1)) (A061243 (n + 1)) : ℚ)

end

end A345933.P14368931111707413461

/-! ## A345933.P3152042383606753917

`A126988(A345931(n+1)+A000217(n))`
-/

namespace A345933.P3152042383606753917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126988 (A345931 (n + 1) + A000217 n).toNat

end

end A345933.P3152042383606753917

/-!
# A345934: Ordinal transform of Kempner numbers, A002034.

The programs for A345934, there is no canonical definition to state claims against.
-/

/-! ## A345934.P15158271982132045632

`gcd(A060775(n+1), A174431(A174438(n+1)))`
-/

namespace A345934.P15158271982132045632
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A060775 (n + 1)) (A174431 ((A174438 (n + 1)).toNat + 1753))

end

end A345934.P15158271982132045632

/-! ## A345934.P12851497180851038702

`gcd(A058348(n+4), A060775(n+1))`
-/

namespace A345934.P12851497180851038702
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A058348 (n + 4)) (A060775 (n + 1))

end

end A345934.P12851497180851038702

/-! ## A345934.P13690888742892442136

`gcd(A060775(n+1), A290870(A102480(n)))`
-/

namespace A345934.P13690888742892442136
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A060775 (n + 1)) (A290870 (A102480 n).toNat)

end

end A345934.P13690888742892442136

/-! ## A345934.P17937317276244425728

`A060775(n+1)^A262124(A295028(n+1))`
-/

namespace A345934.P17937317276244425728
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060775 (n + 1) : ℚ) ^ (A262124 (A295028 (n + 1)).toNat : ℤ)

end

end A345934.P17937317276244425728

/-! ## A345934.P14661724314578267819

`gcd(A060775(n+1), A382638(n+1))`
-/

namespace A345934.P14661724314578267819
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A060775 (n + 1)) (A382638 (n + 1))

end

end A345934.P14661724314578267819

/-!
# A345935: Number of divisors d of n for which A002034(d) = A002034(n), where A002034(n) is the smallest positive integer k such that n divides k!.

The programs for A345935, there is no canonical definition to state claims against.
-/

/-! ## A345935.P16474974839181909908

`A000005(n+1)-A345936(n+1)`
-/

namespace A345935.P16474974839181909908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) - A345936 (n + 1)

end

end A345935.P16474974839181909908

/-! ## A345935.P15490384779372001630

`Δ[A006218(n)]-A345936(n+1)`
-/

namespace A345935.P15490384779372001630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A345936 (n + 1)

end

end A345935.P15490384779372001630

/-! ## A345935.P7164911593495904894

`Δ[A054519(n)]-A345936(n+1)`
-/

namespace A345935.P7164911593495904894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A345936 (n + 1)

end

end A345935.P7164911593495904894

/-! ## A345935.P7912573529193895884

`A008619(A114003(n+1))-A345936(n+1)`
-/

namespace A345935.P7912573529193895884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A114003 (n + 1)).toNat - A345936 (n + 1)

end

end A345935.P7912573529193895884

/-! ## A345935.P13765458837171522048

`A344589(n+1)+A344590(n+1)-A345936(n+1)`
-/

namespace A345935.P13765458837171522048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344589 (n + 1) + (A344590 (n + 1) - A345936 (n + 1))

end

end A345935.P13765458837171522048

/-! ## A345935.P7163271405189865751

`A354991(n+1)+A354992(n+1)-A345936(n+1)`
-/

namespace A345935.P7163271405189865751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354991 (n + 1) + (A354992 (n + 1) - A345936 (n + 1))

end

end A345935.P7163271405189865751

/-! ## A345935.P17533801392165443726

`A001227(n+1)*A001511(n+1)-A345936(n+1)`
-/

namespace A345935.P17533801392165443726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (n + 1) * A001511 (n + 1) - A345936 (n + 1)

end

end A345935.P17533801392165443726

/-! ## A345935.P10144233674345714933

`∑{#}[n, floor((n+1)/(#+1))-floor(n/(#+1))]-A345936(n+1)`
-/

namespace A345935.P10144233674345714933
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (⌊(n + 1 : ℚ) / (k + 1 : ℚ)⌋ - ⌊(n : ℚ) / (k + 1 : ℚ)⌋) - A345936 (n + 1)

end

end A345935.P10144233674345714933

/-! ## A345935.P10741488699552220792

`A345936((n+1)*A000040(n+1))-A345936(n+1)`
-/

namespace A345935.P10741488699552220792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345936 ((n + 1 : ℤ) * A000040 (n + 1)).toNat - A345936 (n + 1)

end

end A345935.P10741488699552220792

/-! ## A345935.P2263145892835661280

`∑{d}[A346089(n+1), A005420(A005420(#+2)+2)%2]`
-/

namespace A345935.P2263145892835661280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346089 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, Int.tmod (A005420 (A005420 (d + 2) + 2).toNat) 2

end

end A345935.P2263145892835661280

/-!
# A345936: Number of divisors d of n for which A002034(d) < A002034(n), where A002034(n) is the smallest positive integer k such that n divides k!.

The programs for A345936, there is no canonical definition to state claims against.
-/

/-! ## A345936.P15897861855581906997

`A000005(n+1)-A345935(n+1)`
-/

namespace A345936.P15897861855581906997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) - A345935 (n + 1)

end

end A345936.P15897861855581906997

/-! ## A345936.P610064634492615746

`Δ[A006218(n)]-A345935(n+1)`
-/

namespace A345936.P610064634492615746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A345935 (n + 1)

end

end A345936.P610064634492615746

/-! ## A345936.P7177245984138012614

`Δ[A054519(n)]-A345935(n+1)`
-/

namespace A345936.P7177245984138012614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A345935 (n + 1)

end

end A345936.P7177245984138012614

/-! ## A345936.P13913015851549657401

`sqrt(A035116(n+1))-A345935(n+1)`
-/

namespace A345936.P13913015851549657401
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A035116 (n + 1) : ℝ) - (A345935 (n + 1) : ℝ)

end

end A345936.P13913015851549657401

/-! ## A345936.P15379143290719057231

`A062011(n+1)/2-A345935(n+1)`
-/

namespace A345936.P15379143290719057231
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062011 (n + 1) : ℚ) / 2 - (A345935 (n + 1) : ℚ)

end

end A345936.P15379143290719057231

/-! ## A345936.P4090423371881178353

`A110654(A062011(n+1))-A345935(n+1)`
-/

namespace A345936.P4090423371881178353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A062011 (n + 1)).toNat - A345935 (n + 1)

end

end A345936.P4090423371881178353

/-! ## A345936.P1680855362917017655

`A344589(n+1)+A344590(n+1)-A345935(n+1)`
-/

namespace A345936.P1680855362917017655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344589 (n + 1) + (A344590 (n + 1) - A345935 (n + 1))

end

end A345936.P1680855362917017655

/-! ## A345936.P2495285084247989980

`A354991(n+1)+A354992(n+1)-A345935(n+1)`
-/

namespace A345936.P2495285084247989980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354991 (n + 1) + (A354992 (n + 1) - A345935 (n + 1))

end

end A345936.P2495285084247989980

/-! ## A345936.P13977750091242205462

`A001227(n+1)*A001511(n+1)-A345935(n+1)`
-/

namespace A345936.P13977750091242205462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (n + 1) * A001511 (n + 1) - A345935 (n + 1)

end

end A345936.P13977750091242205462

/-! ## A345936.P1168396262243133339

`A114896(A000217(n))-A345935(n+1)`
-/

namespace A345936.P1168396262243133339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114896 (A000217 n).toNat - A345935 (n + 1)

end

end A345936.P1168396262243133339

/-! ## A345936.P14535676505634334516

`A345935(A033286(n+1))-A345935(n+1)`
-/

namespace A345936.P14535676505634334516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345935 (A033286 (n + 1)).toNat - A345935 (n + 1)

end

end A345936.P14535676505634334516

/-!
# A345937: a(n) = gcd(n-1, uphi(n)), where uphi is unitary totient (or unitary phi) function, A047994.

The programs for A345937, the canonical program `A345937.P12534204901955045802` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345937 has offset 1).

The definition of A345937 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A345937.P12534204901955045802

`gcd(n, A047994(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A345937

/-- `gcd(n, A047994(n+1))` -/
def P12534204901955045802.Spec : Prop :=
  ∀ n, (P12534204901955045802.a n : ℤ) = A345937 (n + 1)

theorem P12534204901955045802.correct : P12534204901955045802.Spec := by
  intro n
  simp only [A345937, Nat.add_sub_cancel]

end A345937

/-! ## A345937.P13812385097625473852

`A047994(n+1)/A345938(n+1)`
-/

namespace A345937.P13812385097625473852
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047994 (n + 1) : ℚ) / (A345938 (n + 1) : ℚ)

end

end A345937.P13812385097625473852

namespace A345937

/-- `A047994(n+1)/A345938(n+1)` -/
def P13812385097625473852.Spec : Prop :=
  ∀ n, P13812385097625473852.a n = (A345937 (n + 1) : ℚ)

end A345937

/-! ## A345937.P10251431589938213653

`gcd(1-A323410(n+1), n%(n+1))`
-/

namespace A345937.P10251431589938213653
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 - A323410 (n + 1)) ((n % (n + 1) : ℕ) : ℤ)

end

end A345937.P10251431589938213653

namespace A345937

/-- `gcd(1-A323410(n+1), n%(n+1))` -/
def P10251431589938213653.Spec : Prop :=
  ∀ n, (P10251431589938213653.a n : ℤ) = A345937 (n + 1)

end A345937

/-! ## A345937.P17406330344799757150

`(1-A323410(n+1)+n)/A345938(n+1)`
-/

namespace A345937.P17406330344799757150
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 - A323410 (n + 1) + (n : ℤ) : ℚ) / (A345938 (n + 1) : ℚ)

end

end A345937.P17406330344799757150

namespace A345937

/-- `(1-A323410(n+1)+n)/A345938(n+1)` -/
def P17406330344799757150.Spec : Prop :=
  ∀ n, P17406330344799757150.a n = (A345937 (n + 1) : ℚ)

end A345937

/-! ## A345937.P13793102371644869275

`∏{p}[1+n, #-1]*A000203((n+1)/∏{p}[n+1, #])/A345938(n+1)`
-/

namespace A345937.P13793102371644869275
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∏ p ∈ Nat.primeFactors (f1 n), ((p : ℤ) - 1)) * A000203 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ))).toNat : ℤ) : ℚ) / (A345938 (n + 1) : ℚ)

end

end A345937.P13793102371644869275

namespace A345937

/-- `∏{p}[1+n, #-1]*A000203((n+1)/∏{p}[n+1, #])/A345938(n+1)` -/
def P13793102371644869275.Spec : Prop :=
  ∀ n, P13793102371644869275.a n = (A345937 (n + 1) : ℚ)

end A345937

/-! ## A345937.P13950928125499029528

`A008458(n)/A008458(A345939(n+1))`
-/

namespace A345937.P13950928125499029528
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008458 n : ℚ) / (A008458 (A345939 (n + 1)).toNat : ℚ)

end

end A345937.P13950928125499029528

namespace A345937

/-- `A008458(n)/A008458(A345939(n+1))` -/
def P13950928125499029528.Spec : Prop :=
  ∀ n, P13950928125499029528.a n = (A345937 (n + 1) : ℚ)

end A345937

/-! ## A345937.P3860392408615803123

`A008486(n)/A008486(A345939(n+1))`
-/

namespace A345937.P3860392408615803123
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008486 n : ℚ) / (A008486 (A345939 (n + 1)).toNat : ℚ)

end

end A345937.P3860392408615803123

namespace A345937

/-- `A008486(n)/A008486(A345939(n+1))` -/
def P3860392408615803123.Spec : Prop :=
  ∀ n, P3860392408615803123.a n = (A345937 (n + 1) : ℚ)

end A345937

/-! ## A345937.P5134899151738099857

`A008574(n)/A008574(A345939(n+1))`
-/

namespace A345937.P5134899151738099857
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008574 n : ℚ) / (A008574 (A345939 (n + 1)).toNat : ℚ)

end

end A345937.P5134899151738099857

namespace A345937

/-- `A008574(n)/A008574(A345939(n+1))` -/
def P5134899151738099857.Spec : Prop :=
  ∀ n, P5134899151738099857.a n = (A345937 (n + 1) : ℚ)

end A345937

/-! ## A345937.P16103129177926407218

`lcm(A319676(n+1), A345938(n+1))/A345938(n+1)`
-/

namespace A345937.P16103129177926407218
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A319676 (n + 1)) (A345938 (n + 1)) : ℚ) / (A345938 (n + 1) : ℚ)

end

end A345937.P16103129177926407218

namespace A345937

/-- `lcm(A319676(n+1), A345938(n+1))/A345938(n+1)` -/
def P16103129177926407218.Spec : Prop :=
  ∀ n, P16103129177926407218.a n = (A345937 (n + 1) : ℚ)

end A345937

/-! ## A345937.P14213590258746417565

`gcd(A026741(2*n), A344875(A026741(n+1)))`
-/

namespace A345937.P14213590258746417565
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A026741 (2 * n)) (A344875 (A026741 (n + 1)).toNat)

end

end A345937.P14213590258746417565

namespace A345937

/-- `gcd(A026741(2*n), A344875(A026741(n+1)))` -/
def P14213590258746417565.Spec : Prop :=
  ∀ n, (P14213590258746417565.a n : ℤ) = A345937 (n + 1)

end A345937

/-! ## A345937.P1062260095588934769

`gcd(A065033(2*n), A319676(n+1))`
-/

namespace A345937.P1062260095588934769
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A065033 (2 * n)) (A319676 (n + 1))

end

end A345937.P1062260095588934769

namespace A345937

/-- `gcd(A065033(2*n), A319676(n+1))` -/
def P1062260095588934769.Spec : Prop :=
  ∀ n, (P1062260095588934769.a n : ℤ) = A345937 (n + 1)

end A345937

/-! ## A345937.P2627950635029722045

`gcd(A001057(2*n), A385195(n+1))`
-/

namespace A345937.P2627950635029722045
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001057 (2 * n)) (A385195 (n + 1))

end

end A345937.P2627950635029722045

namespace A345937

/-- `gcd(A001057(2*n), A385195(n+1))` -/
def P2627950635029722045.Spec : Prop :=
  ∀ n, (P2627950635029722045.a n : ℤ) = A345937 (n + 1)

end A345937

/-! ## A345937.P4242973119411544342

`A047994(n+1)/A164306(A161680(n)+A047994(n+1))`
-/

namespace A345937.P4242973119411544342
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047994 (n + 1) : ℚ) / (A164306 (A161680 n + A047994 (n + 1)).toNat : ℚ)

end

end A345937.P4242973119411544342

namespace A345937

/-- `A047994(n+1)/A164306(A161680(n)+A047994(n+1))` -/
def P4242973119411544342.Spec : Prop :=
  ∀ n, P4242973119411544342.a n = (A345937 (n + 1) : ℚ)

end A345937

/-! ## A345937.P15374831942037144500

`A109004(A047994(n+1)+∑[n])`
-/

namespace A345937.P15374831942037144500
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109004 (A047994 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A345937.P15374831942037144500

namespace A345937

/-- `A109004(A047994(n+1)+∑[n])` -/
def P15374831942037144500.Spec : Prop :=
  ∀ n, P15374831942037144500.a n = A345937 (n + 1)

end A345937

/-!
# A345938: a(n) = uphi(n) / gcd(n-1, uphi(n)), where uphi is unitary totient (or unitary phi) function, A047994.

The programs for A345938, the canonical program `A345938.P13711634937950283158` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345938 has offset 1).

The definition of A345938 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A345938.P13711634937950283158

`A047994(n+1)/A345937(n+1)`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A345938

/-- `A047994(n+1)/A345937(n+1)` -/
def P13711634937950283158.Spec : Prop :=
  ∀ n, P13711634937950283158.a n = (A345938 (n + 1) : ℚ)

end A345938

/-! ## A345938.P11248883035510974364

`A047994(n+1)/gcd(n, A047994(n+1))`
-/

namespace A345938.P11248883035510974364
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047994 (n + 1) : ℚ) / (Int.gcd (n : ℤ) (A047994 (n + 1)) : ℚ)

end

end A345938.P11248883035510974364

namespace A345938

/-- `A047994(n+1)/gcd(n, A047994(n+1))` -/
def P11248883035510974364.Spec : Prop :=
  ∀ n, P11248883035510974364.a n = (A345938 (n + 1) : ℚ)

end A345938

/-! ## A345938.P10509244726106426806

`floor(lcm(n, A047994(n+1))/(n+1))+1`
-/

namespace A345938.P10509244726106426806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Int.lcm (n : ℤ) (A047994 (n + 1)) : ℚ) / (n + 1 : ℚ)⌋ + 1

end

end A345938.P10509244726106426806

namespace A345938

/-- `floor(lcm(n, A047994(n+1))/(n+1))+1` -/
def P10509244726106426806.Spec : Prop :=
  ∀ n, P10509244726106426806.a n = A345938 (n + 1)

end A345938

/-! ## A345938.P13073818097153835888

`(1-A323410(n+1)+n)/A345937(n+1)`
-/

namespace A345938.P13073818097153835888
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 - A323410 (n + 1) + (n : ℤ) : ℚ) / (A345937 (n + 1) : ℚ)

end

end A345938.P13073818097153835888

namespace A345938

/-- `(1-A323410(n+1)+n)/A345937(n+1)` -/
def P13073818097153835888.Spec : Prop :=
  ∀ n, P13073818097153835888.a n = (A345938 (n + 1) : ℚ)

end A345938

/-! ## A345938.P5612093259420473678

`∏{p}[1+n, #-1]*A000203((n+1)/∏{p}[n+1, #])/A345937(n+1)`
-/

namespace A345938.P5612093259420473678
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∏ p ∈ Nat.primeFactors (f1 n), ((p : ℤ) - 1)) * A000203 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ))).toNat : ℤ) : ℚ) / (A345937 (n + 1) : ℚ)

end

end A345938.P5612093259420473678

namespace A345938

/-- `∏{p}[1+n, #-1]*A000203((n+1)/∏{p}[n+1, #])/A345937(n+1)` -/
def P5612093259420473678.Spec : Prop :=
  ∀ n, P5612093259420473678.a n = (A345938 (n + 1) : ℚ)

end A345938

/-! ## A345938.P5817871361868628040

`A344875(A026741(n+1))/A345937(n+1)`
-/

namespace A345938.P5817871361868628040
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344875 (A026741 (n + 1)).toNat : ℚ) / (A345937 (n + 1) : ℚ)

end

end A345938.P5817871361868628040

namespace A345938

/-- `A344875(A026741(n+1))/A345937(n+1)` -/
def P5817871361868628040.Spec : Prop :=
  ∀ n, P5817871361868628040.a n = (A345938 (n + 1) : ℚ)

end A345938

/-! ## A345938.P11534668819380695399

`(A344874(n+1)+A011772(n+1))/A345937(n+1)`
-/

namespace A345938.P11534668819380695399
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344874 (n + 1) + A011772 (n + 1) : ℚ) / (A345937 (n + 1) : ℚ)

end

end A345938.P11534668819380695399

namespace A345938

/-- `(A344874(n+1)+A011772(n+1))/A345937(n+1)` -/
def P11534668819380695399.Spec : Prop :=
  ∀ n, P11534668819380695399.a n = (A345938 (n + 1) : ℚ)

end A345938

/-! ## A345938.P16491822413022684850

`(A346607(n+1)+A344005(n+1))/A345937(n+1)`
-/

namespace A345938.P16491822413022684850
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A346607 (n + 1) + A344005 (n + 1) : ℚ) / (A345937 (n + 1) : ℚ)

end

end A345938.P16491822413022684850

namespace A345938

/-- `(A346607(n+1)+A344005(n+1))/A345937(n+1)` -/
def P16491822413022684850.Spec : Prop :=
  ∀ n, P16491822413022684850.a n = (A345938 (n + 1) : ℚ)

end A345938

/-! ## A345938.P16555814505086625174

`(A323408(n+1)-A323407(n+1))/A345937(n+1)`
-/

namespace A345938.P16555814505086625174
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A323408 (n + 1) - A323407 (n + 1) : ℚ) / (A345937 (n + 1) : ℚ)

end

end A345938.P16555814505086625174

namespace A345938

/-- `(A323408(n+1)-A323407(n+1))/A345937(n+1)` -/
def P16555814505086625174.Spec : Prop :=
  ∀ n, P16555814505086625174.a n = (A345938 (n + 1) : ℚ)

end A345938

/-! ## A345938.P6746637145571341187

`A191414(n+1)/(A034448(n+1)*A345937(n+1))`
-/

namespace A345938.P6746637145571341187
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A191414 (n + 1) : ℚ) / (A034448 (n + 1) * A345937 (n + 1) : ℚ)

end

end A345938.P6746637145571341187

namespace A345938

/-- `A191414(n+1)/(A034448(n+1)*A345937(n+1))` -/
def P6746637145571341187.Spec : Prop :=
  ∀ n, P6746637145571341187.a n = (A345938 (n + 1) : ℚ)

end A345938

/-! ## A345938.P11521725558568024421

`A173557(n+1)*A335341(n+1)/A345937(n+1)`
-/

namespace A345938.P11521725558568024421
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A173557 (n + 1) * A335341 (n + 1) : ℚ) / (A345937 (n + 1) : ℚ)

end

end A345938.P11521725558568024421

namespace A345938

/-- `A173557(n+1)*A335341(n+1)/A345937(n+1)` -/
def P11521725558568024421.Spec : Prop :=
  ∀ n, P11521725558568024421.a n = (A345938 (n + 1) : ℚ)

end A345938

/-! ## A345938.P8708260973855005322

`A344875(Δ[A001318(n)])/A345937(n+1)`
-/

namespace A345938.P8708260973855005322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001318 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344875 (f1 (n + 1) - f1 n).toNat : ℚ) / (A345937 (n + 1) : ℚ)

end

end A345938.P8708260973855005322

namespace A345938

/-- `A344875(Δ[A001318(n)])/A345937(n+1)` -/
def P8708260973855005322.Spec : Prop :=
  ∀ n, P8708260973855005322.a n = (A345938 (n + 1) : ℚ)

end A345938

/-! ## A345938.P3064075734036724012

`A164306(A161680(n)+A047994(n+1))`
-/

namespace A345938.P3064075734036724012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164306 (A161680 n + A047994 (n + 1)).toNat

end

end A345938.P3064075734036724012

namespace A345938

/-- `A164306(A161680(n)+A047994(n+1))` -/
def P3064075734036724012.Spec : Prop :=
  ∀ n, P3064075734036724012.a n = A345938 (n + 1)

end A345938

/-!
# A345939: a(n) = (n-1) / gcd(n-1, uphi(n)), where uphi is unitary totient (or unitary phi) function, A047994.

The programs for A345939, the canonical program `A345939.P16885342451554269271` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345939 has offset 1).

The definition of A345939 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A345939.P16885342451554269271

`n/A345937(n+1)`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A345939

/-- `n/A345937(n+1)` -/
def P16885342451554269271.Spec : Prop :=
  ∀ n, P16885342451554269271.a n = (A345939 (n + 1) : ℚ)

end A345939

/-! ## A345939.P1195610917392634230

`n/gcd(n, A047994(n+1))`
-/

namespace A345939.P1195610917392634230
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Int.gcd (n : ℤ) (A047994 (n + 1)) : ℚ)

end

end A345939.P1195610917392634230

namespace A345939

/-- `n/gcd(n, A047994(n+1))` -/
def P1195610917392634230.Spec : Prop :=
  ∀ n, P1195610917392634230.a n = (A345939 (n + 1) : ℚ)

end A345939

/-! ## A345939.P13347541857732719110

`∑[n]/gcd(∑[n], A333576(n+1))`
-/

namespace A345939.P13347541857732719110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (Int.gcd ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) (A333576 (n + 1)) : ℚ)

end

end A345939.P13347541857732719110

namespace A345939

/-- `∑[n]/gcd(∑[n], A333576(n+1))` -/
def P13347541857732719110.Spec : Prop :=
  ∀ n, P13347541857732719110.a n = (A345939 (n + 1) : ℚ)

end A345939

/-! ## A345939.P6687696761139101562

`n/gcd(1-A323410(n+1), n%(n+1))`
-/

namespace A345939.P6687696761139101562
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Int.gcd (1 - A323410 (n + 1)) ((n % (n + 1) : ℕ) : ℤ) : ℚ)

end

end A345939.P6687696761139101562

namespace A345939

/-- `n/gcd(1-A323410(n+1), n%(n+1))` -/
def P6687696761139101562.Spec : Prop :=
  ∀ n, P6687696761139101562.a n = (A345939 (n + 1) : ℚ)

end A345939

/-! ## A345939.P8690521064384473685

`n/gcd(A028310(n), A319676(n+1))`
-/

namespace A345939.P8690521064384473685
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Int.gcd (A028310 n) (A319676 (n + 1)) : ℚ)

end

end A345939.P8690521064384473685

namespace A345939

/-- `n/gcd(A028310(n), A319676(n+1))` -/
def P8690521064384473685.Spec : Prop :=
  ∀ n, P8690521064384473685.a n = (A345939 (n + 1) : ℚ)

end A345939

/-! ## A345939.P7212966134410945731

`n/A047994(n+1)*A345938(n+1)`
-/

namespace A345939.P7212966134410945731
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A047994 (n + 1) : ℚ) * (A345938 (n + 1) : ℚ)

end

end A345939.P7212966134410945731

namespace A345939

/-- `n/A047994(n+1)*A345938(n+1)` -/
def P7212966134410945731.Spec : Prop :=
  ∀ n, P7212966134410945731.a n = (A345939 (n + 1) : ℚ)

end A345939

/-! ## A345939.P1661396857706499254

`A022998(n)/A022998(A047994(n+1)/A345938(n+1))`
-/

namespace A345939.P1661396857706499254
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022998 n : ℚ) / (A022998 (SequenceMachineLib.roundAway ((A047994 (n + 1) : ℚ) / (A345938 (n + 1) : ℚ))).toNat : ℚ)

end

end A345939.P1661396857706499254

namespace A345939

/-- `A022998(n)/A022998(A047994(n+1)/A345938(n+1))` -/
def P1661396857706499254.Spec : Prop :=
  ∀ n, P1661396857706499254.a n = (A345939 (n + 1) : ℚ)

end A345939

/-! ## A345939.P1681732656444065039

`n/gcd(A233583(n+1), A344875(A026741(n+1)))`
-/

namespace A345939.P1681732656444065039
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Int.gcd (A233583 (n + 1)) (A344875 (A026741 (n + 1)).toNat) : ℚ)

end

end A345939.P1681732656444065039

namespace A345939

/-- `n/gcd(A233583(n+1), A344875(A026741(n+1)))` -/
def P1681732656444065039.Spec : Prop :=
  ∀ n, P1681732656444065039.a n = (A345939 (n + 1) : ℚ)

end A345939

/-!
# A345940: Factorial of the largest prime factor of n, read modulo n: a(n) = A006530(n)! mod n.

The programs for A345940, the canonical program `A345940.P6958556155531305771` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345940 has offset 1).

The definition of A345940 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A006530(n+1)!%(n+1)` (program `A345940.P6958556155531305771`, by `A345940.P6958556155531305771.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A345940.P6958556155531305771

`A006530(n+1)!%(n+1)`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A345940

/-- `A006530(n+1)!%(n+1)` -/
def P6958556155531305771.Spec : Prop :=
  ∀ n, (P6958556155531305771.a n : ℤ) = A345940 (n + 1)

theorem P6958556155531305771.correct : P6958556155531305771.Spec := by
  intro n
  simp only [A345940, Nat.add_sub_cancel]

end A345940

/-! ## A345940.P18045148931482551629

`A062169(A006530(1+n)+∑[n])`
-/

namespace A345940.P18045148931482551629
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062169 (A006530 (1 + n) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A345940.P18045148931482551629

namespace A345940

/-- `A062169(A006530(1+n)+∑[n])` -/
def P18045148931482551629.Spec : Prop :=
  ∀ n, P18045148931482551629.a n = A345940 (n + 1)

end A345940

/-! ## A345940.P17896111120950811122

`A102068(n+1)%(n+1)`
-/

namespace A345940.P17896111120950811122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A102068 (n + 1)) (n + 1 : ℤ)

end

end A345940.P17896111120950811122

namespace A345940

/-- `A102068(n+1)%(n+1)` -/
def P17896111120950811122.Spec : Prop :=
  ∀ n, P17896111120950811122.a n = A345940 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17896111120950811122.correct : P17896111120950811122.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A345940] [A345940.P17896111120950811122.a, A345940.P6958556155531305771.a] [A006530, A006530.P7497384957521200611.a, A102068, A102068.P17693975610551222381.a, A000142, A000142.P3272619076580183195.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a]

end A345940

/-! ## A345940.P3158201729414494279

`A111089(n+1)!%(n+1)`
-/

namespace A345940.P3158201729414494279
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A111089 (n + 1)).toNat % (n + 1)

end

end A345940.P3158201729414494279

namespace A345940

/-- `A111089(n+1)!%(n+1)` -/
def P3158201729414494279.Spec : Prop :=
  ∀ n, (P3158201729414494279.a n : ℤ) = A345940 (n + 1)

end A345940

/-! ## A345940.P14016617270342868378

`A020639(A053585(n+1))!%(n+1)`
-/

namespace A345940.P14016617270342868378
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A020639 (A053585 (n + 1)).toNat).toNat % (n + 1)

end

end A345940.P14016617270342868378

namespace A345940

/-- `A020639(A053585(n+1))!%(n+1)` -/
def P14016617270342868378.Spec : Prop :=
  ∀ n, (P14016617270342868378.a n : ℤ) = A345940 (n + 1)

end A345940

/-! ## A345940.P14506224635895519094

`A000142(A006530(n+1))%A000027(n+1)`
-/

namespace A345940.P14506224635895519094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000142 (A006530 (n + 1)).toNat) (A000027 (n + 1))

end

end A345940.P14506224635895519094

namespace A345940

/-- `A000142(A006530(n+1))%A000027(n+1)` -/
def P14506224635895519094.Spec : Prop :=
  ∀ n, P14506224635895519094.a n = A345940 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14506224635895519094.correct : P14506224635895519094.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A345940] [A345940.P14506224635895519094.a, A345940.P6958556155531305771.a] [A000027, A000027.P10331202704469894836.a, A000142, A000142.P3272619076580183195.a, A006530, A006530.P7497384957521200611.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a]

end A345940

/-!
# A345941: a(n) = gcd(n, A329044(n)).

The programs for A345941, the canonical program `A345941.P4597041121172982434` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345941 has offset 1).

The definition of A345941 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A345941.P3000945341342694053

`(n+1)/A345942(n+1)`
-/

namespace A345941.P3000945341342694053
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A345942 (n + 1) : ℚ)

end

end A345941.P3000945341342694053

namespace A345941

/-- `(n+1)/A345942(n+1)` -/
def P3000945341342694053.Spec : Prop :=
  ∀ n, P3000945341342694053.a n = (A345941 (n + 1) : ℚ)

end A345941

/-! ## A345941.P5777627690655280842

`A006530(n+1)^min(A071178(n+1), A329348(n+1))`
-/

namespace A345941.P5777627690655280842
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006530 (n + 1) : ℚ) ^ (min (A071178 (n + 1)) (A329348 (n + 1)) : ℤ)

end

end A345941.P5777627690655280842

namespace A345941

/-- `A006530(n+1)^min(A071178(n+1), A329348(n+1))` -/
def P5777627690655280842.Spec : Prop :=
  ∀ n, P5777627690655280842.a n = (A345941 (n + 1) : ℚ)

end A345941

/-! ## A345941.P17027685943590020725

`A006530(n+1)^A346087(n+1)`
-/

namespace A345941.P17027685943590020725
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006530 (n + 1) : ℚ) ^ (A346087 (n + 1) : ℤ)

end

end A345941.P17027685943590020725

namespace A345941

/-- `A006530(n+1)^A346087(n+1)` -/
def P17027685943590020725.Spec : Prop :=
  ∀ n, P17027685943590020725.a n = (A345941 (n + 1) : ℚ)

end A345941

/-! ## A345941.P13062148569679741501

`gcd(n+1, A346097(n+1))`
-/

namespace A345941.P13062148569679741501
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A346097 (n + 1))

end

end A345941.P13062148569679741501

namespace A345941

/-- `gcd(n+1, A346097(n+1))` -/
def P13062148569679741501.Spec : Prop :=
  ∀ n, (P13062148569679741501.a n : ℤ) = A345941 (n + 1)

end A345941

/-! ## A345941.P4597041121172982434

`gcd(n+1, A329044(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A345941

/-- `gcd(n+1, A329044(n+1))` -/
def P4597041121172982434.Spec : Prop :=
  ∀ n, (P4597041121172982434.a n : ℤ) = A345941 (n + 1)

theorem P4597041121172982434.correct : P4597041121172982434.Spec := by
  intro n
  simp only [A345941, Nat.add_sub_cancel]

end A345941

/-! ## A345941.P6585975819844512928

`A329044(n+1)/A345943(n+1)`
-/

namespace A345941.P6585975819844512928
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A329044 (n + 1) : ℚ) / (A345943 (n + 1) : ℚ)

end

end A345941.P6585975819844512928

namespace A345941

/-- `A329044(n+1)/A345943(n+1)` -/
def P6585975819844512928.Spec : Prop :=
  ∀ n, P6585975819844512928.a n = (A345941 (n + 1) : ℚ)

end A345941

/-! ## A345941.P6527058518807560435

`A064989(gcd(A003961(n+1), A324886(n+1)))`
-/

namespace A345941.P6527058518807560435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (Int.gcd (A003961 (n + 1)) (A324886 (n + 1)))

end

end A345941.P6527058518807560435

namespace A345941

/-- `A064989(gcd(A003961(n+1), A324886(n+1)))` -/
def P6527058518807560435.Spec : Prop :=
  ∀ n, P6527058518807560435.a n = A345941 (n + 1)

end A345941

/-! ## A345941.P12825357144819683086

`lcm(A345943(n+1), A346097(n+1))/A345943(n+1)`
-/

namespace A345941.P12825357144819683086
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A345943 (n + 1)) (A346097 (n + 1)) : ℚ) / (A345943 (n + 1) : ℚ)

end

end A345941.P12825357144819683086

namespace A345941

/-- `lcm(A345943(n+1), A346097(n+1))/A345943(n+1)` -/
def P12825357144819683086.Spec : Prop :=
  ∀ n, P12825357144819683086.a n = (A345941 (n + 1) : ℚ)

end A345941

/-! ## A345941.P11159931036060199151

`A219158(A345942(n+1)+A000217(n))`
-/

namespace A345941.P11159931036060199151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219158 (A345942 (n + 1) + A000217 n).toNat

end

end A345941.P11159931036060199151

namespace A345941

/-- `A219158(A345942(n+1)+A000217(n))` -/
def P11159931036060199151.Spec : Prop :=
  ∀ n, P11159931036060199151.a n = A345941 (n + 1)

end A345941

/-! ## A345941.P12874879611243427298

`A126988(A345942(n+1)+∑[n])`
-/

namespace A345941.P12874879611243427298
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126988 (A345942 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A345941.P12874879611243427298

namespace A345941

/-- `A126988(A345942(n+1)+∑[n])` -/
def P12874879611243427298.Spec : Prop :=
  ∀ n, P12874879611243427298.a n = A345941 (n + 1)

end A345941

/-! ## A345941.P11466151874986530708

`A054531(A345942(n+1)+A000217(n))`
-/

namespace A345941.P11466151874986530708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054531 (A345942 (n + 1) + A000217 n).toNat

end

end A345941.P11466151874986530708

namespace A345941

/-- `A054531(A345942(n+1)+A000217(n))` -/
def P11466151874986530708.Spec : Prop :=
  ∀ n, P11466151874986530708.a n = A345941 (n + 1)

end A345941

/-!
# A345942: a(n) = n / gcd(n, A329044(n)).

The programs for A345942, the canonical program `A345942.P15733958934274612711` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345942 has offset 1).

The definition of A345942 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A345942.P15733958934274612711

`(n+1)/A345941(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A345942

/-- `(n+1)/A345941(n+1)` -/
def P15733958934274612711.Spec : Prop :=
  ∀ n, P15733958934274612711.a n = (A345942 (n + 1) : ℚ)

end A345942

/-! ## A345942.P2797040894458210040

`(n+1)/gcd(n+1, A329044(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A345942.P2797040894458210040
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.gcd (n + 1 : ℤ) (A329044 (n + 1)) : ℚ)

end

end A345942.P2797040894458210040

namespace A345942

/-- `(n+1)/gcd(n+1, A329044(n+1))` -/
def P2797040894458210040.Spec : Prop :=
  ∀ n, P2797040894458210040.a n = (A345942 (n + 1) : ℚ)

end A345942

/-! ## A345942.P16513436267346283807

`(n+1)/A006530(n+1)^A346087(n+1)`
-/

namespace A345942.P16513436267346283807
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A006530 (n + 1) : ℚ) ^ (A346087 (n + 1) : ℤ)

end

end A345942.P16513436267346283807

namespace A345942

/-- `(n+1)/A006530(n+1)^A346087(n+1)` -/
def P16513436267346283807.Spec : Prop :=
  ∀ n, P16513436267346283807.a n = (A345942 (n + 1) : ℚ)

end A345942

/-! ## A345942.P4568464444413710423

`A219158(A345941(n+1)+A000217(n))`
-/

namespace A345942.P4568464444413710423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219158 (A345941 (n + 1) + A000217 n).toNat

end

end A345942.P4568464444413710423

namespace A345942

/-- `A219158(A345941(n+1)+A000217(n))` -/
def P4568464444413710423.Spec : Prop :=
  ∀ n, P4568464444413710423.a n = A345942 (n + 1)

end A345942

/-! ## A345942.P4713082977179438131

`A051537(A345941(n+1)+∑[n])`
-/

namespace A345942.P4713082977179438131
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051537 (A345941 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A345942.P4713082977179438131

namespace A345942

/-- `A051537(A345941(n+1)+∑[n])` -/
def P4713082977179438131.Spec : Prop :=
  ∀ n, P4713082977179438131.a n = A345942 (n + 1)

end A345942

/-! ## A345942.P6878033295354952334

`A277227(A345941(n+1)+∑[n]+1)`
-/

namespace A345942.P6878033295354952334
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277227 (A345941 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℤ)).toNat

end

end A345942.P6878033295354952334

namespace A345942

/-- `A277227(A345941(n+1)+∑[n]+1)` -/
def P6878033295354952334.Spec : Prop :=
  ∀ n, P6878033295354952334.a n = A345942 (n + 1)

end A345942

/-! ## A345942.P2022044272885180763

`A010766(A345941(n+1)+A000217(n))`
-/

namespace A345942.P2022044272885180763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010766 (A345941 (n + 1) + A000217 n).toNat

end

end A345942.P2022044272885180763

namespace A345942

/-- `A010766(A345941(n+1)+A000217(n))` -/
def P2022044272885180763.Spec : Prop :=
  ∀ n, P2022044272885180763.a n = A345942 (n + 1)

end A345942

/-! ## A345942.P14422316998212163051

`A049834(A345941(n+1)+A000217(n))`
-/

namespace A345942.P14422316998212163051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049834 (A345941 (n + 1) + A000217 n).toNat

end

end A345942.P14422316998212163051

namespace A345942

/-- `A049834(A345941(n+1)+A000217(n))` -/
def P14422316998212163051.Spec : Prop :=
  ∀ n, P14422316998212163051.a n = A345942 (n + 1)

end A345942

/-! ## A345942.P15019857253802172236

`A054531(A345941(n+1)+A000217(n))`
-/

namespace A345942.P15019857253802172236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054531 (A345941 (n + 1) + A000217 n).toNat

end

end A345942.P15019857253802172236

namespace A345942

/-- `A054531(A345941(n+1)+A000217(n))` -/
def P15019857253802172236.Spec : Prop :=
  ∀ n, P15019857253802172236.a n = A345942 (n + 1)

end A345942

/-!
# A345943: a(n) = A329044(n) / gcd(n, A329044(n)).

The programs for A345943, the canonical program `A345943.P8739857852180618223` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345943 has offset 1).

The definition of A345943 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A345943.P8739857852180618223

`A329044(n+1)/A345941(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A345943

/-- `A329044(n+1)/A345941(n+1)` -/
def P8739857852180618223.Spec : Prop :=
  ∀ n, P8739857852180618223.a n = (A345943 (n + 1) : ℚ)

end A345943

/-! ## A345943.P5539942774953292618

`A329044(n+1)/gcd(n+1, A329044(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A345943.P5539942774953292618
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A329044 (n + 1) : ℚ) / (Int.gcd (n + 1 : ℤ) (A329044 (n + 1)) : ℚ)

end

end A345943.P5539942774953292618

namespace A345943

/-- `A329044(n+1)/gcd(n+1, A329044(n+1))` -/
def P5539942774953292618.Spec : Prop :=
  ∀ n, P5539942774953292618.a n = (A345943 (n + 1) : ℚ)

end A345943

/-! ## A345943.P15310168142140393639

`A329044(n+1)/(n+1)*A345942(n+1)`
-/

namespace A345943.P15310168142140393639
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A329044 (n + 1) : ℚ) / (n + 1 : ℚ) * (A345942 (n + 1) : ℚ)

end

end A345943.P15310168142140393639

namespace A345943

/-- `A329044(n+1)/(n+1)*A345942(n+1)` -/
def P15310168142140393639.Spec : Prop :=
  ∀ n, P15310168142140393639.a n = (A345943 (n + 1) : ℚ)

end A345943

/-! ## A345943.P6621458821465990589

`lcm(A103517(n), A329044(n+1))/A103517(n)`
-/

namespace A345943.P6621458821465990589
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A103517 n) (A329044 (n + 1)) : ℚ) / (A103517 n : ℚ)

end

end A345943.P6621458821465990589

namespace A345943

/-- `lcm(A103517(n), A329044(n+1))/A103517(n)` -/
def P6621458821465990589.Spec : Prop :=
  ∀ n, P6621458821465990589.a n = (A345943 (n + 1) : ℚ)

end A345943

/-! ## A345943.P5383946707122289849

`A346095(n+1)/A345941(n+1)*A346097(n+1)`
-/

namespace A345943.P5383946707122289849
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A346095 (n + 1) : ℚ) / (A345941 (n + 1) : ℚ) * (A346097 (n + 1) : ℚ)

end

end A345943.P5383946707122289849

namespace A345943

/-- `A346095(n+1)/A345941(n+1)*A346097(n+1)` -/
def P5383946707122289849.Spec : Prop :=
  ∀ n, P5383946707122289849.a n = (A345943 (n + 1) : ℚ)

end A345943

/-! ## A345943.P11363976131438488479

`A329044(n+1)/A006530(n+1)^A346087(n+1)`
-/

namespace A345943.P11363976131438488479
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A329044 (n + 1) : ℚ) / (A006530 (n + 1) : ℚ) ^ (A346087 (n + 1) : ℤ)

end

end A345943.P11363976131438488479

namespace A345943

/-- `A329044(n+1)/A006530(n+1)^A346087(n+1)` -/
def P11363976131438488479.Spec : Prop :=
  ∀ n, P11363976131438488479.a n = (A345943 (n + 1) : ℚ)

end A345943

/-!
# A345944: Numbers k such that A002034(d) < A002034(k) for all the proper divisors d of k.

The programs for A345944, there is no canonical definition to state claims against.
-/

/-! ## A345944.P10200367239435612228

`record[(n+1)*A345950(n+1)]`
-/

namespace A345944.P10200367239435612228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A345950 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A345944.P10200367239435612228

/-! ## A345944.P7758586537348246078

`record[(1+n)/A345935(n+1)]`
-/

namespace A345944.P7758586537348246078
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / (A345935 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A345944.P7758586537348246078

/-! ## A345944.P11845108626109049102

`filter[A000961(n+1), A345950(#)]`
-/

namespace A345944.P11845108626109049102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A345950 (f1 j).toNat = 1) n)

end

end A345944.P11845108626109049102

/-! ## A345944.P4163318034429512605

`filter[A072303(n+1), A345950(#)]`
-/

namespace A345944.P4163318034429512605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072303 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A345950 (f1 j).toNat = 1) n)

end

end A345944.P4163318034429512605

/-! ## A345944.P5293988901020329546

`filter[A073491(n+1), A345950(#)]`
-/

namespace A345944.P5293988901020329546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073491 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A345950 (f1 j).toNat = 1) n)

end

end A345944.P5293988901020329546

/-! ## A345944.P15651886222813070968

`filter[A081061(n+1), A345950(#)]`
-/

namespace A345944.P15651886222813070968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081061 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A345950 (f1 j).toNat = 1) n)

end

end A345944.P15651886222813070968

/-! ## A345944.P6793320706346731955

`filter[A081306(n+1), A345950(#)]`
-/

namespace A345944.P6793320706346731955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081306 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A345950 (f1 j).toNat = 1) n)

end

end A345944.P6793320706346731955

/-! ## A345944.P10886337757956346689

`filter[A087441(n+1), A345950(#)]`
-/

namespace A345944.P10886337757956346689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087441 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A345950 (f1 j).toNat = 1) n)

end

end A345944.P10886337757956346689

/-! ## A345944.P13221962316416095319

`filter[A133810(n+1), A345950(#)]`
-/

namespace A345944.P13221962316416095319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A345950 (f1 j).toNat = 1) n)

end

end A345944.P13221962316416095319

/-! ## A345944.P7704594025016540902

`filter[A133811(n+1), A345950(#)]`
-/

namespace A345944.P7704594025016540902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133811 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A345950 (f1 j).toNat = 1) n)

end

end A345944.P7704594025016540902

/-! ## A345944.P7655155078681828319

`filter[A133812(n+1), A345950(#)]`
-/

namespace A345944.P7655155078681828319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133812 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A345950 (f1 j).toNat = 1) n)

end

end A345944.P7655155078681828319

/-! ## A345944.P4380543203183858909

`filter[A133813(n+1), A345950(#)]`
-/

namespace A345944.P4380543203183858909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133813 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A345950 (f1 j).toNat = 1) n)

end

end A345944.P4380543203183858909

/-! ## A345944.P8211262327834724283

`filter[A141807(n+1), A345950(#)]`
-/

namespace A345944.P8211262327834724283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141807 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A345950 (f1 j).toNat = 1) n)

end

end A345944.P8211262327834724283

/-! ## A345944.P5303881973786295745

`filter[A166401(n+1), A345950(#)]`
-/

namespace A345944.P5303881973786295745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A345950 (f1 j).toNat = 1) n)

end

end A345944.P5303881973786295745

/-! ## A345944.P9651596551897821270

`filter[A225657(n+1), A345950(#)]`
-/

namespace A345944.P9651596551897821270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225657 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A345950 (f1 j).toNat = 1) n)

end

end A345944.P9651596551897821270

/-! ## A345944.P15562971889899734764

`filter[A242413(n+1), A345950(#)]`
-/

namespace A345944.P15562971889899734764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242413 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A345950 (f1 j).toNat = 1) n)

end

end A345944.P15562971889899734764

/-! ## A345944.P14900217713304022260

`filter[A242417(n+1), A345950(#)]`
-/

namespace A345944.P14900217713304022260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242417 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A345950 (f1 j).toNat = 1) n)

end

end A345944.P14900217713304022260

/-! ## A345944.P2063726070313186671

`filter[A247199(n+1), A345950(#)]`
-/

namespace A345944.P2063726070313186671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247199 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A345950 (f1 j).toNat = 1) n)

end

end A345944.P2063726070313186671

/-! ## A345944.P13399143761717548075

`filter[A268082(n+1), A345950(#)]`
-/

namespace A345944.P13399143761717548075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268082 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A345950 (f1 j).toNat = 1) n)

end

end A345944.P13399143761717548075

/-! ## A345944.P7316483520766007223

`filter[A274222(n+1), A345950(#)]`
-/

namespace A345944.P7316483520766007223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274222 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A345950 (f1 j).toNat = 1) n)

end

end A345944.P7316483520766007223

/-!
# A345945: Numbers k that have such a proper divisor d for which A002034(d) = A002034(k).

The programs for A345945, there is no canonical definition to state claims against.
-/

/-! ## A345945.P8250545142348571385

`comp[C(A346088(1+n), n)]`
-/

namespace A345945.P8250545142348571385
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A346088 (1 + n)).toNat n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A345945.P8250545142348571385

/-! ## A345945.P17082550281288671299

`eq[0, A345950(1+n)]+1`
-/

namespace A345945.P17082550281288671299
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345950 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A345945.P17082550281288671299

/-! ## A345945.P15489103137884781138

`lt[1, A345935(1+n)]+1`
-/

namespace A345945.P15489103137884781138
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345935 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A345945.P15489103137884781138

/-! ## A345945.P14344664152761397900

`lt[A345950(n+1), 1]+1`
-/

namespace A345945.P14344664152761397900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345950 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A345945.P14344664152761397900

/-! ## A345945.P9065199469967830215

`lt[1, A346089(n+1)]+1`
-/

namespace A345945.P9065199469967830215
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346089 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A345945.P9065199469967830215

/-! ## A345945.P13037785563457622715

`lt[A346088(n+2), n]+2`
-/

namespace A345945.P13037785563457622715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346088 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A345945.P13037785563457622715

/-! ## A345945.P4247339364522380925

`eq[0, A345950(A028310(n))]`
-/

namespace A345945.P4247339364522380925
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345950 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345945.P4247339364522380925

/-! ## A345945.P16365745124063866301

`A020725(eq[0, A345950(n+1)])`
-/

namespace A345945.P16365745124063866301
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345950 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A345945.P16365745124063866301

/-! ## A345945.P2856459745628496442

`A065475(eq[0, A345950(n+1)])`
-/

namespace A345945.P2856459745628496442
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345950 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A345945.P2856459745628496442

/-! ## A345945.P2174646867159903324

`A181569(eq[0, A345950(n+1)])`
-/

namespace A345945.P2174646867159903324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345950 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181569 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A345945.P2174646867159903324

/-!
# A345946: Prime powers k that have such a proper divisor d for which A002034(d) = A002034(k).

The programs for A345946, there is no canonical definition to state claims against.
-/

/-! ## A345946.P660738899932838302

`record[A332815(A332811(3*n+5))]`
-/

namespace A345946.P660738899932838302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332815 (A332811 (3 * n + 5)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A345946.P660738899932838302

/-! ## A345946.P13268430268551399770

`record[A332817(A332816(3*n+5))]`
-/

namespace A345946.P13268430268551399770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332817 (A332816 (3 * n + 5)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A345946.P13268430268551399770

/-!
# A345947: a(n) = gcd(A153151(n), A344875(n)).

The programs for A345947, the canonical program `A345947.P5146707115355177484` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345947 has offset 1).

The definition of A345947 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A153151, A344875, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A345947.P2473188418101412868

`A344875(n+1)/A345948(n+1)`
-/

namespace A345947.P2473188418101412868
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344875 (n + 1) : ℚ) / (A345948 (n + 1) : ℚ)

end

end A345947.P2473188418101412868

namespace A345947

/-- `A344875(n+1)/A345948(n+1)` -/
def P2473188418101412868.Spec : Prop :=
  ∀ n, P2473188418101412868.a n = (A345947 (n + 1) : ℚ)

end A345947

/-! ## A345947.P11490381237639240827

`A153151(n+1)/A345949(n+1)`
-/

namespace A345947.P11490381237639240827
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153151 (n + 1) : ℚ) / (A345949 (n + 1) : ℚ)

end

end A345947.P11490381237639240827

namespace A345947

/-- `A153151(n+1)/A345949(n+1)` -/
def P11490381237639240827.Spec : Prop :=
  ∀ n, P11490381237639240827.a n = (A345947 (n + 1) : ℚ)

end A345947

/-! ## A345947.P5146707115355177484

`gcd(A153151(n+1), A344875(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A345947

/-- `gcd(A153151(n+1), A344875(n+1))` -/
def P5146707115355177484.Spec : Prop :=
  ∀ n, (P5146707115355177484.a n : ℤ) = A345947 (n + 1)

theorem P5146707115355177484.correct : P5146707115355177484.Spec := by
  intro n
  simp only [A345947, Nat.add_sub_cancel]

end A345947

/-! ## A345947.P15388640214027326685

`(2*(n+1)-A323410(2*(n+1)))/A345948(n+1)`
-/

namespace A345947.P15388640214027326685
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * (n + 1) : ℤ) - A323410 (2 * (n + 1)) : ℚ) / (A345948 (n + 1) : ℚ)

end

end A345947.P15388640214027326685

namespace A345947

/-- `(2*(n+1)-A323410(2*(n+1)))/A345948(n+1)` -/
def P15388640214027326685.Spec : Prop :=
  ∀ n, P15388640214027326685.a n = (A345947 (n + 1) : ℚ)

end A345947

/-! ## A345947.P9626961364309186135

`(A344876(n+1)+A011772(n+1))/A345948(n+1)`
-/

namespace A345947.P9626961364309186135
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344876 (n + 1) + A011772 (n + 1) : ℚ) / (A345948 (n + 1) : ℚ)

end

end A345947.P9626961364309186135

namespace A345947

/-- `(A344876(n+1)+A011772(n+1))/A345948(n+1)` -/
def P9626961364309186135.Spec : Prop :=
  ∀ n, P9626961364309186135.a n = (A345947 (n + 1) : ℚ)

end A345947

/-! ## A345947.P18249904049315323641

`A047994(2*(n+1))/A345948(n+1)`
-/

namespace A345947.P18249904049315323641
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047994 (2 * (n + 1)) : ℚ) / (A345948 (n + 1) : ℚ)

end

end A345947.P18249904049315323641

namespace A345947

/-- `A047994(2*(n+1))/A345948(n+1)` -/
def P18249904049315323641.Spec : Prop :=
  ∀ n, P18249904049315323641.a n = (A345947 (n + 1) : ℚ)

end A345947

/-!
# A345948: a(n) = A344875(n) / gcd(A153151(n), A344875(n)).

The programs for A345948, the canonical program `A345948.P11405303974706039683` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345948 has offset 1).

The definition of A345948 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A344875, A345947, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A345948.P11405303974706039683

`A344875(n+1)/A345947(n+1)`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A345948

/-- `A344875(n+1)/A345947(n+1)` -/
def P11405303974706039683.Spec : Prop :=
  ∀ n, P11405303974706039683.a n = (A345948 (n + 1) : ℚ)

end A345948

/-! ## A345948.P13975252923445553558

`A344875(n+1)/gcd(A153151(n+1), A344875(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A345948.P13975252923445553558
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344875 (n + 1) : ℚ) / (Int.gcd (A153151 (n + 1)) (A344875 (n + 1)) : ℚ)

end

end A345948.P13975252923445553558

namespace A345948

/-- `A344875(n+1)/gcd(A153151(n+1), A344875(n+1))` -/
def P13975252923445553558.Spec : Prop :=
  ∀ n, P13975252923445553558.a n = (A345948 (n + 1) : ℚ)

end A345948

/-! ## A345948.P14125141759795699287

`(2*(n+1)-A323410(2*(n+1)))/A345947(n+1)`
-/

namespace A345948.P14125141759795699287
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * (n + 1) : ℤ) - A323410 (2 * (n + 1)) : ℚ) / (A345947 (n + 1) : ℚ)

end

end A345948.P14125141759795699287

namespace A345948

/-- `(2*(n+1)-A323410(2*(n+1)))/A345947(n+1)` -/
def P14125141759795699287.Spec : Prop :=
  ∀ n, P14125141759795699287.a n = (A345948 (n + 1) : ℚ)

end A345948

/-! ## A345948.P16665885650868995795

`(A344876(n+1)+A011772(n+1))/A345947(n+1)`
-/

namespace A345948.P16665885650868995795
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344876 (n + 1) + A011772 (n + 1) : ℚ) / (A345947 (n + 1) : ℚ)

end

end A345948.P16665885650868995795

namespace A345948

/-- `(A344876(n+1)+A011772(n+1))/A345947(n+1)` -/
def P16665885650868995795.Spec : Prop :=
  ∀ n, P16665885650868995795.a n = (A345948 (n + 1) : ℚ)

end A345948

/-! ## A345948.P16114236345997275582

`A344878(n+1)*A344879(n+1)/A345947(n+1)`
-/

namespace A345948.P16114236345997275582
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344878 (n + 1) * A344879 (n + 1) : ℚ) / (A345947 (n + 1) : ℚ)

end

end A345948.P16114236345997275582

namespace A345948

/-- `A344878(n+1)*A344879(n+1)/A345947(n+1)` -/
def P16114236345997275582.Spec : Prop :=
  ∀ n, P16114236345997275582.a n = (A345948 (n + 1) : ℚ)

end A345948

/-! ## A345948.P9245625141152404589

`A344875(n+1)/A153151(n+1)*A345949(n+1)`
-/

namespace A345948.P9245625141152404589
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344875 (n + 1) : ℚ) / (A153151 (n + 1) : ℚ) * (A345949 (n + 1) : ℚ)

end

end A345948.P9245625141152404589

namespace A345948

/-- `A344875(n+1)/A153151(n+1)*A345949(n+1)` -/
def P9245625141152404589.Spec : Prop :=
  ∀ n, P9245625141152404589.a n = (A345948 (n + 1) : ℚ)

end A345948

/-! ## A345948.P2500698414526274958

`A047994(2*(n+1))/A345947(n+1)`
-/

namespace A345948.P2500698414526274958
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047994 (2 * (n + 1)) : ℚ) / (A345947 (n + 1) : ℚ)

end

end A345948.P2500698414526274958

namespace A345948

/-- `A047994(2*(n+1))/A345947(n+1)` -/
def P2500698414526274958.Spec : Prop :=
  ∀ n, P2500698414526274958.a n = (A345948 (n + 1) : ℚ)

end A345948

/-!
# A345949: a(n) = A153151(n) / gcd(A153151(n), A344875(n)).

The programs for A345949, the canonical program `A345949.P4435719406221485100` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345949 has offset 1).

The definition of A345949 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A153151, A345947, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A345949.P4435719406221485100

`A153151(n+1)/A345947(n+1)`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A345949

/-- `A153151(n+1)/A345947(n+1)` -/
def P4435719406221485100.Spec : Prop :=
  ∀ n, P4435719406221485100.a n = (A345949 (n + 1) : ℚ)

end A345949

/-! ## A345949.P7304995457638861910

`A153151(n+1)/gcd(A153151(n+1), A344875(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A345949.P7304995457638861910
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153151 (n + 1) : ℚ) / (Int.gcd (A153151 (n + 1)) (A344875 (n + 1)) : ℚ)

end

end A345949.P7304995457638861910

namespace A345949

/-- `A153151(n+1)/gcd(A153151(n+1), A344875(n+1))` -/
def P7304995457638861910.Spec : Prop :=
  ∀ n, P7304995457638861910.a n = (A345949 (n + 1) : ℚ)

end A345949

/-! ## A345949.P11427355484984809944

`A028310(ceil(n/A345947(n+1)))`
-/

namespace A345949.P11427355484984809944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 ⌈(n : ℚ) / (A345947 (n + 1) : ℚ)⌉.toNat

end

end A345949.P11427355484984809944

namespace A345949

/-- `A028310(ceil(n/A345947(n+1)))` -/
def P11427355484984809944.Spec : Prop :=
  ∀ n, P11427355484984809944.a n = A345949 (n + 1)

end A345949

/-! ## A345949.P13802432630346960818

`ceil(A000007(n)+n/A345947(n+1))`
-/

namespace A345949.P13802432630346960818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000007 n : ℚ) + (n : ℚ) / (A345947 (n + 1) : ℚ)⌉

end

end A345949.P13802432630346960818

namespace A345949

/-- `ceil(A000007(n)+n/A345947(n+1))` -/
def P13802432630346960818.Spec : Prop :=
  ∀ n, P13802432630346960818.a n = A345949 (n + 1)

end A345949

/-! ## A345949.P200594452817272401

`ceil((1-A057427(n)+n)/A345947(n+1))`
-/

namespace A345949.P200594452817272401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(1 - A057427 n + (n : ℤ) : ℚ) / (A345947 (n + 1) : ℚ)⌉

end

end A345949.P200594452817272401

namespace A345949

/-- `ceil((1-A057427(n)+n)/A345947(n+1))` -/
def P200594452817272401.Spec : Prop :=
  ∀ n, P200594452817272401.a n = A345949 (n + 1)

end A345949

/-! ## A345949.P5334754085990314842

`A153151(n+1)/A344875(n+1)*A345948(n+1)`
-/

namespace A345949.P5334754085990314842
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153151 (n + 1) : ℚ) / (A344875 (n + 1) : ℚ) * (A345948 (n + 1) : ℚ)

end

end A345949.P5334754085990314842

namespace A345949

/-- `A153151(n+1)/A344875(n+1)*A345948(n+1)` -/
def P5334754085990314842.Spec : Prop :=
  ∀ n, P5334754085990314842.a n = (A345949 (n + 1) : ℚ)

end A345949

/-! ## A345949.P1609498163193553437

`A008619(floor(A004273(n)/A345947(n+1)))`
-/

namespace A345949.P1609498163193553437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 ⌊(A004273 n : ℚ) / (A345947 (n + 1) : ℚ)⌋.toNat

end

end A345949.P1609498163193553437

namespace A345949

/-- `A008619(floor(A004273(n)/A345947(n+1)))` -/
def P1609498163193553437.Spec : Prop :=
  ∀ n, P1609498163193553437.a n = A345949 (n + 1)

end A345949

/-! ## A345949.P10515398918554922662

`A051537(A345947(n+1)+A161680(n))`
-/

namespace A345949.P10515398918554922662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051537 (A345947 (n + 1) + A161680 n).toNat

end

end A345949.P10515398918554922662

namespace A345949

/-- `A051537(A345947(n+1)+A161680(n))` -/
def P10515398918554922662.Spec : Prop :=
  ∀ n, P10515398918554922662.a n = A345949 (n + 1)

end A345949

/-!
# A345950: a(n) = 1 if for all proper divisors d of n, A002034(d) < A002034(n), otherwise 0.

The programs for A345950, there is no canonical definition to state claims against.
-/

/-! ## A345950.P6886389747846658496

`Δ[fp[A345944(n+1)]]`
-/

namespace A345950.P6886389747846658496
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345944 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A345950.P6886389747846658496

/-! ## A345950.P13289105622142189901

`char[fp[A346088(n+1)]]`
-/

namespace A345950.P13289105622142189901
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346088 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A345950.P13289105622142189901

/-! ## A345950.P9239988400236806612

`floor(1/A345935(1+n))`
-/

namespace A345950.P9239988400236806612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / (A345935 (1 + n) : ℚ)⌋

end

end A345950.P9239988400236806612

/-! ## A345950.P3607123133528638811

`char[A345944(1+n)-1]`
-/

namespace A345950.P3607123133528638811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345944 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A345950.P3607123133528638811

/-! ## A345950.P12399986215960398058

`char[eq[1, A345935(n+1)]]`
-/

namespace A345950.P12399986215960398058
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345935 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A345950.P12399986215960398058

/-! ## A345950.P3821761303806744900

`A008683(A345935(n+1)²)`
-/

namespace A345950.P3821761303806744900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A345935 (n + 1) ^ 2).toNat

end

end A345950.P3821761303806744900

/-! ## A345950.P18221231243166986295

`A000007(A345935(n+1)-1)`
-/

namespace A345950.P18221231243166986295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A345935 (n + 1) - 1).toNat

end

end A345950.P18221231243166986295

/-! ## A345950.P12354861245599264053

`A010051(2*A345935(n+1))`
-/

namespace A345950.P12354861245599264053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (2 * A345935 (n + 1)).toNat

end

end A345950.P12354861245599264053

/-! ## A345950.P17269378528100393626

`∏{e}[A346089(n+1), A056620(#)]`
-/

namespace A345950.P17269378528100393626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346089 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A056620 (Nat.factorization (f1 n).natAbs p)

end

end A345950.P17269378528100393626

/-! ## A345950.P5568083556898308398

`∏{p}[A346089(n+1), 1-A346089(#)]`
-/

namespace A345950.P5568083556898308398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346089 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (1 - A346089 p)

end

end A345950.P5568083556898308398

/-! ## A345950.P10809110503596060268

`∏{e}[A345935(n+1), 1-A345935(#)]`
-/

namespace A345950.P10809110503596060268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345935 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (1 - A345935 (Nat.factorization (f1 n).natAbs p))

end

end A345950.P10809110503596060268

/-! ## A345950.P6526124801992575872

`∏{e}[A345935(n+1), A263658(A180424(#))]`
-/

namespace A345950.P6526124801992575872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345935 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A263658 (A180424 (Nat.factorization (f1 n).natAbs p)).toNat

end

end A345950.P6526124801992575872

/-! ## A345950.P10929024147990018770

`C(A046523(A346088(n+1)), A046523(n+1))`
-/

namespace A345950.P10929024147990018770
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A046523 (A346088 (n + 1)).toNat).toNat (A046523 (n + 1)).toNat

end

end A345950.P10929024147990018770

/-! ## A345950.P8714867905199104567

`C(A346068(A346088(n+1)), A346068(n+1))`
-/

namespace A345950.P8714867905199104567
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A346068 (A346088 (n + 1)).toNat).toNat (A346068 (n + 1)).toNat

end

end A345950.P8714867905199104567

/-! ## A345950.P5685477364930200648

`A209229(A302023(A346089(n+1)²))`
-/

namespace A345950.P5685477364930200648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209229 (A302023 (A346089 (n + 1) ^ 2).toNat).toNat

end

end A345950.P5685477364930200648

/-!
# A345951: a(n) = 1 if A002034(n), the smallest positive integer k such that n divides k!, is larger than A006530(n), the greatest prime factor of n, otherwise 0.

The programs for A345951, the canonical program `A345951.P4678603625690562333` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345951 has offset 1).

The definition of A345951 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A345951.P18423001611772050161

`Δ[fp[A057109(n+1)]]`
-/

namespace A345951.P18423001611772050161
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057109 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A345951.P18423001611772050161

namespace A345951

/-- `Δ[fp[A057109(n+1)]]` -/
def P18423001611772050161.Spec : Prop :=
  ∀ n, P18423001611772050161.a n = A345951 (n + 1)

end A345951

/-! ## A345951.P12231638012724057792

`char[A057109(1+n)-1]`
-/

namespace A345951.P12231638012724057792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057109 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A345951.P12231638012724057792

namespace A345951

/-- `char[A057109(1+n)-1]` -/
def P12231638012724057792.Spec : Prop :=
  ∀ n, (P12231638012724057792.a n : ℤ) = A345951 (n + 1)

end A345951

/-! ## A345951.P4313382563051705892

`char[lt[0, A057108(n+1)]]`
-/

namespace A345951.P4313382563051705892
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057108 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A345951.P4313382563051705892

namespace A345951

/-- `char[lt[0, A057108(n+1)]]` -/
def P4313382563051705892.Spec : Prop :=
  ∀ n, (P4313382563051705892.a n : ℤ) = A345951 (n + 1)

end A345951

/-! ## A345951.P4678603625690562333

`char[lt[0, A345940(n+1)]]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A345951

/-- `char[lt[0, A345940(n+1)]]` -/
def P4678603625690562333.Spec : Prop :=
  ∀ n, (P4678603625690562333.a n : ℤ) = A345951 (n + 1)

theorem P4678603625690562333.correct : P4678603625690562333.Spec := by
  intro n
  simp only [A345951, Nat.add_sub_cancel]

end A345951

/-! ## A345951.P17846447688108770200

`A066247(A002034(n+1))`
-/

namespace A345951.P17846447688108770200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066247 (A002034 (n + 1)).toNat

end

end A345951.P17846447688108770200

namespace A345951

/-- `A066247(A002034(n+1))` -/
def P17846447688108770200.Spec : Prop :=
  ∀ n, P17846447688108770200.a n = A345951 (n + 1)

end A345951

/-! ## A345951.P1818958421126010332

`A056170(A346088(n+1))`
-/

namespace A345951.P1818958421126010332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056170 (A346088 (n + 1)).toNat

end

end A345951.P1818958421126010332

namespace A345951

/-- `A056170(A346088(n+1))` -/
def P1818958421126010332.Spec : Prop :=
  ∀ n, P1818958421126010332.a n = A345951 (n + 1)

end A345951

/-! ## A345951.P18048963402876937461

`∑{e}[∑{e}[A002034(n+1), #], A000045(#)]`
-/

namespace A345951.P18048963402876937461
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A000045 (Nat.factorization (f1 n) p)

end

end A345951.P18048963402876937461

namespace A345951

/-- `∑{e}[∑{e}[A002034(n+1), #], A000045(#)]` -/
def P18048963402876937461.Spec : Prop :=
  ∀ n, P18048963402876937461.a n = A345951 (n + 1)

end A345951

/-! ## A345951.P17637562724245607139

`A001045(∑{e}[∑{e}[A002034(n+1), #], #])`
-/

namespace A345951.P17637562724245607139
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)

end

end A345951.P17637562724245607139

namespace A345951

/-- `A001045(∑{e}[∑{e}[A002034(n+1), #], #])` -/
def P17637562724245607139.Spec : Prop :=
  ∀ n, P17637562724245607139.a n = A345951 (n + 1)

end A345951

/-! ## A345951.P10618021057734743132

`∑{e}[∑{e}[A002034(n+1), #], A112197(#)]`
-/

namespace A345951.P10618021057734743132
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A112197 (Nat.factorization (f1 n) p)

end

end A345951.P10618021057734743132

namespace A345951

/-- `∑{e}[∑{e}[A002034(n+1), #], A112197(#)]` -/
def P10618021057734743132.Spec : Prop :=
  ∀ n, P10618021057734743132.a n = A345951 (n + 1)

end A345951

/-! ## A345951.P16245237984417319136

`min(A345940(n+1), A345952(n+1))`
-/

namespace A345951.P16245237984417319136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A345940 (n + 1)) (A345952 (n + 1))

end

end A345951.P16245237984417319136

namespace A345951

/-- `min(A345940(n+1), A345952(n+1))` -/
def P16245237984417319136.Spec : Prop :=
  ∀ n, P16245237984417319136.a n = A345951 (n + 1)

end A345951

/-! ## A345951.P4180194327177679761

`A122416(n+1)%A217581(A002034(n+1))`
-/

namespace A345951.P4180194327177679761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A122416 (n + 1)) (A217581 (A002034 (n + 1)).toNat)

end

end A345951.P4180194327177679761

namespace A345951

/-- `A122416(n+1)%A217581(A002034(n+1))` -/
def P4180194327177679761.Spec : Prop :=
  ∀ n, P4180194327177679761.a n = A345951 (n + 1)

end A345951

/-! ## A345951.P8383425873319713955

`A001221(A346088(n+1)/A020639(A346088(n+1)))`
-/

namespace A345951.P8383425873319713955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (SequenceMachineLib.roundAway ((A346088 (n + 1) : ℚ) / (A020639 (A346088 (n + 1)).toNat : ℚ))).toNat

end

end A345951.P8383425873319713955

namespace A345951

/-- `A001221(A346088(n+1)/A020639(A346088(n+1)))` -/
def P8383425873319713955.Spec : Prop :=
  ∀ n, P8383425873319713955.a n = A345951 (n + 1)

end A345951

/-! ## A345951.P7076169862030618273

`A345952((A345940(n+1)+1)²)`
-/

namespace A345951.P7076169862030618273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345952 ((A345940 (n + 1) + 1) ^ 2).toNat

end

end A345951.P7076169862030618273

namespace A345951

/-- `A345952((A345940(n+1)+1)²)` -/
def P7076169862030618273.Spec : Prop :=
  ∀ n, P7076169862030618273.a n = A345951 (n + 1)

end A345951

/-! ## A345951.P3726176785855187229

`A362333(A345940(n+1)+1)`
-/

namespace A345951.P3726176785855187229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362333 (A345940 (n + 1) + 1).toNat

end

end A345951.P3726176785855187229

namespace A345951

/-- `A362333(A345940(n+1)+1)` -/
def P3726176785855187229.Spec : Prop :=
  ∀ n, P3726176785855187229.a n = A345951 (n + 1)

end A345951

/-! ## A345951.P7645862870498705096

`1-A010057(A345940(n+1)²)`
-/

namespace A345951.P7645862870498705096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A010057 (A345940 (n + 1) ^ 2).toNat

end

end A345951.P7645862870498705096

namespace A345951

/-- `1-A010057(A345940(n+1)²)` -/
def P7645862870498705096.Spec : Prop :=
  ∀ n, P7645862870498705096.a n = A345951 (n + 1)

end A345951

/-!
# A345952: a(n) = 1 if the largest prime power divisor of n (A034699) is greater than the largest prime divisor of n (A006530).

The programs for A345952, there is no canonical definition to state claims against.
-/

/-! ## A345952.P7425495469895053664

`Δ[fp[A122145(n+1)]]`
-/

namespace A345952.P7425495469895053664
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122145 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A345952.P7425495469895053664

/-! ## A345952.P4929844299807253159

`char[A122145(1+n)-1]`
-/

namespace A345952.P4929844299807253159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122145 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A345952.P4929844299807253159

/-! ## A345952.P6169399293332011250

`char[lt[1, A088388(1+n)]]`
-/

namespace A345952.P6169399293332011250
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088388 (1 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A345952.P6169399293332011250

/-! ## A345952.P8161195070667905543

`A056170(A034699(1+n))`
-/

namespace A345952.P8161195070667905543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056170 (A034699 (1 + n)).toNat

end

end A345952.P8161195070667905543

/-! ## A345952.P16625666041095615900

`A268340(A034699(n+1))`
-/

namespace A345952.P16625666041095615900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268340 (A034699 (n + 1)).toNat

end

end A345952.P16625666041095615900

/-! ## A345952.P4121570892039841732

`A249442(A088388(n+1)²)`
-/

namespace A345952.P4121570892039841732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249442 (A088388 (n + 1) ^ 2).toNat

end

end A345952.P4121570892039841732

/-! ## A345952.P12320114954851855869

`A034460(or(1, A088388(n+1)))`
-/

namespace A345952.P12320114954851855869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034460 (Int.lor 1 (A088388 (n + 1))).toNat

end

end A345952.P12320114954851855869

/-! ## A345952.P1924965973033179137

`A088388(∏{p}[A088388(n+1), #])`
-/

namespace A345952.P1924965973033179137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088388 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088388 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A345952.P1924965973033179137

/-! ## A345952.P17875483726145889703

`A109606(A088388(n+1)+1)%2`
-/

namespace A345952.P17875483726145889703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A109606 (A088388 (n + 1) + 1).toNat) 2

end

end A345952.P17875483726145889703

/-! ## A345952.P1801388802704208297

`A345951(A034699(2*n+1-n))`
-/

namespace A345952.P1801388802704208297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345951 (A034699 (2 * n + 1 - n)).toNat

end

end A345952.P1801388802704208297

/-! ## A345952.P3054953046813441226

`∑{e}[∑{e}[A034699(n+1), A006530(#)], #]`
-/

namespace A345952.P3054953046813441226
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034699 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, A006530 (Nat.factorization (f2 n).natAbs p)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A345952.P3054953046813441226

/-! ## A345952.P12373816193246921771

`A001221(∑{e}[∑{e}[A034699(n+1), #], #]+1)`
-/

namespace A345952.P12373816193246921771
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034699 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p + 1)

end

end A345952.P12373816193246921771

/-! ## A345952.P11455730889400302049

`A089026(n+1)%A285707(A034699(n+1))`
-/

namespace A345952.P11455730889400302049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A089026 (n + 1)) (A285707 (A034699 (n + 1)).toNat)

end

end A345952.P11455730889400302049

/-! ## A345952.P5678859121662085431

`1-gcd(A008683(n+1), A008683(A034699(n+1)))`
-/

namespace A345952.P5678859121662085431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Int.gcd (A008683 (n + 1)) (A008683 (A034699 (n + 1)).toNat) : ℤ)

end

end A345952.P5678859121662085431

/-! ## A345952.P7201266001251898103

`A028310(2*n+3)%A032742(A034699(n+1))`
-/

namespace A345952.P7201266001251898103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028310 (2 * n + 3)) (A032742 (A034699 (n + 1)).toNat)

end

end A345952.P7201266001251898103

/-! ## A345952.P3258207974346243771

`1-A322353(A034699(n+1)²)`
-/

namespace A345952.P3258207974346243771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A322353 (A034699 (n + 1) ^ 2).toNat

end

end A345952.P3258207974346243771

/-! ## A345952.P3015406019945343240

`A333806(A034699((n+1)²))`
-/

namespace A345952.P3015406019945343240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333806 (A034699 ((n + 1) ^ 2)).toNat

end

end A345952.P3015406019945343240

/-!
# A345953: Number of ways to tile a 2 X n strip with squares and P-shaped pentominos.

The programs for A345953, the canonical program `A345953.P6029380624100609068` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345953 has offset 0).

The definition of A345953 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A345953.P12093453996978965949

`ogf(1/(1-x-4x^3-2x^5))`
-/

namespace A345953.P12093453996978965949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -1, 0, -4, 0, -2] n

end

end A345953.P12093453996978965949

namespace A345953

/-- `ogf(1/(1-x-4x^3-2x^5))` -/
def P12093453996978965949.Spec : Prop :=
  ∀ n, P12093453996978965949.a n = A345953 n

/-- Found by the tactic `generating_function`. -/
theorem P12093453996978965949.correct : P12093453996978965949.Spec := by
  sequence_tactic Tactics.generating_function [A345953] [A345953.P12093453996978965949.a, A345953.P6029380624100609068.a] [] {numerator := [1], denominator := [1, -1, 0, -4, 0, -2], expansion := "program", seeds := 5, shifts := [1, 3, 5], features := []}

end A345953

/-! ## A345953.P6029380624100609068

`a(n-1)+4*a(n-3)+2*a(n-5)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=5, a(4)=9`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A345953

/-- `a(n-1)+4*a(n-3)+2*a(n-5)` -/
def P6029380624100609068.Spec : Prop :=
  ∀ n, (P6029380624100609068.a n : ℤ) = A345953 n

theorem P6029380624100609068.correct : P6029380624100609068.Spec := by
  intro n
  simp only [A345953]

end A345953

/-!
# A345954: a(n) is the number of ternary strings of length n with at least three 0's.

The programs for A345954, the canonical program `A345954.P11297615328595743091` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345954 has offset 0).

The definition of A345954 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A345954.P11297615328595743091

`3^n-2^(n-3)*(n*(n+3)+8)`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A345954

/-- `3^n-2^(n-3)*(n*(n+3)+8)` -/
def P11297615328595743091.Spec : Prop :=
  ∀ n, P11297615328595743091.a n = (A345954 n : ℚ)

end A345954

/-! ## A345954.P8499624842325801078

`ogf(x^3/(1-9x+30x^2-44x^3+24x^4))`
-/

namespace A345954.P8499624842325801078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 1] [1, -9, 30, -44, 24] n

end

end A345954.P8499624842325801078

namespace A345954

/-- `ogf(x^3/(1-9x+30x^2-44x^3+24x^4))` -/
def P8499624842325801078.Spec : Prop :=
  ∀ n, P8499624842325801078.a n = A345954 n

end A345954

/-! ## A345954.P11139857757446842356

`∑{#}[n, C(n, #)*A002662(#)]`
-/

namespace A345954.P11139857757446842356
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A002662 k

end

end A345954.P11139857757446842356

namespace A345954

/-- `∑{#}[n, C(n, #)*A002662(#)]` -/
def P11139857757446842356.Spec : Prop :=
  ∀ n, P11139857757446842356.a n = A345954 n

end A345954

/-! ## A345954.P5325093544506091378

`∑[A025192(n)-A190050(n)]`
-/

namespace A345954.P5325093544506091378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025192 n - A190050 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345954.P5325093544506091378

namespace A345954

/-- `∑[A025192(n)-A190050(n)]` -/
def P5325093544506091378.Spec : Prop :=
  ∀ n, P5325093544506091378.a n = A345954 n

end A345954

/-! ## A345954.P6363622757389548604

`Δ[A003462(n)-A081908(n)]`
-/

namespace A345954.P6363622757389548604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 n - A081908 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A345954.P6363622757389548604

namespace A345954

/-- `Δ[A003462(n)-A081908(n)]` -/
def P6363622757389548604.Spec : Prop :=
  ∀ n, P6363622757389548604.a n = A345954 n

end A345954

/-! ## A345954.P5744203496928149657

`Δ[A007051(n)-A081908(n)]`
-/

namespace A345954.P5744203496928149657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007051 n - A081908 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A345954.P5744203496928149657

namespace A345954

/-- `Δ[A007051(n)-A081908(n)]` -/
def P5744203496928149657.Spec : Prop :=
  ∀ n, P5744203496928149657.a n = A345954 n

end A345954

/-! ## A345954.P11979029374151435548

`Δ[A124302(n+1)-A081908(n)]`
-/

namespace A345954.P11979029374151435548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124302 (n + 1) - A081908 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A345954.P11979029374151435548

namespace A345954

/-- `Δ[A124302(n+1)-A081908(n)]` -/
def P11979029374151435548.Spec : Prop :=
  ∀ n, P11979029374151435548.a n = A345954 n

end A345954

/-! ## A345954.P13622087821977910004

`∑{#}[n, (-1)^(n-#)*C(n, #)*A384415(#)]`
-/

namespace A345954.P13622087821977910004
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A384415 k : ℚ)

end

end A345954.P13622087821977910004

namespace A345954

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A384415(#)]` -/
def P13622087821977910004.Spec : Prop :=
  ∀ n, P13622087821977910004.a n = (A345954 n : ℚ)

end A345954

/-!
# A345955: Number of isomorphism classes of indecomposable Fano Bott manifolds of complex dimension n.

The programs for A345955, there is no canonical definition to state claims against.
-/

/-! ## A345955.P7798491457720267655

`A214701(or(n, A025235(n)))`
-/

namespace A345955.P7798491457720267655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214701 (Int.lor (n : ℤ) (A025235 n)).toNat

end

end A345955.P7798491457720267655

/-! ## A345955.P11669640684546670573

`A111854(or(A046974(n), A289780(n)))`
-/

namespace A345955.P11669640684546670573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111854 (Int.lor (A046974 n) (A289780 n)).toNat

end

end A345955.P11669640684546670573

/-! ## A345955.P11157669541974602258

`A061017(A150148(n))-A183096(n+1)`
-/

namespace A345955.P11157669541974602258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061017 (A150148 n).toNat - A183096 (n + 1)

end

end A345955.P11157669541974602258

/-! ## A345955.P17842688133063774469

`A061017(A150148(n))+1-A073180(n+1)`
-/

namespace A345955.P17842688133063774469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061017 (A150148 n).toNat + (1 - A073180 (n + 1))

end

end A345955.P17842688133063774469

/-!
# A345957: Number of divisors of n with exactly half as many prime factors as n, counting multiplicity.

The programs for A345957, there is no canonical definition to state claims against.
-/

/-! ## A345957.P3371494225331777359

`A065043(n+1)*A096825(n+1)`
-/

namespace A345957.P3371494225331777359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065043 (n + 1) * A096825 (n + 1)

end

end A345957.P3371494225331777359

/-! ## A345957.P13036549196608292471

`log2(A007421(n+1))*A096825(n+1)`
-/

namespace A345957.P13036549196608292471
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A007421 (n + 1) : ℝ) * (A096825 (n + 1) : ℝ)

end

end A345957.P13036549196608292471

/-! ## A345957.P4820693294649642622

`C(A096825(n+1), A209634(A061142(n+1)))`
-/

namespace A345957.P4820693294649642622
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A096825 (n + 1)).toNat (A209634 (A061142 (n + 1)).toNat).toNat

end

end A345957.P4820693294649642622

/-! ## A345957.P8130150984990780777

`A023416(gcd(2, ∑{e}[n+1, #])^A096825(n+1))`
-/

namespace A345957.P8130150984990780777
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 (SequenceMachineLib.roundAway ((Nat.gcd 2 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℚ) ^ (A096825 (n + 1) : ℤ))).toNat

end

end A345957.P8130150984990780777

/-! ## A345957.P4542805429464298755

`A320655((n+1)*∏{p}[n+1, #]*∏{p}[n+1, #])`
-/

namespace A345957.P4542805429464298755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320655 ((n + 1) * (∏ p ∈ Nat.primeFactors (f1 n), p) * (∏ p ∈ Nat.primeFactors (f2 n), p))

end

end A345957.P4542805429464298755

/-!
# A345958: Numbers whose prime indices have reverse-alternating sum 1.

The programs for A345958, the canonical program `A345958.P4294255501086429643` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345958 has offset 1).

The definition of A345958 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 311 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A345958.P1838604189778534957

`filter[A349151(n+1), A049240(#)]`
-/

namespace A345958.P1838604189778534957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349151 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A049240 (f1 j).toNat = 1) n)

end

end A345958.P1838604189778534957

namespace A345958

/-- `filter[A349151(n+1), A049240(#)]` -/
def P1838604189778534957.Spec : Prop :=
  ∀ n, P1838604189778534957.a n = A345958 (n + 1)

end A345958

/-! ## A345958.P4294255501086429643

`eq[1, A344616(n+1)]+1`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A345958

/-- `eq[1, A344616(n+1)]+1` -/
def P4294255501086429643.Spec : Prop :=
  ∀ n, (P4294255501086429643.a n : ℤ) = A345958 (n + 1)

theorem P4294255501086429643.correct : P4294255501086429643.Spec := by
  intro n
  simp only [A345958, Nat.add_sub_cancel]

end A345958

/-! ## A345958.P11164360312639348765

`eq[2, A043531(a(A344616(n)))]` with `a(0)=1, a(1)=7`
-/

namespace A345958.P11164360312639348765
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 7] fun n f2 =>
  A043531 (f2 (A344616 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345958.P11164360312639348765

namespace A345958

/-- `eq[2, A043531(a(A344616(n)))]` -/
def P11164360312639348765.Spec : Prop :=
  ∀ n, (P11164360312639348765.a n : ℤ) = A345958 (n + 1)

end A345958

/-! ## A345958.P3471376977288294965

`eq[2, A084127(a(A344616(n)))]` with `a(0)=7, a(1)=1`
-/

namespace A345958.P3471376977288294965
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [7, 1] fun n f2 =>
  A084127 (f2 (A344616 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345958.P3471376977288294965

namespace A345958

/-- `eq[2, A084127(a(A344616(n)))]` -/
def P3471376977288294965.Spec : Prop :=
  ∀ n, (P3471376977288294965.a n : ℤ) = A345958 (n + 1)

end A345958

/-! ## A345958.P1361943317517413010

`∩[A300063(n+1), A349151(n+1)]`
-/

namespace A345958.P1361943317517413010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300063 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349151 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345958.P1361943317517413010

namespace A345958

/-- `∩[A300063(n+1), A349151(n+1)]` -/
def P1361943317517413010.Spec : Prop :=
  ∀ n, (P1361943317517413010.a n : ℤ) = A345958 (n + 1)

end A345958

/-! ## A345958.P4554627870985554519

`eq[1, abs(A316524(n+1))]+1`
-/

namespace A345958.P4554627870985554519
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A316524 (n + 1)|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A345958.P4554627870985554519

namespace A345958

/-- `eq[1, abs(A316524(n+1))]+1` -/
def P4554627870985554519.Spec : Prop :=
  ∀ n, (P4554627870985554519.a n : ℤ) = A345958 (n + 1)

end A345958

/-! ## A345958.P14240524736858301419

`eq[2, A000040(a(A344616(n)))]` with `a(0)=4, a(1)=1`
-/

namespace A345958.P14240524736858301419
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 1] fun n f2 =>
  A000040 (f2 (A344616 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345958.P14240524736858301419

namespace A345958

/-- `eq[2, A000040(a(A344616(n)))]` -/
def P14240524736858301419.Spec : Prop :=
  ∀ n, (P14240524736858301419.a n : ℤ) = A345958 (n + 1)

end A345958

/-! ## A345958.P6435875144226646114

`∩[A349151(n+1), A371731(n+1)]`
-/

namespace A345958.P6435875144226646114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349151 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371731 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345958.P6435875144226646114

namespace A345958

/-- `∩[A349151(n+1), A371731(n+1)]` -/
def P6435875144226646114.Spec : Prop :=
  ∀ n, (P6435875144226646114.a n : ℤ) = A345958 (n + 1)

end A345958

/-! ## A345958.P553463410609167281

`∩[A092206(n+1), A349151(n+1)]`
-/

namespace A345958.P553463410609167281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092206 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349151 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345958.P553463410609167281

namespace A345958

/-- `∩[A092206(n+1), A349151(n+1)]` -/
def P553463410609167281.Spec : Prop :=
  ∀ n, (P553463410609167281.a n : ℤ) = A345958 (n + 1)

end A345958

/-! ## A345958.P2923813917165641092

`∩[A000037(n+1), A349151(n+1)]`
-/

namespace A345958.P2923813917165641092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000037 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349151 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345958.P2923813917165641092

namespace A345958

/-- `∩[A000037(n+1), A349151(n+1)]` -/
def P2923813917165641092.Spec : Prop :=
  ∀ n, (P2923813917165641092.a n : ℤ) = A345958 (n + 1)

end A345958

/-! ## A345958.P13484236938449692281

`eq[1, A344616(A028310(n))]`
-/

namespace A345958.P13484236938449692281
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344616 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345958.P13484236938449692281

namespace A345958

/-- `eq[1, A344616(A028310(n))]` -/
def P13484236938449692281.Spec : Prop :=
  ∀ n, (P13484236938449692281.a n : ℤ) = A345958 (n + 1)

end A345958

/-! ## A345958.P12053909190801194761

`A020725(eq[1, A344616(n+1)])`
-/

namespace A345958.P12053909190801194761
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344616 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A345958.P12053909190801194761

namespace A345958

/-- `A020725(eq[1, A344616(n+1)])` -/
def P12053909190801194761.Spec : Prop :=
  ∀ n, P12053909190801194761.a n = A345958 (n + 1)

end A345958

/-! ## A345958.P15890110652438490579

`filter[A349151(n+1), A267594(#)]`
-/

namespace A345958.P15890110652438490579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349151 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267594 (f1 j).toNat = 1) n)

end

end A345958.P15890110652438490579

namespace A345958

/-- `filter[A349151(n+1), A267594(#)]` -/
def P15890110652438490579.Spec : Prop :=
  ∀ n, P15890110652438490579.a n = A345958 (n + 1)

end A345958

/-! ## A345958.P12408281760078029427

`filter[A349151(n+1), A267635(#)]`
-/

namespace A345958.P12408281760078029427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349151 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267635 (f1 j).toNat = 1) n)

end

end A345958.P12408281760078029427

namespace A345958

/-- `filter[A349151(n+1), A267635(#)]` -/
def P12408281760078029427.Spec : Prop :=
  ∀ n, P12408281760078029427.a n = A345958 (n + 1)

end A345958

/-! ## A345958.P9407407557734274516

`eq[1, A344616(A008574(n))]`
-/

namespace A345958.P9407407557734274516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344616 (A008574 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345958.P9407407557734274516

namespace A345958

/-- `eq[1, A344616(A008574(n))]` -/
def P9407407557734274516.Spec : Prop :=
  ∀ n, (P9407407557734274516.a n : ℤ) = A345958 (n + 1)

end A345958

/-! ## A345958.P10224842718865773420

`eq[1, A316524(A316571(2*n+1))²]`
-/

namespace A345958.P10224842718865773420
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316524 (A316571 (2 * n + 1)).toNat ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345958.P10224842718865773420

namespace A345958

/-- `eq[1, A316524(A316571(2*n+1))²]` -/
def P10224842718865773420.Spec : Prop :=
  ∀ n, (P10224842718865773420.a n : ℤ) = A345958 (n + 1)

end A345958

/-!
# A345959: Numbers whose prime indices have alternating sum -1.

The programs for A345959, the canonical program `A345959.P10384830029592286948` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345959 has offset 1).

The definition of A345959 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 416 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A345959.P10384830029592286948

`filter[A345958(1+n), A065043(#)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A345959

/-- `filter[A345958(1+n), A065043(#)]` -/
def P10384830029592286948.Spec : Prop :=
  ∀ n, P10384830029592286948.a n = A345959 (n + 1)

theorem P10384830029592286948.correct : P10384830029592286948.Spec := by
  intro n
  simp only [A345959, Nat.add_sub_cancel]

end A345959

/-! ## A345959.P17809087032241412062

`filter[A345958(n+1), A353669(#)]`
-/

namespace A345959.P17809087032241412062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345958 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353669 (f1 j).toNat = 1) n)

end

end A345959.P17809087032241412062

namespace A345959

/-- `filter[A345958(n+1), A353669(#)]` -/
def P17809087032241412062.Spec : Prop :=
  ∀ n, P17809087032241412062.a n = A345959 (n + 1)

end A345959

/-! ## A345959.P3609896483090482673

`filter[A349151(n+1), A353669(#)]`
-/

namespace A345959.P3609896483090482673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349151 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353669 (f1 j).toNat = 1) n)

end

end A345959.P3609896483090482673

namespace A345959

/-- `filter[A349151(n+1), A353669(#)]` -/
def P3609896483090482673.Spec : Prop :=
  ∀ n, P3609896483090482673.a n = A345959 (n + 1)

end A345959

/-! ## A345959.P12002796632374485348

`eq[3, A335424(n+1)]+1`
-/

namespace A345959.P12002796632374485348
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335424 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A345959.P12002796632374485348

namespace A345959

/-- `eq[3, A335424(n+1)]+1` -/
def P12002796632374485348.Spec : Prop :=
  ∀ n, (P12002796632374485348.a n : ℤ) = A345959 (n + 1)

end A345959

/-! ## A345959.P7702021180020139145

`∩[A341448(n+1), A345958(n+1)]`
-/

namespace A345959.P7702021180020139145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341448 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345958 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345959.P7702021180020139145

namespace A345959

/-- `∩[A341448(n+1), A345958(n+1)]` -/
def P7702021180020139145.Spec : Prop :=
  ∀ n, (P7702021180020139145.a n : ℤ) = A345959 (n + 1)

end A345959

/-! ## A345959.P7652025299073068475

`∩[A341448(n+1), A349151(n+1)]`
-/

namespace A345959.P7652025299073068475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341448 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349151 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345959.P7652025299073068475

namespace A345959

/-- `∩[A341448(n+1), A349151(n+1)]` -/
def P7652025299073068475.Spec : Prop :=
  ∀ n, (P7652025299073068475.a n : ℤ) = A345959 (n + 1)

end A345959

/-! ## A345959.P1322003489222180715

`∩[A119899(n+1), A345958(n+1)]`
-/

namespace A345959.P1322003489222180715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119899 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345958 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345959.P1322003489222180715

namespace A345959

/-- `∩[A119899(n+1), A345958(n+1)]` -/
def P1322003489222180715.Spec : Prop :=
  ∀ n, (P1322003489222180715.a n : ℤ) = A345959 (n + 1)

end A345959

/-! ## A345959.P4913474745519995395

`∩[A119899(n+1), A349151(n+1)]`
-/

namespace A345959.P4913474745519995395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119899 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349151 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345959.P4913474745519995395

namespace A345959

/-- `∩[A119899(n+1), A349151(n+1)]` -/
def P4913474745519995395.Spec : Prop :=
  ∀ n, (P4913474745519995395.a n : ℤ) = A345959 (n + 1)

end A345959

/-! ## A345959.P7008192705542535149

`∩[A028260(n+1), A345958(n+1)]`
-/

namespace A345959.P7008192705542535149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028260 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345958 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345959.P7008192705542535149

namespace A345959

/-- `∩[A028260(n+1), A345958(n+1)]` -/
def P7008192705542535149.Spec : Prop :=
  ∀ n, (P7008192705542535149.a n : ℤ) = A345959 (n + 1)

end A345959

/-! ## A345959.P12176839997554673560

`eq[2, 1-A316524(n+1)]+1`
-/

namespace A345959.P12176839997554673560
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A316524 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A345959.P12176839997554673560

namespace A345959

/-- `eq[2, 1-A316524(n+1)]+1` -/
def P12176839997554673560.Spec : Prop :=
  ∀ n, (P12176839997554673560.a n : ℤ) = A345959 (n + 1)

end A345959

/-! ## A345959.P4381266357379397600

`∩[A119847(n+1), A345958(n+1)]`
-/

namespace A345959.P4381266357379397600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119847 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345958 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345959.P4381266357379397600

namespace A345959

/-- `∩[A119847(n+1), A345958(n+1)]` -/
def P4381266357379397600.Spec : Prop :=
  ∀ n, (P4381266357379397600.a n : ℤ) = A345959 (n + 1)

end A345959

/-! ## A345959.P15692502984023485822

`∩[A119847(n+1), A349151(n+1)]`
-/

namespace A345959.P15692502984023485822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119847 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349151 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345959.P15692502984023485822

namespace A345959

/-- `∩[A119847(n+1), A349151(n+1)]` -/
def P15692502984023485822.Spec : Prop :=
  ∀ n, (P15692502984023485822.a n : ℤ) = A345959 (n + 1)

end A345959

/-! ## A345959.P17147422519250762344

`∩[A229153(n+1), A345958(n+1)]`
-/

namespace A345959.P17147422519250762344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229153 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345958 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345959.P17147422519250762344

namespace A345959

/-- `∩[A229153(n+1), A345958(n+1)]` -/
def P17147422519250762344.Spec : Prop :=
  ∀ n, (P17147422519250762344.a n : ℤ) = A345959 (n + 1)

end A345959

/-! ## A345959.P4576502312978288259

`∩[A229153(n+1), A349151(n+1)]`
-/

namespace A345959.P4576502312978288259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229153 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349151 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345959.P4576502312978288259

namespace A345959

/-- `∩[A229153(n+1), A349151(n+1)]` -/
def P4576502312978288259.Spec : Prop :=
  ∀ n, (P4576502312978288259.a n : ℤ) = A345959 (n + 1)

end A345959

/-! ## A345959.P16857453555838715816

`∩[A233182(n+1), A345958(n+1)]`
-/

namespace A345959.P16857453555838715816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233182 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345958 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345959.P16857453555838715816

namespace A345959

/-- `∩[A233182(n+1), A345958(n+1)]` -/
def P16857453555838715816.Spec : Prop :=
  ∀ n, (P16857453555838715816.a n : ℤ) = A345959 (n + 1)

end A345959

/-! ## A345959.P1149503854469572614

`∩[A248150(n+1), A345958(n+1)]`
-/

namespace A345959.P1149503854469572614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248150 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345958 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345959.P1149503854469572614

namespace A345959

/-- `∩[A248150(n+1), A345958(n+1)]` -/
def P1149503854469572614.Spec : Prop :=
  ∀ n, (P1149503854469572614.a n : ℤ) = A345959 (n + 1)

end A345959

/-! ## A345959.P14920055059372239448

`∩[A248150(n+1), A349151(n+1)]`
-/

namespace A345959.P14920055059372239448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248150 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349151 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345959.P14920055059372239448

namespace A345959

/-- `∩[A248150(n+1), A349151(n+1)]` -/
def P14920055059372239448.Spec : Prop :=
  ∀ n, (P14920055059372239448.a n : ℤ) = A345959 (n + 1)

end A345959

/-! ## A345959.P12965008929159064552

`∩[A028983(n+1), A345958(n+1)]`
-/

namespace A345959.P12965008929159064552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028983 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345958 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345959.P12965008929159064552

namespace A345959

/-- `∩[A028983(n+1), A345958(n+1)]` -/
def P12965008929159064552.Spec : Prop :=
  ∀ n, (P12965008929159064552.a n : ℤ) = A345959 (n + 1)

end A345959

/-! ## A345959.P14510817274615322837

`∩[A028983(n+1), A349151(n+1)]`
-/

namespace A345959.P14510817274615322837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028983 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349151 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345959.P14510817274615322837

namespace A345959

/-- `∩[A028983(n+1), A349151(n+1)]` -/
def P14510817274615322837.Spec : Prop :=
  ∀ n, (P14510817274615322837.a n : ℤ) = A345959 (n + 1)

end A345959

/-! ## A345959.P17712697135304754538

`eq[3, A335424(A008574(n))]`
-/

namespace A345959.P17712697135304754538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335424 (A008574 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345959.P17712697135304754538

namespace A345959

/-- `eq[3, A335424(A008574(n))]` -/
def P17712697135304754538.Spec : Prop :=
  ∀ n, (P17712697135304754538.a n : ℤ) = A345959 (n + 1)

end A345959

/-!
# A345960: Numbers whose prime indices have alternating sum 2.

The programs for A345960, there is no canonical definition to state claims against.
-/

/-! ## A345960.P12521123547648801683

`filter[A345961(n+1), A066829(#)]`
-/

namespace A345960.P12521123547648801683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345961 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066829 (f1 j).toNat = 1) n)

end

end A345960.P12521123547648801683

/-! ## A345960.P16029880736854375326

`∩[A026422(n+1), A345961(n+1)]`
-/

namespace A345960.P16029880736854375326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026422 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345961 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345960.P16029880736854375326

/-! ## A345960.P832023062194439371

`∩[A026424(n+1), A345961(n+1)]`
-/

namespace A345960.P832023062194439371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026424 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345961 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345960.P832023062194439371

/-! ## A345960.P7252707755731615920

`∩[A345961(n+1), A347465(n+1)]`
-/

namespace A345960.P7252707755731615920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345961 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347465 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345960.P7252707755731615920

/-! ## A345960.P16860499653773964693

`∩[A344609(n+1), A345961(n+1)]`
-/

namespace A345960.P16860499653773964693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344609 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345961 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345960.P16860499653773964693

/-! ## A345960.P7093271144449922712

`eq[2, A316524(n+1)]+1`
-/

namespace A345960.P7093271144449922712
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316524 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A345960.P7093271144449922712

/-! ## A345960.P14558599770700911251

`eq[3, A335424(A004277(n))]`
-/

namespace A345960.P14558599770700911251
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335424 (A004277 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345960.P14558599770700911251

/-! ## A345960.P8530347117009537901

`eq[3, A335424(A022144(n))]`
-/

namespace A345960.P8530347117009537901
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335424 (A022144 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345960.P8530347117009537901

/-! ## A345960.P8161759477794553779

`eq[3, A335424(A008574(2*n))]`
-/

namespace A345960.P8161759477794553779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335424 (A008574 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345960.P8161759477794553779

/-! ## A345960.P6849186821697732916

`eq[A008836(2*(n+1)), A344616(2*(n+1))]+1`
-/

namespace A345960.P6849186821697732916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344616 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A345960.P6849186821697732916

/-!
# A345961: Numbers whose prime indices have reverse-alternating sum 2.

The programs for A345961, there is no canonical definition to state claims against.
-/

/-! ## A345961.P6882931658880062344

`∪[A345960(n+1), A345962(n+1)]`
-/

namespace A345961.P6882931658880062344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345960 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345962 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A345961.P6882931658880062344

/-! ## A345961.P15610581827653911778

`eq[2, A344616(n+1)]+1`
-/

namespace A345961.P15610581827653911778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344616 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A345961.P15610581827653911778

/-! ## A345961.P10332804986239349397

`A344180(eq[2, A344616(A344180(n))])`
-/

namespace A345961.P10332804986239349397
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344616 (A344180 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A345961.P10332804986239349397

/-! ## A345961.P4581546128712319117

`eq[2, abs(A316524(n+1))]+1`
-/

namespace A345961.P4581546128712319117
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A316524 (n + 1)|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A345961.P4581546128712319117

/-! ## A345961.P13096912393420754535

`eq[2, A344616(A028310(n))]`
-/

namespace A345961.P13096912393420754535
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344616 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345961.P13096912393420754535

/-! ## A345961.P5950163408732582098

`A020725(eq[2, A344616(n+1)])`
-/

namespace A345961.P5950163408732582098
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344616 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A345961.P5950163408732582098

/-! ## A345961.P8335284372039401569

`A065475(eq[2, A344616(n+1)])`
-/

namespace A345961.P8335284372039401569
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344616 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A345961.P8335284372039401569

/-! ## A345961.P6356847249066505352

`A153152(eq[2, A344616(n+1)])`
-/

namespace A345961.P6356847249066505352
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344616 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A345961.P6356847249066505352

/-! ## A345961.P7555042767656629606

`eq[2, A344616(A008574(n))]`
-/

namespace A345961.P7555042767656629606
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344616 (A008574 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345961.P7555042767656629606

/-! ## A345961.P18052191120076771998

`eq[2, A344616(A233583(n+1))]`
-/

namespace A345961.P18052191120076771998
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344616 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345961.P18052191120076771998

/-!
# A345962: Numbers whose prime indices have alternating sum -2.

The programs for A345962, there is no canonical definition to state claims against.
-/

/-! ## A345962.P10187201111407191807

`∩[A340784(n+1), A345961(n+1)]`
-/

namespace A345962.P10187201111407191807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340784 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345961 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345962.P10187201111407191807

/-! ## A345962.P867506619017988160

`filter[A345961(n+1), A065043(#)]`
-/

namespace A345962.P867506619017988160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345961 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A065043 (f1 j).toNat = 1) n)

end

end A345962.P867506619017988160

/-! ## A345962.P10662812830351076010

`filter[A345961(n+1), A353331(#)]`
-/

namespace A345962.P10662812830351076010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345961 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353331 (f1 j).toNat = 1) n)

end

end A345962.P10662812830351076010

/-! ## A345962.P4025011034637701382

`filter[A345961(n+1), A353669(#)]`
-/

namespace A345962.P4025011034637701382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345961 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353669 (f1 j).toNat = 1) n)

end

end A345962.P4025011034637701382

/-! ## A345962.P86723929221975702

`∩[A322014(n+1), A345961(n+1)]`
-/

namespace A345962.P86723929221975702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322014 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345961 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345962.P86723929221975702

/-! ## A345962.P3439118194589363081

`∩[A119899(n+1), A345961(n+1)]`
-/

namespace A345962.P3439118194589363081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119899 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345961 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345962.P3439118194589363081

/-! ## A345962.P13691683764309137852

`∩[A028260(n+1), A345961(n+1)]`
-/

namespace A345962.P13691683764309137852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028260 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345961 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345962.P13691683764309137852

/-! ## A345962.P4752390845508979461

`∩[A345961(n+1), A347450(n+1)]`
-/

namespace A345962.P4752390845508979461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345961 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347450 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A345962.P4752390845508979461

/-! ## A345962.P15936014815436873914

`eq[-2, A316524(round(acot(n)+n))]`
-/

namespace A345962.P15936014815436873914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316524 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345962.P15936014815436873914

/-! ## A345962.P2965746579015718916

`eq[-2, A316524(n+1)]+1`
-/

namespace A345962.P2965746579015718916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316524 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A345962.P2965746579015718916

/-! ## A345962.P17920559927860386623

`eq[-2, A316524(abs(A024000(n))+1)]`
-/

namespace A345962.P17920559927860386623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316524 (|A024000 n| + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345962.P17920559927860386623

/-! ## A345962.P13028890755923317862

`eq[3, A316524(A316571(n+1))]`
-/

namespace A345962.P13028890755923317862
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316524 (A316571 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345962.P13028890755923317862

/-!
# A345963: a(n) = (q^2-q+1)/3 where q = 2^(2*n+1) = A004171(n).

The programs for A345963, the canonical program `A345963.P4851418404866805004` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345963 has offset 0).

The definition of A345963 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A345963.P4851418404866805004

`ogf((1-2x+16x^2)/(1-21x+84x^2-64x^3))`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A345963

/-- `ogf((1-2x+16x^2)/(1-21x+84x^2-64x^3))` -/
def P4851418404866805004.Spec : Prop :=
  ∀ n, P4851418404866805004.a n = A345963 n

theorem P4851418404866805004.correct : P4851418404866805004.Spec := by
  intro n
  simp only [A345963]

end A345963

/-! ## A345963.P14092494992791698507

`(2^(4*n+2)-2^(2*n+1)+1)/3`
-/

namespace A345963.P14092494992791698507
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ (4 * n + 2) : ℤ) - (2 ^ (2 * n + 1) : ℤ) + 1 : ℚ) / 3

end

end A345963.P14092494992791698507

namespace A345963

/-- `(2^(4*n+2)-2^(2*n+1)+1)/3` -/
def P14092494992791698507.Spec : Prop :=
  ∀ n, P14092494992791698507.a n = (A345963 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14092494992791698507.correct : P14092494992791698507.Spec := by
  sequence_tactic Tactics.generating_function [A345963] [A345963.P14092494992791698507.a, A345963.P4851418404866805004.a] [] {numerator := [1, -2, 16], denominator := [1, -21, 84, -64], expansion := "canonical", features := ["zpow"]}

end A345963

/-! ## A345963.P13266901557092027863

`(4^n)²+4*a(n-1)-1` with `a(0)=1`
-/

namespace A345963.P13266901557092027863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((4 ^ n) ^ 2 : ℤ) + (4 * a (n - 1) - 1)

end

end A345963.P13266901557092027863

namespace A345963

/-- `(4^n)²+4*a(n-1)-1` -/
def P13266901557092027863.Spec : Prop :=
  ∀ n, P13266901557092027863.a n = A345963 n

/-- Found by the tactic `generating_function`. -/
theorem P13266901557092027863.correct : P13266901557092027863.Spec := by
  sequence_tactic Tactics.generating_function [A345963] [A345963.P13266901557092027863.a, A345963.P4851418404866805004.a] [] {numerator := [1, -2, 16], denominator := [1, -21, 84, -64], expansion := "canonical", seeds := 1, shifts := [1], features := []}

end A345963

/-! ## A345963.P13900397300783008913

`or(4*a(n-1), (4^n)²)-1` with `a(0)=1`
-/

namespace A345963.P13900397300783008913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (4 * a (n - 1)) ((4 ^ n) ^ 2 : ℤ) - 1

end

end A345963.P13900397300783008913

namespace A345963

/-- `or(4*a(n-1), (4^n)²)-1` -/
def P13900397300783008913.Spec : Prop :=
  ∀ n, P13900397300783008913.a n = A345963 n

end A345963

/-! ## A345963.P3940031615068665787

`xor(4*a(n-1), (4^n)²)-1` with `a(0)=1`
-/

namespace A345963.P3940031615068665787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor (4 * a (n - 1)) ((4 ^ n) ^ 2 : ℤ) - 1

end

end A345963.P3940031615068665787

namespace A345963

/-- `xor(4*a(n-1), (4^n)²)-1` -/
def P3940031615068665787.Spec : Prop :=
  ∀ n, P3940031615068665787.a n = A345963 n

end A345963

/-! ## A345963.P11533601332015308089

`A129362(4*n)`
-/

namespace A345963.P11533601332015308089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129362 (4 * n)

end

end A345963.P11533601332015308089

namespace A345963

/-- `A129362(4*n)` -/
def P11533601332015308089.Spec : Prop :=
  ∀ n, P11533601332015308089.a n = A345963 n

end A345963

/-! ## A345963.P3661406885610103690

`A245489(Δ[n²])`
-/

namespace A345963.P3661406885610103690
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245489 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A345963.P3661406885610103690

namespace A345963

/-- `A245489(Δ[n²])` -/
def P3661406885610103690.Spec : Prop :=
  ∀ n, P3661406885610103690.a n = A345963 n

end A345963

/-! ## A345963.P1148943222672440153

`∑[A084213(2*n)]`
-/

namespace A345963.P1148943222672440153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084213 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345963.P1148943222672440153

namespace A345963

/-- `∑[A084213(2*n)]` -/
def P1148943222672440153.Spec : Prop :=
  ∀ n, P1148943222672440153.a n = A345963 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1148943222672440153.correct : P1148943222672440153.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A345963] [A345963.P1148943222672440153.f1, A345963.P1148943222672440153.a, A345963.P4851418404866805004.a] [A084213, A084213.P2700035328788463105.a]

end A345963

/-! ## A345963.P7193254198281461947

`A279260(2*n)+1`
-/

namespace A345963.P7193254198281461947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279260 (2 * n) + 1

end

end A345963.P7193254198281461947

namespace A345963

/-- `A279260(2*n)+1` -/
def P7193254198281461947.Spec : Prop :=
  ∀ n, P7193254198281461947.a n = A345963 n

end A345963

/-! ## A345963.P17187196864948050970

`A166984(n)-A002450(n)`
-/

namespace A345963.P17187196864948050970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166984 n - A002450 n

end

end A345963.P17187196864948050970

namespace A345963

/-- `A166984(n)-A002450(n)` -/
def P17187196864948050970.Spec : Prop :=
  ∀ n, P17187196864948050970.a n = A345963 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17187196864948050970.correct : P17187196864948050970.Spec := by
  sequence_tactic Tactics.common_recurrence [A345963] [A345963.P17187196864948050970.a, A345963.P4851418404866805004.a] [A002450, A002450.P11965591501849022414.a, A166984, A166984.P6059212659561488054.a] {expansion := "canonical", numerator := [1, -2, 16], denominator := [1, -21, 84, -64], common := [1, -21, 84, -64], part := [1, -21, 84, -64], cofactor := [1], base := 3, partial_sum := 0, terms := [[[0, 0], [1, -5, 4], [1, -16], 0, 0, [2, 1, 2]], [[0, 0], [1, -20, 64], [1, -1], 0, 0, [2, 1, 2]]]}

end A345963

/-!
# A345964: At digit-position a(n) in the sequence starts the sum a(n) + 1. This is the lexicographically earliest sequence of distinct positive terms with this property. See the Comments section for more explanations.

The programs for A345964, there is no canonical definition to state claims against.
-/

/-! ## A345964.P13151890765757950471

`(n+2)^2^C(n, 8)`
-/

namespace A345964.P13151890765757950471
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2 ^ Nat.choose n 8

end

end A345964.P13151890765757950471

/-! ## A345964.P14916117295664981974

`(n+2)^∏{e}[1-(n+1)!, #]`
-/

namespace A345964.P14916117295664981974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Nat.factorial (n + 1) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ (∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)

end

end A345964.P14916117295664981974

/-! ## A345964.P7528367336094421049

`∑[A205295(2*n)+1]`
-/

namespace A345964.P7528367336094421049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205295 (2 * n) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345964.P7528367336094421049

/-! ## A345964.P492124535485560811

`(n+2)^A059053(n)!`
-/

namespace A345964.P492124535485560811
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ Nat.factorial (A059053 n).toNat

end

end A345964.P492124535485560811

/-! ## A345964.P8736676136689839512

`(n+2)^A179957(n)!`
-/

namespace A345964.P8736676136689839512
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ Nat.factorial (A179957 n).toNat

end

end A345964.P8736676136689839512

/-!
# A345965: a(1) = 1; for n>1, a(n) = phi(n) + a(n/p) where p is the least prime divisor of n.

The programs for A345965, there is no canonical definition to state claims against.
-/

/-! ## A345965.P18420041382550803270

`A000010(1+n)+a(A089196(n))` with `a(0)=1`
-/

namespace A345965.P18420041382550803270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000010 (1 + n) + a (A089196 n).toNat

end

end A345965.P18420041382550803270

/-! ## A345965.P15018341994965154283

`A109606(1+n)+a(A089196(n))+1` with `a(0)=1`
-/

namespace A345965.P15018341994965154283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A109606 (1 + n) + (a (A089196 n).toNat + 1)

end

end A345965.P15018341994965154283

/-! ## A345965.P8372814729182348844

`A000010(n+1)+a(A032742(n+1)-1)` with `a(0)=1`
-/

namespace A345965.P8372814729182348844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000010 (n + 1) + a (A032742 (n + 1) - 1).toNat

end

end A345965.P8372814729182348844

/-! ## A345965.P7119909760220040325

`A000010(n+1)+a(floor(n/A020639(n+1)))` with `a(0)=1`
-/

namespace A345965.P7119909760220040325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000010 (n + 1) + a ⌊(n : ℚ) / (A020639 (n + 1) : ℚ)⌋.toNat

end

end A345965.P7119909760220040325

/-! ## A345965.P6859651111287306548

`a(n-A060681(n+1))+A005728(n+1)-A005728(n)` with `a(0)=1`
-/

namespace A345965.P6859651111287306548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a ((n : ℤ) - A060681 (n + 1)).toNat + (A005728 (n + 1) - A005728 n)

end

end A345965.P6859651111287306548

/-!
# A345966: The succession of nonprime and prime terms is kept when you consider the sequence formed by the successive sums a(n) + a(n+1). This is the lexicographically earliest sequence of distinct positive terms with this property.

The programs for A345966, there is no canonical definition to state claims against.
-/

/-! ## A345966.P17921005926078420496

`A072794(A084493(n+1)%A050682(n+1))`
-/

namespace A345966.P17921005926078420496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072794 (Int.tmod (A084493 (n + 1)) (A050682 (n + 1))).toNat

end

end A345966.P17921005926078420496

/-! ## A345966.P16914914268948180220

`A072794(A084493(n+1))%A005496(3*n+4)`
-/

namespace A345966.P16914914268948180220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072794 (A084493 (n + 1)).toNat) (A005496 (3 * n + 4))

end

end A345966.P16914914268948180220

/-!
# A345967: Lexicographically first sequence of distinct positive integers such that the alternating partial sums p(n) = Sum_{k=1..n} -(-1)^k a(k), n >= 1, are distinct positive integers.

The programs for A345967, there is no canonical definition to state claims against.
-/

/-! ## A345967.P11013615756921710450

`abs(Δ[A343611(n)])`
-/

namespace A345967.P11013615756921710450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343611 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A345967.P11013615756921710450

/-! ## A345967.P7169381801824906263

`A000188(Δ[A343611(n)]²)`
-/

namespace A345967.P7169381801824906263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343611 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 ((f1 (n + 1) - f1 n) ^ 2).toNat

end

end A345967.P7169381801824906263

/-! ## A345967.P5832722864011253525

`A000196(Δ[A343611(n)]²)`
-/

namespace A345967.P5832722864011253525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343611 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 ((f1 (n + 1) - f1 n) ^ 2).toNat

end

end A345967.P5832722864011253525

/-! ## A345967.P12210761898824682837

`A004739(Δ[A343611(n)]²)`
-/

namespace A345967.P12210761898824682837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343611 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004739 ((f1 (n + 1) - f1 n) ^ 2).toNat

end

end A345967.P12210761898824682837

/-! ## A345967.P6240151482574561082

`Δ[A343611(n)]*A033999(n)`
-/

namespace A345967.P6240151482574561082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343611 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A033999 n

end

end A345967.P6240151482574561082

/-! ## A345967.P15790432861567771399

`gcd(Δ[A343611(n)], A000038(n))`
-/

namespace A345967.P15790432861567771399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343611 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A000038 n)

end

end A345967.P15790432861567771399

/-! ## A345967.P7459248218027127151

`∑{d}[Δ[A343611(n)], A000010(#)]`
-/

namespace A345967.P7459248218027127151
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343611 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000010 d

end

end A345967.P7459248218027127151

/-! ## A345967.P9650762070657640757

`∏{d}[Δ[A343611(n)], A014963(#)]`
-/

namespace A345967.P9650762070657640757
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343611 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A014963 d

end

end A345967.P9650762070657640757

/-! ## A345967.P9812401381982091138

`abs(A343611(n+1)-A343611(n))`
-/

namespace A345967.P9812401381982091138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A343611 (n + 1) - A343611 n|

end

end A345967.P9812401381982091138

/-!
# A345969: Expansion of the e.g.f. 1 / sqrt(3 - 2 / ((1 - x)*exp(x))).

The programs for A345969, there is no canonical definition to state claims against.
-/

/-! ## A345969.P16436376249498631285

`A270890(a(n-1))+1` with `a(0)=1, a(1)=0, a(2)=1, a(3)=2, a(4)=18`
-/

namespace A345969.P16436376249498631285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1, 2, 18] fun n a =>
  A270890 (a (n - 1)).toNat + 1

end

end A345969.P16436376249498631285

/-! ## A345969.P16931685763391006378

`A083290(A340635(n+1))`
-/

namespace A345969.P16931685763391006378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083290 (A340635 (n + 1)).toNat

end

end A345969.P16931685763391006378

/-!
# A345970: Irregular triangle T(n,k) read by rows in which n-th row lists in colex order all series-reduced tree degree sequences D of n nodes encoded as t = Product_{d in D} prime(d); n >= 4, 1 <= k <= A002865(n-2).

The programs for A345970, there is no canonical definition to state claims against.
-/

/-! ## A345970.P14192982563732305017

`filter[A344122(n+3), A120325(#)]`
-/

namespace A345970.P14192982563732305017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344122 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A120325 (f1 j).toNat = 1) n)

end

end A345970.P14192982563732305017

/-! ## A345970.P15318223556445764377

`filter[A344122(n+3), A187074(#)]`
-/

namespace A345970.P15318223556445764377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344122 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A187074 (f1 j).toNat = 1) n)

end

end A345970.P15318223556445764377

/-! ## A345970.P88341500032305138

`filter[A344122(n+3), A355453(#)]`
-/

namespace A345970.P88341500032305138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344122 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355453 (f1 j).toNat = 1) n)

end

end A345970.P88341500032305138

/-! ## A345970.P11605334978851875765

`filter[A344122(n+3), A168185(#)]`
-/

namespace A345970.P11605334978851875765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344122 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168185 (f1 j).toNat = 1) n)

end

end A345970.P11605334978851875765

/-! ## A345970.P15697329514521011539

`filter[A344122(n+3), A097325(#)]`
-/

namespace A345970.P15697329514521011539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344122 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A097325 (f1 j).toNat = 1) n)

end

end A345970.P15697329514521011539

/-!
# A345972: Numbers that are integer multiples of the count of active segments in their 7-segment-display form where '6', '7' and '9' use 6, 3 and 6 segments, respectively.

The programs for A345972, the canonical program `A345972.P17123868671711489657` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345972 has offset 1).

The definition of A345972 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 515 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A345972.P17123868671711489657

`eq[0, n%A006942(n)]`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A345972

/-- `eq[0, n%A006942(n)]` -/
def P17123868671711489657.Spec : Prop :=
  ∀ n, (P17123868671711489657.a n : ℤ) = A345972 (n + 1)

theorem P17123868671711489657.correct : P17123868671711489657.Spec := by
  intro n
  simp only [A345972, Nat.add_sub_cancel]

end A345972

/-! ## A345972.P10622404056498592529

`eq[n, lcm(A006942(n), A258071(n+1))]`
-/

namespace A345972.P10622404056498592529
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A006942 n) (A258071 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345972.P10622404056498592529

namespace A345972

/-- `eq[n, lcm(A006942(n), A258071(n+1))]` -/
def P10622404056498592529.Spec : Prop :=
  ∀ n, (P10622404056498592529.a n : ℤ) = A345972 (n + 1)

end A345972

/-! ## A345972.P8885436933873496806

`A351870(eq[n, lcm(n, A006942(n))])`
-/

namespace A345972.P8885436933873496806
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (A006942 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351870 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A345972.P8885436933873496806

namespace A345972

/-- `A351870(eq[n, lcm(n, A006942(n))])` -/
def P8885436933873496806.Spec : Prop :=
  ∀ n, P8885436933873496806.a n = A345972 (n + 1)

end A345972

/-! ## A345972.P7778253261155930290

`eq[n, lcm(A277116(n), A351870(n))]`
-/

namespace A345972.P7778253261155930290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A277116 n) (A351870 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345972.P7778253261155930290

namespace A345972

/-- `eq[n, lcm(A277116(n), A351870(n))]` -/
def P7778253261155930290.Spec : Prop :=
  ∀ n, (P7778253261155930290.a n : ℤ) = A345972 (n + 1)

end A345972

/-!
# A345973: G.f.: x + x^2 / Product_{n>=1} (1 - a(n)*x^n).

The programs for A345973, there is no canonical definition to state claims against.
-/

/-! ## A345973.P17346002304923914750

`A210736(n)+A181834(A184943(n))`
-/

namespace A345973.P17346002304923914750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210736 n + A181834 (A184943 n).toNat

end

end A345973.P17346002304923914750

/-! ## A345973.P4373653360286297397

`ceil(A088218(n)/A233583(A026010(n)))`
-/

namespace A345973.P4373653360286297397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A088218 n : ℚ) / (A233583 (A026010 n).toNat : ℚ)⌉

end

end A345973.P4373653360286297397

/-! ## A345973.P3917128044485144599

`A073490(A056323(n))+A007562(n+1)`
-/

namespace A345973.P3917128044485144599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073490 (A056323 n).toNat + A007562 (n + 1)

end

end A345973.P3917128044485144599

/-! ## A345973.P9108072742138807971

`A055641(A231426(n))+A007562(n+1)`
-/

namespace A345973.P9108072742138807971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 (A231426 n).toNat + A007562 (n + 1)

end

end A345973.P9108072742138807971

/-! ## A345973.P18387737222077039327

`A287864(A328079(n))`
-/

namespace A345973.P18387737222077039327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287864 (A328079 n).toNat

end

end A345973.P18387737222077039327

/-!
# A345975: a(n) = A345765(n)/1806.

The programs for A345975, there is no canonical definition to state claims against.
-/

/-! ## A345975.P9023983886272795724

`∏[A345765(n+1)/A345765(A028310(n))]`
-/

namespace A345975.P9023983886272795724
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A345765 (n + 1) : ℚ) / (A345765 (A028310 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A345975.P9023983886272795724

/-! ## A345975.P15853126637306281801

`A345765(n+1)/A345765(A009001(2*n)²)`
-/

namespace A345975.P15853126637306281801
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A345765 (n + 1) : ℚ) / (A345765 (A009001 (2 * n) ^ 2).toNat : ℚ)

end

end A345975.P15853126637306281801

/-! ## A345975.P15855302109979407413

`A345765(n+1)/A345765(A075180(2*(n+1)))`
-/

namespace A345975.P15855302109979407413
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A345765 (n + 1) : ℚ) / (A345765 (A075180 (2 * (n + 1))).toNat : ℚ)

end

end A345975.P15855302109979407413

/-! ## A345975.P16513314065894672833

`A345765(n+1)/A345765(A287378(n))`
-/

namespace A345975.P16513314065894672833
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A345765 (n + 1) : ℚ) / (A345765 (A287378 n).toNat : ℚ)

end

end A345975.P16513314065894672833

/-! ## A345975.P16875006743836976529

`A345765(n+1)/A345765(A248776(n+1))`
-/

namespace A345975.P16875006743836976529
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A345765 (n + 1) : ℚ) / (A345765 (A248776 (n + 1)).toNat : ℚ)

end

end A345975.P16875006743836976529

/-!
# A345978: Third coordinate of the points of a counterclockwise spiral on a hexagonal grid in a symmetric redundant hexagonal coordinate system.

The programs for A345978, the canonical program `A345978.P5377370654684222569` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A345978 has offset 0).

The definition of A345978 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A307013, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A345978.P5377370654684222569

`-A307013(n)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A345978

/-- `-A307013(n)` -/
def P5377370654684222569.Spec : Prop :=
  ∀ n, P5377370654684222569.a n = A345978 n

theorem P5377370654684222569.correct : P5377370654684222569.Spec := by
  intro n
  simp only [A345978]

end A345978

/-! ## A345978.P12672857201658028600

`-(A307011(n)+A307012(n))`
-/

namespace A345978.P12672857201658028600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A307011 n + A307012 n)

end

end A345978.P12672857201658028600

namespace A345978

/-- `-(A307011(n)+A307012(n))` -/
def P12672857201658028600.Spec : Prop :=
  ∀ n, P12672857201658028600.a n = A345978 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P12672857201658028600.correct : P12672857201658028600.Spec := by
  sequence_tactic Tactics.offset_window_closers [A345978] [A345978.P12672857201658028600.a, A345978.P5377370654684222569.a] []

end A345978

/-! ## A345978.P8590685594313070281

`-A307012(comp[Δ[n^3]])`
-/

namespace A345978.P8590685594313070281
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A307012 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A345978.P8590685594313070281

namespace A345978

/-- `-A307012(comp[Δ[n^3]])` -/
def P8590685594313070281.Spec : Prop :=
  ∀ n, P8590685594313070281.a n = A345978 n

end A345978

/-! ## A345978.P10168645548408795344

`A307011(n)-A328818(n)`
-/

namespace A345978.P10168645548408795344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307011 n - A328818 n

end

end A345978.P10168645548408795344

namespace A345978

/-- `A307011(n)-A328818(n)` -/
def P10168645548408795344.Spec : Prop :=
  ∀ n, P10168645548408795344.a n = A345978 n

/-- Found by the tactic `unfold_references`. -/
theorem P10168645548408795344.correct : P10168645548408795344.Spec := by
  sequence_tactic Tactics.unfold_references [A345978] [A345978.P10168645548408795344.a, A345978.P5377370654684222569.a] [A307011, A307011.P11875125419656907966.a, A307013, A307013.P16025431409212704238.a, A328818, A328818.P2352908255522347692.a, A184010, A184010.P2278318878043054188.a, A307012, A307012.P6050295120128097672.f1, A307012.P6050295120128097672.a, A036496, A036496.P11965980265745924204.f1, A036496.P11965980265745924204.a, A128834, A128834.P4430347604004376390.a] {features := ["sqrt"]}

end A345978

/-! ## A345978.P17105665100690564047

`A057428(n)*A307013(n)`
-/

namespace A345978.P17105665100690564047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n * A307013 n

end

end A345978.P17105665100690564047

namespace A345978

/-- `A057428(n)*A307013(n)` -/
def P17105665100690564047.Spec : Prop :=
  ∀ n, P17105665100690564047.a n = A345978 n

end A345978

/-! ## A345978.P9249438743195749822

`∑[A010892(A036496(n))]-1`
-/

namespace A345978.P9249438743195749822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 (A036496 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A345978.P9249438743195749822

namespace A345978

/-- `∑[A010892(A036496(n))]-1` -/
def P9249438743195749822.Spec : Prop :=
  ∀ n, P9249438743195749822.a n = A345978 n

end A345978

/-! ## A345978.P2441792633408042766

`A153881(n+1)*A307013(n)`
-/

namespace A345978.P2441792633408042766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153881 (n + 1) * A307013 n

end

end A345978.P2441792633408042766

namespace A345978

/-- `A153881(n+1)*A307013(n)` -/
def P2441792633408042766.Spec : Prop :=
  ∀ n, P2441792633408042766.a n = A345978 n

end A345978

/-! ## A345978.P11470264525139364650

`A307013(n)-(A328818(n)+A307012(n))`
-/

namespace A345978.P11470264525139364650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307013 n - (A328818 n + A307012 n)

end

end A345978.P11470264525139364650

namespace A345978

/-- `A307013(n)-(A328818(n)+A307012(n))` -/
def P11470264525139364650.Spec : Prop :=
  ∀ n, P11470264525139364650.a n = A345978 n

/-- Found by the tactic `unfold_references`. -/
theorem P11470264525139364650.correct : P11470264525139364650.Spec := by
  sequence_tactic Tactics.unfold_references [A345978] [A345978.P11470264525139364650.a, A345978.P5377370654684222569.a] [A307012, A307012.P6050295120128097672.f1, A307012.P6050295120128097672.a, A307013, A307013.P16025431409212704238.a, A328818, A328818.P2352908255522347692.a, A036496, A036496.P11965980265745924204.f1, A036496.P11965980265745924204.a, A128834, A128834.P4430347604004376390.a, A307011, A307011.P11875125419656907966.a, A184010, A184010.P2278318878043054188.a] {features := ["sqrt"]}

end A345978

/-! ## A345978.P11570166947875767898

`A077966(2*n+1)-A307013(n)`
-/

namespace A345978.P11570166947875767898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077966 (2 * n + 1) - A307013 n

end

end A345978.P11570166947875767898

namespace A345978

/-- `A077966(2*n+1)-A307013(n)` -/
def P11570166947875767898.Spec : Prop :=
  ∀ n, P11570166947875767898.a n = A345978 n

end A345978

/-!
# A345982: Numbers k such that prime(2^k) - prime(2^(k-1)) + 1 is prime.

The programs for A345982, there is no canonical definition to state claims against.
-/

/-! ## A345982.P7752063921485389708

`eq[0, A284500(A008345(n))]`
-/

namespace A345982.P7752063921485389708
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284500 (A008345 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A345982.P7752063921485389708

/-! ## A345982.P10885068759293515384

`A328242(lt[A328171(n), A328228(n)])`
-/

namespace A345982.P10885068759293515384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328171 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328228 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328242 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A345982.P10885068759293515384

/-! ## A345982.P4721073962320064935

`eq[A043284(A017545(3*n+1)), A054991(2*(n+1))]`
-/

namespace A345982.P4721073962320064935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043284 (A017545 (3 * n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054991 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A345982.P4721073962320064935

/-!
# A345983: Partial sums of A344005.

The programs for A345983, there is no canonical definition to state claims against.
-/

/-! ## A345983.P2902789243634347672

`∑[A344005(1+n)]`
-/

namespace A345983.P2902789243634347672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344005 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345983.P2902789243634347672

/-! ## A345983.P15276072159319949840

`∑[floor(sqrt(A345988(1+n)))]`
-/

namespace A345983.P15276072159319949840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A345988 (1 + n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345983.P15276072159319949840

/-! ## A345983.P2198021621767969429

`∑[round(sqrt(A345988(n+1)))]`
-/

namespace A345983.P2198021621767969429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A345988 (n + 1) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345983.P2198021621767969429

/-! ## A345983.P2920452188596002652

`∑[A011772(gcd(1+n, ∑[n]))]`
-/

namespace A345983.P2920452188596002652
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011772 (Nat.gcd (1 + n) (∑ j ∈ Finset.range (n + 1), f2 j))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345983.P2920452188596002652

/-! ## A345983.P1955659144411361243

`∑[1-A182665(1+n)+n]`
-/

namespace A345983.P1955659144411361243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A182665 (1 + n) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345983.P1955659144411361243

/-! ## A345983.P3707549361912284605

`∑[∑{d}[n+1, A346615(#-1)]]`
-/

namespace A345983.P3707549361912284605
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A346615 (d - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345983.P3707549361912284605

/-! ## A345983.P4737791400074029314

`A344005(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A345983.P4737791400074029314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A344005 (n + 1) + a (n - 1)

end

end A345983.P4737791400074029314

/-! ## A345983.P12489217867203185100

`∑[A011772(floor(n/(n%2+1))+1)]`
-/

namespace A345983.P12489217867203185100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011772 (⌊(n : ℚ) / ((n % 2 + 1 : ℕ) : ℚ)⌋ + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345983.P12489217867203185100

/-! ## A345983.P4292105296027238318

`∑[A011772(A026741(n+1))]`
-/

namespace A345983.P4292105296027238318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011772 (A026741 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345983.P4292105296027238318

/-! ## A345983.P6629484890348503624

`∑[A047994(n+1)-A346607(n+1)]`
-/

namespace A345983.P6629484890348503624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047994 (n + 1) - A346607 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345983.P6629484890348503624

/-! ## A345983.P13830578642851960996

`∑[A345992(n+1)*A345998(n+1)]`
-/

namespace A345983.P13830578642851960996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345992 (n + 1) * A345998 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345983.P13830578642851960996

/-! ## A345983.P7964334553979423120

`∑[A011772(A344764(∑[n+1]))]`
-/

namespace A345983.P7964334553979423120
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011772 (A344764 (∑ j ∈ Finset.range (n + 1), f2 j)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345983.P7964334553979423120

/-! ## A345983.P11511187492052143459

`∑[A000196(A345988(n+1))]`
-/

namespace A345983.P11511187492052143459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A345988 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345983.P11511187492052143459

/-!
# A345984: Partial sums of A011772.

The programs for A345984, there is no canonical definition to state claims against.
-/

/-! ## A345984.P5867718995104209117

`∑[A011772(1+n)]`
-/

namespace A345984.P5867718995104209117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011772 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345984.P5867718995104209117

/-! ## A345984.P11206652884000533093

`∑[row(A066561(1+n))]`
-/

namespace A345984.P11206652884000533093
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A066561 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345984.P11206652884000533093

/-! ## A345984.P9928644738686927040

`∑[A321366(1+n)-1]`
-/

namespace A345984.P9928644738686927040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321366 (1 + n) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345984.P9928644738686927040

/-! ## A345984.P16754420884569709546

`∑[∑{d}[n+1, A344767(#)]]`
-/

namespace A345984.P16754420884569709546
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A344767 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345984.P16754420884569709546

/-! ## A345984.P8963557159154457562

`∑[A081467(n+1)-(1+n)]`
-/

namespace A345984.P8963557159154457562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081467 (n + 1) - (1 + n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345984.P8963557159154457562

/-! ## A345984.P15214414682659925286

`∑[1-A344763(n+1)+n]`
-/

namespace A345984.P15214414682659925286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A344763 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345984.P15214414682659925286

/-! ## A345984.P4910760179388391343

`∑[A000203(n+1)-A344765(n+1)]`
-/

namespace A345984.P4910760179388391343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A344765 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345984.P4910760179388391343

/-! ## A345984.P4309287396067679292

`∑[A047994(n+1)-A344874(n+1)]`
-/

namespace A345984.P4309287396067679292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047994 (n + 1) - A344874 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345984.P4309287396067679292

/-! ## A345984.P16632406134388521710

`∑[A343997(n+1)-A343999(n+1)]`
-/

namespace A345984.P16632406134388521710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343997 (n + 1) - A343999 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345984.P16632406134388521710

/-! ## A345984.P15880384736846645022

`∑[A344875(n+1)-A344876(n+1)]`
-/

namespace A345984.P15880384736846645022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344875 (n + 1) - A344876 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345984.P15880384736846645022

/-! ## A345984.P3497796113088430511

`∑[A001065(n+1)+n+1-A344765(n+1)]`
-/

namespace A345984.P3497796113088430511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (n + 1) + (n + 1 : ℤ) - A344765 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345984.P3497796113088430511

/-! ## A345984.P10838816376997053117

`∑[A155085(n+1)-(n+1)-A344765(n+1)]`
-/

namespace A345984.P10838816376997053117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155085 (n + 1) - (n + 1 : ℤ) - A344765 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345984.P10838816376997053117

/-! ## A345984.P3872394645251492825

`∑[A064987(n+1)/(n+1)-A344765(n+1)]`
-/

namespace A345984.P3872394645251492825
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064987 (n + 1) : ℚ) / (n + 1 : ℚ) - (A344765 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345984.P3872394645251492825

/-! ## A345984.P3146053211376326326

`∑[A344005(A022998(n+1))]`
-/

namespace A345984.P3146053211376326326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344005 (A022998 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345984.P3146053211376326326

/-! ## A345984.P3353596515795734289

`∑[A344005(A257088(n+1))]`
-/

namespace A345984.P3353596515795734289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344005 (A257088 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345984.P3353596515795734289

/-! ## A345984.P10076609151213736356

`∑[A344005(2*(n+1))]`
-/

namespace A345984.P10076609151213736356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344005 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345984.P10076609151213736356

/-! ## A345984.P12247104788002843667

`∑[floor(sqrt(A345988(2*(n+1))))]`
-/

namespace A345984.P12247104788002843667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A345988 (2 * (n + 1)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345984.P12247104788002843667

/-! ## A345984.P1207024596649420528

`∑[A047994(2*(n+1))-A346607(2*(n+1))]`
-/

namespace A345984.P1207024596649420528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047994 (2 * (n + 1)) - A346607 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345984.P1207024596649420528

/-! ## A345984.P2483963287977147357

`∑[A345992(2*(n+1))*A345998(2*(n+1))]`
-/

namespace A345984.P2483963287977147357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345992 (2 * (n + 1)) * A345998 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345984.P2483963287977147357

/-! ## A345984.P7650356489712343075

`∑[A383972((n+1)²)]`
-/

namespace A345984.P7650356489712343075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383972 ((n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A345984.P7650356489712343075

/-!
# A345985: Hamming distance between prime(n) and prime(n+1) in base 10.

The programs for A345985, there is no canonical definition to state claims against.
-/

/-! ## A345985.P11201293846999651639

`A055642(A335301(n+1)%A112841(n))`
-/

namespace A345985.P11201293846999651639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (Int.tmod (A335301 (n + 1)) (A112841 n)).toNat

end

end A345985.P11201293846999651639

/-! ## A345985.P3467347124260738413

`A131816(Δ[A250408(A185322(n+1))]²)`
-/

namespace A345985.P3467347124260738413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250408 (A185322 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131816 ((f1 (n + 1) - f1 n) ^ 2).toNat

end

end A345985.P3467347124260738413

/-! ## A345985.P17716090686595453128

`A111620(A125056(n+2))`
-/

namespace A345985.P17716090686595453128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111620 (A125056 (n + 2)).toNat

end

end A345985.P17716090686595453128

/-! ## A345985.P8343994353334637832

`A001030(A276353(n+2))`
-/

namespace A345985.P8343994353334637832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001030 (A276353 (n + 2)).toNat

end

end A345985.P8343994353334637832

/-! ## A345985.P3883993373046644238

`A136690(A302571(n+1))`
-/

namespace A345985.P3883993373046644238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136690 (A302571 (n + 1)).toNat

end

end A345985.P3883993373046644238

/-!
# A345988: Smallest oblong number m*(m+1) that is divisible by n.

The programs for A345988, there is no canonical definition to state claims against.
-/

/-! ## A345988.P17907371958565170702

`(1+n)*A344006(1+n)`
-/

namespace A345988.P17907371958565170702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A344006 (1 + n)

end

end A345988.P17907371958565170702

/-! ## A345988.P6088510950043933051

`2*C(A344005(n+1)+1, 2)`
-/

namespace A345988.P6088510950043933051
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (A344005 (n + 1) + 1).toNat 2

end

end A345988.P6088510950043933051

/-! ## A345988.P11656720720408581540

`A002378(A344005(1+n))`
-/

namespace A345988.P11656720720408581540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 (A344005 (1 + n)).toNat

end

end A345988.P11656720720408581540

/-! ## A345988.P2769894812340681984

`2*A000217(A344005(n+1))`
-/

namespace A345988.P2769894812340681984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000217 (A344005 (n + 1)).toNat

end

end A345988.P2769894812340681984

/-! ## A345988.P11903234161356924218

`A002061(A344005(n+1)+1)-1`
-/

namespace A345988.P11903234161356924218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002061 (A344005 (n + 1) + 1).toNat - 1

end

end A345988.P11903234161356924218

/-! ## A345988.P17053884227651921556

`A344005(A000027(n+1))+A344005(n+1)²`
-/

namespace A345988.P17053884227651921556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344005 (A000027 (n + 1)).toNat + A344005 (n + 1) ^ 2

end

end A345988.P17053884227651921556

/-! ## A345988.P3179050543724627962

`A344005(n+1)+A344005(A354998(n+1))²`
-/

namespace A345988.P3179050543724627962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344005 (n + 1) + A344005 (A354998 (n + 1)).toNat ^ 2

end

end A345988.P3179050543724627962

/-! ## A345988.P1149810557813729180

`A328399(2*A344005(n+1))*A344005(n+1)`
-/

namespace A345988.P1149810557813729180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328399 (2 * A344005 (n + 1)).toNat * A344005 (n + 1)

end

end A345988.P1149810557813729180

/-! ## A345988.P3399206645465150680

`A344005(n+1)+(A158388(n)*A344005(n+1))²`
-/

namespace A345988.P3399206645465150680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344005 (n + 1) + (A158388 n * A344005 (n + 1)) ^ 2

end

end A345988.P3399206645465150680

/-! ## A345988.P17212076696373511623

`A344005(n+1)*A345993(n+1)*A345999(n+1)`
-/

namespace A345988.P17212076696373511623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344005 (n + 1) * A345993 (n + 1) * A345999 (n + 1)

end

end A345988.P17212076696373511623

/-! ## A345988.P2440017754565838284

`A008619(2*A344005(n+1))*A344005(n+1)`
-/

namespace A345988.P2440017754565838284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * A344005 (n + 1)).toNat * A344005 (n + 1)

end

end A345988.P2440017754565838284

/-!
# A345989: Smallest tetrahedral number m*(m+1)*(m+2)/6 that is divisible by n.

The programs for A345989, there is no canonical definition to state claims against.
-/

/-! ## A345989.P14549784425635989691

`C(A265647(1+n)+2, 3)`
-/

namespace A345989.P14549784425635989691
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A265647 (1 + n) + 2).toNat 3

end

end A345989.P14549784425635989691

/-! ## A345989.P1297980336887487153

`C(A345990(6*(n+1))+2, 3)`
-/

namespace A345989.P1297980336887487153
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A345990 (6 * (n + 1)) + 2).toNat 3

end

end A345989.P1297980336887487153

/-! ## A345989.P4646411709866302580

`A000292(A265647(1+n))`
-/

namespace A345989.P4646411709866302580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (A265647 (1 + n)).toNat

end

end A345989.P4646411709866302580

/-! ## A345989.P17772861307798177427

`A094415(C(A265647(n+1), 2))`
-/

namespace A345989.P17772861307798177427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094415 (Nat.choose (A265647 (n + 1)).toNat 2)

end

end A345989.P17772861307798177427

/-! ## A345989.P4841199672855448142

`A027480(A085766(n+1)+floor(atan(n+1)))/3`
-/

namespace A345989.P4841199672855448142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027480 (A085766 (n + 1) + ⌊Real.arctan (n + 1 : ℝ)⌋).toNat : ℚ) / 3

end

end A345989.P4841199672855448142

/-! ## A345989.P9484998630778046190

`A210440(A085766(n+1)+floor(atan(n+1)))/4`
-/

namespace A345989.P9484998630778046190
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A210440 (A085766 (n + 1) + ⌊Real.arctan (n + 1 : ℝ)⌋).toNat : ℚ) / 4

end

end A345989.P9484998630778046190

/-!
# A345990: Smallest m such that n divides m*(m+1)*(m+2).

The programs for A345990, there is no canonical definition to state claims against.
-/

/-! ## A345990.P13569614054971303237

`A265647(A060789(1+n))`
-/

namespace A345990.P13569614054971303237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265647 (A060789 (1 + n)).toNat

end

end A345990.P13569614054971303237

/-! ## A345990.P4339182325398855401

`floor(root(A345991(n+1), 3))`
-/

namespace A345990.P4339182325398855401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A345991 (n + 1) : ℝ) ^ (1 / (3 : ℝ))⌋

end

end A345990.P4339182325398855401

/-! ## A345990.P204576071613466594

`A275122(A345991(n+1))`
-/

namespace A345990.P204576071613466594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275122 (A345991 (n + 1)).toNat

end

end A345990.P204576071613466594

/-! ## A345990.P8051961776055875538

`A048766(A345991(n+1))`
-/

namespace A345990.P8051961776055875538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A345991 (n + 1)).toNat

end

end A345990.P8051961776055875538

/-!
# A345991: Smallest number of the form m*(m+1)*(m+2) that is divisible by n.

The programs for A345991, there is no canonical definition to state claims against.
-/

/-! ## A345991.P13676127712445628640

`6*C(A345990(n+1)+2, 3)`
-/

namespace A345991.P13676127712445628640
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * Nat.choose (A345990 (n + 1) + 2).toNat 3

end

end A345991.P13676127712445628640

/-! ## A345991.P11772360094330574461

`A007531(A345990(1+n)+2)`
-/

namespace A345991.P11772360094330574461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007531 (A345990 (1 + n) + 2).toNat

end

end A345991.P11772360094330574461

/-! ## A345991.P12877359340978527421

`2*A027480(A345990(n+1))`
-/

namespace A345991.P12877359340978527421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A027480 (A345990 (n + 1)).toNat

end

end A345991.P12877359340978527421

/-! ## A345991.P11491272436396802192

`A225566(3*A345990(n+1))`
-/

namespace A345991.P11491272436396802192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225566 (3 * A345990 (n + 1)).toNat

end

end A345991.P11491272436396802192

/-! ## A345991.P10365836450665433683

`6*A345989(A060789(1+n))`
-/

namespace A345991.P10365836450665433683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A345989 (A060789 (1 + n)).toNat

end

end A345991.P10365836450665433683

/-!
# A345992: Let m = A344005(n) = smallest m such that n divides m*(m+1); a(n) = gcd(n,m).

The programs for A345992, there is no canonical definition to state claims against.
-/

/-! ## A345992.P13524566567202130634

`gcd(n+1, A182665(n+1))`
-/

namespace A345992.P13524566567202130634
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A182665 (n + 1))

end

end A345992.P13524566567202130634

/-! ## A345992.P15744947508241999596

`(1+n)/A345993(n+1)`
-/

namespace A345992.P15744947508241999596
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / (A345993 (n + 1) : ℚ)

end

end A345992.P15744947508241999596

/-! ## A345992.P3867103147768130940

`gcd(1+n, A344005(1+n))`
-/

namespace A345992.P3867103147768130940
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 + n : ℤ) (A344005 (1 + n))

end

end A345992.P3867103147768130940

/-! ## A345992.P1938019671583607438

`A345993(n+1)-A354988(n+1)`
-/

namespace A345992.P1938019671583607438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345993 (n + 1) - A354988 (n + 1)

end

end A345992.P1938019671583607438

/-! ## A345992.P12231930128283639404

`A344005(n+1)/A345998(n+1)`
-/

namespace A345992.P12231930128283639404
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344005 (n + 1) : ℚ) / (A345998 (n + 1) : ℚ)

end

end A345992.P12231930128283639404

/-! ## A345992.P17631159876295241291

`A345994(n+1)+A346596(n+1)-A345993(n+1)`
-/

namespace A345992.P17631159876295241291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345994 (n + 1) + (A346596 (n + 1) - A345993 (n + 1))

end

end A345992.P17631159876295241291

/-! ## A345992.P6018686412908988068

`A345994(n+1)-A354988(n+1)*A354989(n+1)`
-/

namespace A345992.P6018686412908988068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345994 (n + 1) - A354988 (n + 1) * A354989 (n + 1)

end

end A345992.P6018686412908988068

/-! ## A345992.P17414868234460334945

`A344005(n+1)/A344006(n+1)*A345999(n+1)`
-/

namespace A345992.P17414868234460334945
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344005 (n + 1) : ℚ) / (A344006 (n + 1) : ℚ) * (A345999 (n + 1) : ℚ)

end

end A345992.P17414868234460334945

/-! ## A345992.P2744330041068923072

`A354985(n+1)/A345998(n+1)*A354987(n+1)`
-/

namespace A345992.P2744330041068923072
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A354985 (n + 1) : ℚ) / (A345998 (n + 1) : ℚ) * (A354987 (n + 1) : ℚ)

end

end A345992.P2744330041068923072

/-! ## A345992.P1619190309198754320

`A345994((n+1)*A345999(n+1))`
-/

namespace A345992.P1619190309198754320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345994 ((n + 1 : ℤ) * A345999 (n + 1)).toNat

end

end A345992.P1619190309198754320

/-!
# A345993: Let m = A344005(n) = smallest m such that n divides m*(m+1); a(n) = gcd(n,m+1).

The programs for A345993, there is no canonical definition to state claims against.
-/

/-! ## A345993.P789410637277958326

`(1+n)/A345992(1+n)`
-/

namespace A345993.P789410637277958326
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / (A345992 (1 + n) : ℚ)

end

end A345993.P789410637277958326

/-! ## A345993.P11465085531860870049

`gcd(1+n, A344005(1+n)+1)`
-/

namespace A345993.P11465085531860870049
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 + n : ℤ) (A344005 (1 + n) + 1)

end

end A345993.P11465085531860870049

/-! ## A345993.P1888959644999785881

`A354988(n+1)+A345992(n+1)`
-/

namespace A345993.P1888959644999785881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354988 (n + 1) + A345992 (n + 1)

end

end A345993.P1888959644999785881

/-! ## A345993.P3443121640817905214

`gcd(n+1, A020725(A344005(n+1)))`
-/

namespace A345993.P3443121640817905214
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A020725 (A344005 (n + 1)).toNat)

end

end A345993.P3443121640817905214

/-! ## A345993.P18091084447661049853

`gcd(A344005(n+1)-n, A131738(n))`
-/

namespace A345993.P18091084447661049853
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A344005 (n + 1) - (n : ℤ)) (A131738 n)

end

end A345993.P18091084447661049853

/-! ## A345993.P11156075834689792769

`(A344005(n+1)+1)/A345999(n+1)`
-/

namespace A345993.P11156075834689792769
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344005 (n + 1) + 1 : ℚ) / (A345999 (n + 1) : ℚ)

end

end A345993.P11156075834689792769

/-! ## A345993.P1505335282192206692

`A345994(n+1)+A346596(n+1)-A345992(n+1)`
-/

namespace A345993.P1505335282192206692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345994 (n + 1) + (A346596 (n + 1) - A345992 (n + 1))

end

end A345993.P1505335282192206692

/-! ## A345993.P11067435044358098568

`gcd(n+1, A321366(Δ[A001318(n)]))`
-/

namespace A345993.P11067435044358098568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001318 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A321366 (f1 (n + 1) - f1 n).toNat)

end

end A345993.P11067435044358098568

/-! ## A345993.P10635895386359269344

`gcd(n+1, A292787(n+2))`
-/

namespace A345993.P10635895386359269344
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A292787 (n + 2))

end

end A345993.P10635895386359269344

/-!
# A345994: Let m = A344005(n) = smallest m such that n divides m*(m+1); a(n) = min(gcd(n,m), gcd(n,m+1)).

The programs for A345994, there is no canonical definition to state claims against.
-/

/-! ## A345994.P15260167797090437663

`(n+1)/A346596(n+1)`
-/

namespace A345994.P15260167797090437663
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A346596 (n + 1) : ℚ)

end

end A345994.P15260167797090437663

/-! ## A345994.P16941549347845256247

`min(A345992(n+1), A345993(n+1))`
-/

namespace A345994.P16941549347845256247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A345992 (n + 1)) (A345993 (n + 1))

end

end A345994.P16941549347845256247

/-! ## A345994.P14452291590834498631

`A346596(n+1)-abs(A354988(n+1))`
-/

namespace A345994.P14452291590834498631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346596 (n + 1) - |A354988 (n + 1)|

end

end A345994.P14452291590834498631

/-! ## A345994.P5721728563742151701

`A345992(n+1)+A345993(n+1)-A346596(n+1)`
-/

namespace A345994.P5721728563742151701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345992 (n + 1) + (A345993 (n + 1) - A346596 (n + 1))

end

end A345994.P5721728563742151701

/-! ## A345994.P13064940493087038803

`A345992(n+1)+A354988(n+1)*A354989(n+1)`
-/

namespace A345994.P13064940493087038803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345992 (n + 1) + A354988 (n + 1) * A354989 (n + 1)

end

end A345994.P13064940493087038803

/-! ## A345994.P14779239496842545577

`A219158(A346596(n+1)+∑[n])`
-/

namespace A345994.P14779239496842545577
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219158 (A346596 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A345994.P14779239496842545577

/-! ## A345994.P1713103895597812809

`A234575(A346596(n+1)+∑[n])`
-/

namespace A345994.P1713103895597812809
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234575 (A346596 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A345994.P1713103895597812809

/-! ## A345994.P16710730572929185694

`A010766(A346596(n+1)+∑[n])`
-/

namespace A345994.P16710730572929185694
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010766 (A346596 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A345994.P16710730572929185694

/-! ## A345994.P8015848530360500987

`A126988(A346596(n+1)+A000217(n))`
-/

namespace A345994.P8015848530360500987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126988 (A346596 (n + 1) + A000217 n).toNat

end

end A345994.P8015848530360500987

/-!
# A345995: Numbers k such that gcd(k, A344005(k)) > gcd(k + 1, A344005(k)), where A344005(n) is the smallest positive m such that n divides the oblong number m*(m+1).

The programs for A345995, there is no canonical definition to state claims against.
-/

/-! ## A345995.P17089246311234725076

`A345996(n)+a(n-1)` with `a(0)=6`
-/

namespace A345995.P17089246311234725076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6] fun n a =>
  A345996 n + a (n - 1)

end

end A345995.P17089246311234725076

/-! ## A345995.P2996940942170721664

`filter[A344180(n), A402589(#)]`
-/

namespace A345995.P2996940942170721664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402589 (f1 j).toNat = 1) n)

end

end A345995.P2996940942170721664

/-! ## A345995.P3295451191276363427

`∑[A345996(A028310(n))]+2`
-/

namespace A345995.P3295451191276363427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345996 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A345995.P3295451191276363427

/-! ## A345995.P4358581785127554442

`filter[A002808(n+1), A402589(#)]`
-/

namespace A345995.P4358581785127554442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402589 (f1 j).toNat = 1) n)

end

end A345995.P4358581785127554442

/-! ## A345995.P14889775598927106557

`filter[A018252(n+1), A402589(#)]`
-/

namespace A345995.P14889775598927106557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402589 (f1 j).toNat = 1) n)

end

end A345995.P14889775598927106557

/-! ## A345995.P12162660970944761037

`∑[A345996(A000007(n)+n)]+2`
-/

namespace A345995.P12162660970944761037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345996 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A345995.P12162660970944761037

/-! ## A345995.P7214979451200335406

`∑[A345996(n+1)]+6-A345996(n+1)`
-/

namespace A345995.P7214979451200335406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345996 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (6 - A345996 (n + 1))

end

end A345995.P7214979451200335406

/-! ## A345995.P12912072125152780944

`filter[A024619(n+1), A402589(#)]`
-/

namespace A345995.P12912072125152780944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024619 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402589 (f1 j).toNat = 1) n)

end

end A345995.P12912072125152780944

/-! ## A345995.P18323985728309878665

`filter[A089088(n), A402589(#)]`
-/

namespace A345995.P18323985728309878665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402589 (f1 j).toNat = 1) n)

end

end A345995.P18323985728309878665

/-! ## A345995.P539786210676619087

`filter[A005451(n+1), A402589(#)]`
-/

namespace A345995.P539786210676619087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005451 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402589 (f1 j).toNat = 1) n)

end

end A345995.P539786210676619087

/-! ## A345995.P4455203564131809889

`∑[A345996(A123108(2*n))]+2`
-/

namespace A345995.P4455203564131809889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345996 (A123108 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A345995.P4455203564131809889

/-! ## A345995.P6120935900917126066

`filter[A006165(n+1), A402589(#)]`
-/

namespace A345995.P6120935900917126066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006165 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402589 (f1 j).toNat = 1) n)

end

end A345995.P6120935900917126066

/-! ## A345995.P13542436655431309222

`filter[A077157(n), A402589(#)]`
-/

namespace A345995.P13542436655431309222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077157 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402589 (f1 j).toNat = 1) n)

end

end A345995.P13542436655431309222

/-! ## A345995.P15490860115233965845

`filter[A077156(n), A402589(#)]`
-/

namespace A345995.P15490860115233965845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077156 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402589 (f1 j).toNat = 1) n)

end

end A345995.P15490860115233965845

/-! ## A345995.P8782043012170317502

`filter[A019303(n), A402589(#)]`
-/

namespace A345995.P8782043012170317502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019303 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402589 (f1 j).toNat = 1) n)

end

end A345995.P8782043012170317502

/-! ## A345995.P2350487796991004595

`filter[A282738(n), A402589(#)]`
-/

namespace A345995.P2350487796991004595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282738 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402589 (f1 j).toNat = 1) n)

end

end A345995.P2350487796991004595

/-! ## A345995.P17633888205483849599

`filter[A152271(n), A402589(#)]`
-/

namespace A345995.P17633888205483849599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402589 (f1 j).toNat = 1) n)

end

end A345995.P17633888205483849599

/-! ## A345995.P11215138896859066851

`filter[A158416(n), A402589(#)]`
-/

namespace A345995.P11215138896859066851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402589 (f1 j).toNat = 1) n)

end

end A345995.P11215138896859066851

/-! ## A345995.P766425426870438153

`filter[A100727(n), A402589(#)]`
-/

namespace A345995.P766425426870438153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100727 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402589 (f1 j).toNat = 1) n)

end

end A345995.P766425426870438153

/-! ## A345995.P10340317008222371088

`filter[A026239(n+1), A402589(#)]`
-/

namespace A345995.P10340317008222371088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026239 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402589 (f1 j).toNat = 1) n)

end

end A345995.P10340317008222371088

/-!
# A345996: First differences of A345995.

The programs for A345996, there is no canonical definition to state claims against.
-/

/-! ## A345996.P7372169469823136286

`Δ[A345995(1+n)]`
-/

namespace A345996.P7372169469823136286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345995 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A345996.P7372169469823136286

/-! ## A345996.P16722650602797213695

`Δ[record[A345995(A328399(n))]]`
-/

namespace A345996.P16722650602797213695
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345995 (A328399 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A345996.P16722650602797213695

/-! ## A345996.P8276795741972594077

`A345995(n+2)-A345995(n+1)`
-/

namespace A345996.P8276795741972594077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345995 (n + 2) - A345995 (n + 1)

end

end A345996.P8276795741972594077

/-! ## A345996.P643474179702520434

`A345995(gcd(n+1, n²)+n+1)%A345995(n+1)`
-/

namespace A345996.P643474179702520434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A345995 (Nat.gcd (n + 1) (n ^ 2) + (n + 1))) (A345995 (n + 1))

end

end A345996.P643474179702520434

/-!
# A345997: Let m = A344005(n) be the smallest number such that n|m*(m+1); let X = A345992(n) = gcd(n,m); Y = A345993(n) = gcd(n,m+1). Sequence lists n such that neither X nor Y is equal to n/p^k, where p = largest prime divisor of n and k is its exponent in n.

The programs for A345997, there is no canonical definition to state claims against.
-/

/-! ## A345997.P8100366869817631819

`A051283(round(log2(A051236(n+5))))`
-/

namespace A345997.P8100366869817631819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051283 (SequenceMachineLib.roundAway (Real.logb 2 (A051236 (n + 5) : ℝ))).toNat

end

end A345997.P8100366869817631819

/-!
# A345998: a(n) = m/gcd(m,n), where m = A344005(n).

The programs for A345998, there is no canonical definition to state claims against.
-/

/-! ## A345998.P13246345706474139841

`n+1-A402584(n+1)`
-/

namespace A345998.P13246345706474139841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A402584 (n + 1)

end

end A345998.P13246345706474139841

/-! ## A345998.P18333892270244928380

`A344005(n+1)/A345992(n+1)`
-/

namespace A345998.P18333892270244928380
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344005 (n + 1) : ℚ) / (A345992 (n + 1) : ℚ)

end

end A345998.P18333892270244928380

/-! ## A345998.P11683073159255043206

`A344006(n+1)/A345999(n+1)`
-/

namespace A345998.P11683073159255043206
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344006 (n + 1) : ℚ) / (A345999 (n + 1) : ℚ)

end

end A345998.P11683073159255043206

/-! ## A345998.P12677257975149231017

`gcd(A344005(n+1), A344006(n+1))`
-/

namespace A345998.P12677257975149231017
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A344005 (n + 1)) (A344006 (n + 1))

end

end A345998.P12677257975149231017

/-! ## A345998.P6882774880294918475

`floor(sqrt(A345988(n+1)))/A345992(n+1)`
-/

namespace A345998.P6882774880294918475
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.sqrt (A345988 (n + 1)) : ℚ) / (A345992 (n + 1) : ℚ)

end

end A345998.P6882774880294918475

/-! ## A345998.P6515905128263408960

`A011772(gcd(n+1, ∑[n]))/A345992(n+1)`
-/

namespace A345998.P6515905128263408960
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011772 (Nat.gcd (n + 1) (∑ j ∈ Finset.range (n + 1), f1 j)) : ℚ) / (A345992 (n + 1) : ℚ)

end

end A345998.P6515905128263408960

/-! ## A345998.P11542433342182132841

`A344005(n+1)/(n+1)*A345993(n+1)`
-/

namespace A345998.P11542433342182132841
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344005 (n + 1) : ℚ) / (n + 1 : ℚ) * (A345993 (n + 1) : ℚ)

end

end A345998.P11542433342182132841

/-! ## A345998.P14197351786977778091

`(A047994(n+1)-A346607(n+1))/A345992(n+1)`
-/

namespace A345998.P14197351786977778091
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047994 (n + 1) - A346607 (n + 1) : ℚ) / (A345992 (n + 1) : ℚ)

end

end A345998.P14197351786977778091

/-! ## A345998.P9867599971885378299

`A345993(n+1)-A182665(n+1)/A345992(n+1)`
-/

namespace A345998.P9867599971885378299
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A345993 (n + 1) : ℚ) - (A182665 (n + 1) : ℚ) / (A345992 (n + 1) : ℚ)

end

end A345998.P9867599971885378299

/-! ## A345998.P13317215923747620130

`A344005(n+1)/(A345993(n+1)-A354988(n+1))`
-/

namespace A345998.P13317215923747620130
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344005 (n + 1) : ℚ) / (A345993 (n + 1) - A354988 (n + 1) : ℚ)

end

end A345998.P13317215923747620130

/-! ## A345998.P5990916088303470924

`(A354876(n+1)-A354875(n+1))/A345992(n+1)`
-/

namespace A345998.P5990916088303470924
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A354876 (n + 1) - A354875 (n + 1) : ℚ) / (A345992 (n + 1) : ℚ)

end

end A345998.P5990916088303470924

/-! ## A345998.P7777430099214384625

`A354985(n+1)/A345992(n+1)*A354987(n+1)`
-/

namespace A345998.P7777430099214384625
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A354985 (n + 1) : ℚ) / (A345992 (n + 1) : ℚ) * (A354987 (n + 1) : ℚ)

end

end A345998.P7777430099214384625

/-! ## A345998.P4846440800040242197

`A344006((n+1)*A345999(n+1))`
-/

namespace A345998.P4846440800040242197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344006 ((n + 1 : ℤ) * A345999 (n + 1)).toNat

end

end A345998.P4846440800040242197

/-! ## A345998.P6697336238104197378

`A345992(A345988(n+1))/A345992(n+1)`
-/

namespace A345998.P6697336238104197378
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A345992 (A345988 (n + 1)).toNat : ℚ) / (A345992 (n + 1) : ℚ)

end

end A345998.P6697336238104197378

/-!
# A345999: a(n) = (m+1)/gcd(m+1,n), where m = A344005(n).

The programs for A345999, there is no canonical definition to state claims against.
-/

/-! ## A345999.P8231189392590923789

`A344006(n+1)/A345998(n+1)`
-/

namespace A345999.P8231189392590923789
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344006 (n + 1) : ℚ) / (A345998 (n + 1) : ℚ)

end

end A345999.P8231189392590923789

/-! ## A345999.P12164314790190511702

`(A344005(n+1)+1)/A345993(n+1)`
-/

namespace A345999.P12164314790190511702
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344005 (n + 1) + 1 : ℚ) / (A345993 (n + 1) : ℚ)

end

end A345999.P12164314790190511702

/-! ## A345999.P7640819956352384430

`gcd(A344005(n+1)+1, A344006(n+1))`
-/

namespace A345999.P7640819956352384430
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A344005 (n + 1) + 1) (A344006 (n + 1))

end

end A345999.P7640819956352384430

/-! ## A345999.P13466567346500051433

`gcd(A321366(A026741(n+1)), A344006(n+1))`
-/

namespace A345999.P13466567346500051433
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A321366 (A026741 (n + 1)).toNat) (A344006 (n + 1))

end

end A345999.P13466567346500051433

/-! ## A345999.P5185959551503613511

`A344006(n+1)/A344005(n+1)*A345992(n+1)`
-/

namespace A345999.P5185959551503613511
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344006 (n + 1) : ℚ) / (A344005 (n + 1) : ℚ) * (A345992 (n + 1) : ℚ)

end

end A345999.P5185959551503613511

/-! ## A345999.P7140503921447881440

`A321366(Δ[A001318(n)])/A345993(n+1)`
-/

namespace A345999.P7140503921447881440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001318 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A321366 (f1 (n + 1) - f1 n).toNat : ℚ) / (A345993 (n + 1) : ℚ)

end

end A345999.P7140503921447881440

/-! ## A345999.P15123299505597993790

`A076942(A008574(n+1))/A345998(n+1)`
-/

namespace A345999.P15123299505597993790
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076942 (A008574 (n + 1)).toNat : ℚ) / (A345998 (n + 1) : ℚ)

end

end A345999.P15123299505597993790

/-! ## A345999.P17405832323490563273

`A344006((n+1)*A345998(n+1))`
-/

namespace A345999.P17405832323490563273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344006 ((n + 1 : ℤ) * A345998 (n + 1)).toNat

end

end A345999.P17405832323490563273

/-! ## A345999.P8322110272262707070

`A345993(A345988(n+1))/A345993(n+1)`
-/

namespace A345999.P8322110272262707070
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A345993 (A345988 (n + 1)).toNat : ℚ) / (A345993 (n + 1) : ℚ)

end

end A345999.P8322110272262707070

/-! ## A345999.P14182962407019972744

`A344006(n+1)/A345992(A345988(n+1))*A345992(n+1)`
-/

namespace A345999.P14182962407019972744
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344006 (n + 1) : ℚ) / (A345992 (A345988 (n + 1)).toNat : ℚ) * (A345992 (n + 1) : ℚ)

end

end A345999.P14182962407019972744

