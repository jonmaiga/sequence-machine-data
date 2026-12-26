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
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C045
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
import Seq.B000.C052
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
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
import Tactics.Generated.floor_residues_references
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.unfold_grind_references
import Tactics.Generated.unfold_ring
import Tactics.Generated.window7_closers_references
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A371000: a(n) are the records of the number of addends of the form j*(j+1)/2 (A000217) producing a sequence of consecutive composites starting at A370999(n).

The programs for A371000, there is no canonical definition to state claims against.
-/

/-! ## A371000.P15774650760870472802

`lt[n/gcd(3, n), row(A000010(3*n+2))]`
-/

namespace A371000.P15774650760870472802
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Nat.gcd 3 n : ℚ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A000010 (3 * n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A371000.P15774650760870472802

/-! ## A371000.P7333989395844142730

`A130482(lt[A353700(n+2), A205533(n+1)])`
-/

namespace A371000.P7333989395844142730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353700 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130482 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A371000.P7333989395844142730

/-! ## A371000.P9073444226054059192

`lt[A000926(n+1), A333396(A333363(n+3))]`
-/

namespace A371000.P9073444226054059192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000926 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333396 (A333363 (n + 3)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A371000.P9073444226054059192

/-! ## A371000.P13197206141777288767

`lt[A375740(n+1), A333354(A333363(n+3))]`
-/

namespace A371000.P13197206141777288767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375740 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333354 (A333363 (n + 3)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A371000.P13197206141777288767

/-! ## A371000.P9735545128170621904

`lt[A000051(n), A380242(A059126(2*(n+2)))]`
-/

namespace A371000.P9735545128170621904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380242 (A059126 (2 * (n + 2))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A371000.P9735545128170621904

/-!
# A371001: Least number k such that the number m of consecutive composite sums k + j^2, j = 0, ..., m is a new maximum.

The programs for A371001, there is no canonical definition to state claims against.
-/

/-! ## A371001.P6151581514762376179

`eq[A000005(n+1), A253092(A257801(n+1))]`
-/

namespace A371001.P6151581514762376179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253092 (A257801 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A371001.P6151581514762376179

/-!
# A371002: a(n) are the records of the number of square addends producing a sequence of consecutive composites starting at A371001(n).

The programs for A371002, there is no canonical definition to state claims against.
-/

/-! ## A371002.P4046286968835232998

`record[A056898(n+1)-1]`
-/

namespace A371002.P4046286968835232998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056898 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A371002.P4046286968835232998

/-! ## A371002.P1396002858864772771

`record[sqrt(A056897(n))-1]`
-/

namespace A371002.P1396002858864772771
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A056897 n : ℝ) - 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A371002.P1396002858864772771

/-! ## A371002.P3395497525776135987

`A316568(A371001(n+1))`
-/

namespace A371002.P3395497525776135987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316568 (A371001 (n + 1)).toNat

end

end A371002.P3395497525776135987

/-! ## A371002.P17730272906667750879

`record[A085099(n+1)-A014963(n+1)²]`
-/

namespace A371002.P17730272906667750879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085099 (n + 1) - A014963 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A371002.P17730272906667750879

/-! ## A371002.P2910527470200957868

`A214526(record[A056897(n)])`
-/

namespace A371002.P2910527470200957868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056897 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214526 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A371002.P2910527470200957868

/-!
# A371003: a(n) = binomial(2*n-1,n) - binomial(n,2)*(binomial(n-1,2) + 2) - 1.

The programs for A371003, the canonical program `A371003.P568380792560173461` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371003 has offset 1).

The definition of A371003 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(2*(n+1)-1, n+1)-C(n+1, 2)*(C(n, 2)+2)-1` (program `A371003.P568380792560173461`, by `A371003.P568380792560173461.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A371003.P568380792560173461

`C(2*(n+1)-1, n+1)-C(n+1, 2)*(C(n, 2)+2)-1`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371003

/-- `C(2*(n+1)-1, n+1)-C(n+1, 2)*(C(n, 2)+2)-1` -/
def P568380792560173461.Spec : Prop :=
  ∀ n, P568380792560173461.a n = A371003 (n + 1)

theorem P568380792560173461.correct : P568380792560173461.Spec := by
  intro n
  simp only [A371003, Nat.add_sub_cancel]

end A371003

/-! ## A371003.P8477106072105291428

`∏[4-2/(n+1)]/2-(∑[2*n]+1)-A006011(n)`
-/

namespace A371003.P8477106072105291428
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 - 2 / (n + 1 : ℚ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) / 2 - ((∑ j ∈ Finset.range (n + 1), f2 j + 1 : ℕ) : ℚ) - (A006011 n : ℚ)

end

end A371003.P8477106072105291428

namespace A371003

/-- `∏[4-2/(n+1)]/2-(∑[2*n]+1)-A006011(n)` -/
def P8477106072105291428.Spec : Prop :=
  ∀ n, P8477106072105291428.a n = (A371003 (n + 1) : ℚ)

end A371003

/-! ## A371003.P9792990668283300462

`A010763(n)-A352405(n+1)`
-/

namespace A371003.P9792990668283300462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010763 n - A352405 (n + 1)

end

end A371003.P9792990668283300462

namespace A371003

/-- `A010763(n)-A352405(n+1)` -/
def P9792990668283300462.Spec : Prop :=
  ∀ n, P9792990668283300462.a n = A371003 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P9792990668283300462.correct : P9792990668283300462.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A371003] [A371003.P9792990668283300462.a, A371003.P568380792560173461.a] [A010763, A010763.P16190016592179271421.a, A352405, A352405.P8942584792095966573.a]

end A371003

/-! ## A371003.P6606696291920668039

`C(2*n+1, n)-(∑[2*n]+1)-A006011(n)`
-/

namespace A371003.P6606696291920668039
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n + 1) n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℤ) - A006011 n

end

end A371003.P6606696291920668039

namespace A371003

/-- `C(2*n+1, n)-(∑[2*n]+1)-A006011(n)` -/
def P6606696291920668039.Spec : Prop :=
  ∀ n, P6606696291920668039.a n = A371003 (n + 1)

end A371003

/-! ## A371003.P11598893108877208261

`C(2*n+1, n)-(2*∑[n]+1)-A054925(n²)`
-/

namespace A371003.P11598893108877208261
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n + 1) n : ℤ) - ((2 * (∑ j ∈ Finset.range (n + 1), f1 j) + 1 : ℕ) : ℤ) - A054925 (n ^ 2)

end

end A371003.P11598893108877208261

namespace A371003

/-- `C(2*n+1, n)-(2*∑[n]+1)-A054925(n²)` -/
def P11598893108877208261.Spec : Prop :=
  ∀ n, P11598893108877208261.a n = A371003 (n + 1)

end A371003

/-! ## A371003.P6210084088019413919

`A352027(n+1)-A054925(n²)`
-/

namespace A371003.P6210084088019413919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352027 (n + 1) - A054925 (n ^ 2)

end

end A371003.P6210084088019413919

namespace A371003

/-- `A352027(n+1)-A054925(n²)` -/
def P6210084088019413919.Spec : Prop :=
  ∀ n, P6210084088019413919.a n = A371003 (n + 1)

end A371003

/-!
# A371004: Fourth powers whose digital sum is also a fourth power.

The programs for A371004, there is no canonical definition to state claims against.
-/

/-! ## A371004.P8106376237826721280

`A371047(n+1)^4`
-/

namespace A371004.P8106376237826721280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371047 (n + 1) ^ 4

end

end A371004.P8106376237826721280

/-! ## A371004.P7754372969484740181

`A371047(1+n)²²`
-/

namespace A371004.P7754372969484740181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A371047 (1 + n) ^ 2) ^ 2

end

end A371004.P7754372969484740181

/-! ## A371004.P13531506440780548373

`A000583(A371047(1+n))`
-/

namespace A371004.P13531506440780548373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000583 (A371047 (1 + n)).toNat

end

end A371004.P13531506440780548373

/-!
# A371005: Expansion of e.g.f. (1/x) * Series_Reversion( x/(2*exp(x) - 1) ).

The programs for A371005, the canonical program `A371005.P14141888098404723715` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371005 has offset 0).

The definition of A371005 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371005.P14141888098404723715

`1/(n+1)*∑{#}[n+1, 2^#*(-1)^(n+1-#)*#^n*C(n+1, #)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371005

/-- `1/(n+1)*∑{#}[n+1, 2^#*(-1)^(n+1-#)*#^n*C(n+1, #)]` -/
def P14141888098404723715.Spec : Prop :=
  ∀ n, P14141888098404723715.a n = (A371005 n : ℚ)

end A371005

/-! ## A371005.P11430428966533933931

`A052316(1+n)/(1+n)`
-/

namespace A371005.P11430428966533933931
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052316 (1 + n) : ℚ) / (1 + n : ℚ)

end

end A371005.P11430428966533933931

namespace A371005

/-- `A052316(1+n)/(1+n)` -/
def P11430428966533933931.Spec : Prop :=
  ∀ n, P11430428966533933931.a n = (A371005 n : ℚ)

end A371005

/-!
# A371006: Expansion of e.g.f. (1/x) * Series_Reversion( x/(3*exp(x) - 2) ).

The programs for A371006, the canonical program `A371006.P13288502926212654327` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371006 has offset 0).

The definition of A371006 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371006.P13288502926212654327

`1/(n+1)*∑{#}[n+1, 3^#*(-2)^(n+1-#)*#^n*C(n+1, #)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371006

/-- `1/(n+1)*∑{#}[n+1, 3^#*(-2)^(n+1-#)*#^n*C(n+1, #)]` -/
def P13288502926212654327.Spec : Prop :=
  ∀ n, P13288502926212654327.a n = (A371006 n : ℚ)

end A371006

/-!
# A371007: Expansion of e.g.f. (1/x) * Series_Reversion( 2*x/(3*exp(2*x) - 1) ).

The programs for A371007, there is no canonical definition to state claims against.
-/

/-! ## A371007.P12271082365373889772

`A239053(n*a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A371007.P12271082365373889772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A239053 ((n : ℤ) * a (n - 1)).toNat

end

end A371007.P12271082365373889772

/-!
# A371008: Expansion of e.g.f. (1/x) * Series_Reversion( x/(3 - 2*exp(x)) ).

The programs for A371008, the canonical program `A371008.P16391979937888815012` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371008 has offset 0).

The definition of A371008 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371008.P16391979937888815012

`1/(n+1)*∑{#}[n+1, (-2)^#*3^(n+1-#)*#^n*C(n+1, #)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371008

/-- `1/(n+1)*∑{#}[n+1, (-2)^#*3^(n+1-#)*#^n*C(n+1, #)]` -/
def P16391979937888815012.Spec : Prop :=
  ∀ n, P16391979937888815012.a n = (A371008 n : ℚ)

end A371008

/-!
# A371010: Powerful numbers that are the sum of 2 squares.

The programs for A371010, there is no canonical definition to state claims against.
-/

/-! ## A371010.P2727398081760920643

`filter[A001694(n+1), A229062(#)]`
-/

namespace A371010.P2727398081760920643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A229062 (f1 j).toNat = 1) n)

end

end A371010.P2727398081760920643

/-! ## A371010.P14456303459016157183

`∩[A001694(n+1), A020668(n+1)]`
-/

namespace A371010.P14456303459016157183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020668 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371010.P14456303459016157183

/-! ## A371010.P5883329187767771825

`∩[A020668(n+1), A335851(n+1)]`
-/

namespace A371010.P5883329187767771825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020668 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335851 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371010.P5883329187767771825

/-! ## A371010.P970834802815112171

`∩[A001481(n+1), A001694(n+1)]`
-/

namespace A371010.P970834802815112171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371010.P970834802815112171

/-! ## A371010.P18162430487638103793

`record[A057521(A001481(n+2))]`
-/

namespace A371010.P18162430487638103793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057521 (A001481 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A371010.P18162430487638103793

/-! ## A371010.P7991774075387401087

`filter[A245226(n+1), A112526(#)]`
-/

namespace A371010.P7991774075387401087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245226 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A112526 (f1 j).toNat = 1) n)

end

end A371010.P7991774075387401087

/-! ## A371010.P13499648332939422573

`filter[A001481(n+2), A112526(#)]`
-/

namespace A371010.P13499648332939422573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A112526 (f1 j).toNat = 1) n)

end

end A371010.P13499648332939422573

/-! ## A371010.P1321795041978038187

`filter[A020668(n+2), A112526(#)]`
-/

namespace A371010.P1321795041978038187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020668 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A112526 (f1 j).toNat = 1) n)

end

end A371010.P1321795041978038187

/-!
# A371011: Cubefull numbers that are the sum of 2 squares.

The programs for A371011, there is no canonical definition to state claims against.
-/

/-! ## A371011.P10433625952997906255

`∩[A036966(n+1), A371010(n+1)]`
-/

namespace A371011.P10433625952997906255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371010 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371011.P10433625952997906255

/-! ## A371011.P6867361592502262733

`filter[A036966(1+n), A229062(#)]`
-/

namespace A371011.P6867361592502262733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036966 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A229062 (f1 j).toNat = 1) n)

end

end A371011.P6867361592502262733

/-! ## A371011.P14584383564143879580

`∩[A020668(n+1), A036966(n+1)]`
-/

namespace A371011.P14584383564143879580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020668 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036966 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371011.P14584383564143879580

/-! ## A371011.P15222477925361256277

`∩[A001481(n+1), A036966(n+1)]`
-/

namespace A371011.P15222477925361256277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036966 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371011.P15222477925361256277

/-! ## A371011.P10346952849958595725

`∩[A337050(n+1), A371010(n+1)]`
-/

namespace A371011.P10346952849958595725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337050 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371010 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371011.P10346952849958595725

/-!
# A371012: The largest prime that divides the n-th number that is the sum of 2 squares; a(2) = 1.

The programs for A371012, the canonical program `A371012.P16977232108696174586` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371012 has offset 2).

The definition of A371012 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001481, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A371012.P16977232108696174586

`A006530(A001481(n+2))`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A371012

/-- `A006530(A001481(n+2))` -/
def P16977232108696174586.Spec : Prop :=
  ∀ n, P16977232108696174586.a n = A371012 (n + 2)

theorem P16977232108696174586.correct : P16977232108696174586.Spec := by
  intro n
  simp only [A371012, Nat.add_sub_cancel]

end A371012

/-! ## A371012.P15977334225711341083

`A085392(A128106(n+2))`
-/

namespace A371012.P15977334225711341083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085392 (A128106 (n + 2)).toNat

end

end A371012.P15977334225711341083

namespace A371012

/-- `A085392(A128106(n+2))` -/
def P15977334225711341083.Spec : Prop :=
  ∀ n, P15977334225711341083.a n = A371012 (n + 2)

end A371012

/-! ## A371012.P4950957848276540036

`A082061(A125110(n+2))`
-/

namespace A371012.P4950957848276540036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082061 (A125110 (n + 2)).toNat

end

end A371012.P4950957848276540036

namespace A371012

/-- `A082061(A125110(n+2))` -/
def P4950957848276540036.Spec : Prop :=
  ∀ n, P4950957848276540036.a n = A371012 (n + 2)

end A371012

/-!
# A371013: Numbers that are the sum of 2 squares and divisible by the square of their largest prime factor.

The programs for A371013, the canonical program `A371013.P5118320829727294357` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371013 has offset 1).

The definition of A371013 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 508 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A371013.P7166310092789652537

`∩[A070003(n+1), A034023(n)]`
-/

namespace A371013.P7166310092789652537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070003 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034023 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371013.P7166310092789652537

namespace A371013

/-- `∩[A070003(n+1), A034023(n)]` -/
def P7166310092789652537.Spec : Prop :=
  ∀ n, (P7166310092789652537.a n : ℤ) = A371013 (n + 1)

end A371013

/-! ## A371013.P14117709921805322594

`filter[A034023(n), A319988(#)]`
-/

namespace A371013.P14117709921805322594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034023 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A319988 (f1 j).toNat = 1) n)

end

end A371013.P14117709921805322594

namespace A371013

/-- `filter[A034023(n), A319988(#)]` -/
def P14117709921805322594.Spec : Prop :=
  ∀ n, P14117709921805322594.a n = A371013 (n + 1)

end A371013

/-! ## A371013.P3302507237556790504

`filter[A070003(1+n), A229062(#)]`
-/

namespace A371013.P3302507237556790504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070003 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A229062 (f1 j).toNat = 1) n)

end

end A371013.P3302507237556790504

namespace A371013

/-- `filter[A070003(1+n), A229062(#)]` -/
def P3302507237556790504.Spec : Prop :=
  ∀ n, P3302507237556790504.a n = A371013 (n + 1)

end A371013

/-! ## A371013.P5118320829727294357

`filter[A001481(n+2), A319988(#)]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A371013

/-- `filter[A001481(n+2), A319988(#)]` -/
def P5118320829727294357.Spec : Prop :=
  ∀ n, P5118320829727294357.a n = A371013 (n + 1)

theorem P5118320829727294357.correct : P5118320829727294357.Spec := by
  intro n
  simp only [A371013, Nat.add_sub_cancel]

end A371013

/-! ## A371013.P10352304015553485503

`∩[A001481(n+1), A070003(n+1)]`
-/

namespace A371013.P10352304015553485503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070003 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371013.P10352304015553485503

namespace A371013

/-- `∩[A001481(n+1), A070003(n+1)]` -/
def P10352304015553485503.Spec : Prop :=
  ∀ n, (P10352304015553485503.a n : ℤ) = A371013 (n + 1)

end A371013

/-!
# A371014: The number of divisors of n that are the sum of 2 squares.

The programs for A371014, the canonical program `A371014.P12085375655819341200` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371014 has offset 1).

The definition of A371014 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A371014.P12085375655819341200

`∑{d}[1+n, A229062(#)]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A371014

/-- `∑{d}[1+n, A229062(#)]` -/
def P12085375655819341200.Spec : Prop :=
  ∀ n, P12085375655819341200.a n = A371014 (n + 1)

theorem P12085375655819341200.correct : P12085375655819341200.Spec := by
  intro n
  simp only [A371014, Nat.add_sub_cancel]

end A371014

/-! ## A371014.P18407573729890749531

`∑{d}[n+1, A010052(A262678(#))]`
-/

namespace A371014.P18407573729890749531
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A010052 (A262678 d).toNat

end

end A371014.P18407573729890749531

namespace A371014

/-- `∑{d}[n+1, A010052(A262678(#))]` -/
def P18407573729890749531.Spec : Prop :=
  ∀ n, P18407573729890749531.a n = A371014 (n + 1)

end A371014

/-! ## A371014.P308907681746812437

`A000005(lcm(A000188(n+1), A072436(n+1)))`
-/

namespace A371014.P308907681746812437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (Int.lcm (A000188 (n + 1)) (A072436 (n + 1)))

end

end A371014.P308907681746812437

namespace A371014

/-- `A000005(lcm(A000188(n+1), A072436(n+1)))` -/
def P308907681746812437.Spec : Prop :=
  ∀ n, P308907681746812437.a n = A371014 (n + 1)

end A371014

/-! ## A371014.P126337812903891948

`A065704(lcm(A005940(3*(n+1)), A318456(2*n+1)))`
-/

namespace A371014.P126337812903891948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065704 (Int.lcm (A005940 (3 * (n + 1))) (A318456 (2 * n + 1)))

end

end A371014.P126337812903891948

namespace A371014

/-- `A065704(lcm(A005940(3*(n+1)), A318456(2*n+1)))` -/
def P126337812903891948.Spec : Prop :=
  ∀ n, P126337812903891948.a n = A371014 (n + 1)

end A371014

/-! ## A371014.P13094722692508713020

`A124778(A056962(n+1))+A124763(3*n+2)`
-/

namespace A371014.P13094722692508713020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124778 (A056962 (n + 1)).toNat + A124763 (3 * n + 2)

end

end A371014.P13094722692508713020

namespace A371014

/-- `A124778(A056962(n+1))+A124763(3*n+2)` -/
def P13094722692508713020.Spec : Prop :=
  ∀ n, P13094722692508713020.a n = A371014 (n + 1)

end A371014

/-!
# A371015: The largest divisor of n that is the sum of 2 squares.

The programs for A371015, the canonical program `A371015.P13355970796855090247` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371015 has offset 1).

The definition of A371015 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A363340, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A371015.P13355970796855090247

`(n+1)/A363340(n+1)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A371015

/-- `(n+1)/A363340(n+1)` -/
def P13355970796855090247.Spec : Prop :=
  ∀ n, P13355970796855090247.a n = (A371015 (n + 1) : ℚ)

end A371015

/-! ## A371015.P1280142282433217835

`(1+n)²/A390693(n+1)`
-/

namespace A371015.P1280142282433217835
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 + n) ^ 2 : ℚ) / (A390693 (n + 1) : ℚ)

end

end A371015.P1280142282433217835

namespace A371015

/-- `(1+n)²/A390693(n+1)` -/
def P1280142282433217835.Spec : Prop :=
  ∀ n, P1280142282433217835.a n = (A371015 (n + 1) : ℚ)

end A371015

/-! ## A371015.P17223457377747041692

`(1+n)/A097706(A364900(n))`
-/

namespace A371015.P17223457377747041692
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / (A097706 (A364900 n).toNat : ℚ)

end

end A371015.P17223457377747041692

namespace A371015

/-- `(1+n)/A097706(A364900(n))` -/
def P17223457377747041692.Spec : Prop :=
  ∀ n, P17223457377747041692.a n = (A371015 (n + 1) : ℚ)

end A371015

/-! ## A371015.P13404964536142207728

`(1+n)/A097706(A007913(1+n))`
-/

namespace A371015.P13404964536142207728
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / (A097706 (A007913 (1 + n)).toNat : ℚ)

end

end A371015.P13404964536142207728

namespace A371015

/-- `(1+n)/A097706(A007913(1+n))` -/
def P13404964536142207728.Spec : Prop :=
  ∀ n, P13404964536142207728.a n = (A371015 (n + 1) : ℚ)

end A371015

/-! ## A371015.P2366529389407157691

`(n+1)/A245474(A097706(n+1))`
-/

namespace A371015.P2366529389407157691
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A245474 (A097706 (n + 1)).toNat : ℚ)

end

end A371015.P2366529389407157691

namespace A371015

/-- `(n+1)/A245474(A097706(n+1))` -/
def P2366529389407157691.Spec : Prop :=
  ∀ n, P2366529389407157691.a n = (A371015 (n + 1) : ℚ)

end A371015

/-! ## A371015.P13415127760013270224

`(n+1)/A170819(A245474(n+1))`
-/

namespace A371015.P13415127760013270224
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A170819 (A245474 (n + 1)).toNat : ℚ)

end

end A371015.P13415127760013270224

namespace A371015

/-- `(n+1)/A170819(A245474(n+1))` -/
def P13415127760013270224.Spec : Prop :=
  ∀ n, P13415127760013270224.a n = (A371015 (n + 1) : ℚ)

end A371015

/-! ## A371015.P12869942656762147080

`lcm(A008833(n+1), A072436(n+1))`
-/

namespace A371015.P12869942656762147080
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A008833 (n + 1)) (A072436 (n + 1))

end

end A371015.P12869942656762147080

namespace A371015

/-- `lcm(A008833(n+1), A072436(n+1))` -/
def P12869942656762147080.Spec : Prop :=
  ∀ n, (P12869942656762147080.a n : ℤ) = A371015 (n + 1)

end A371015

/-! ## A371015.P3502706339596170332

`(n+1)/A097706(A037449(n+1))`
-/

namespace A371015.P3502706339596170332
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A097706 (A037449 (n + 1)).toNat : ℚ)

end

end A371015.P3502706339596170332

namespace A371015

/-- `(n+1)/A097706(A037449(n+1))` -/
def P3502706339596170332.Spec : Prop :=
  ∀ n, P3502706339596170332.a n = (A371015 (n + 1) : ℚ)

end A371015

/-! ## A371015.P9677436192569535889

`(n+1)/A097706((n+1)/∑{#}[n, floor((#+1)²/(n+1))-floor(((#+1)²-1)/(n+1))]²)`
-/

namespace A371015.P9677436192569535889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A097706 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (((∑ k ∈ Finset.range (f1 n + 1), (⌊((k + 1) ^ 2 : ℚ) / (n + 1 : ℚ)⌋ - ⌊(((k + 1) ^ 2 : ℤ) - 1 : ℚ) / (n + 1 : ℚ)⌋)) ^ 2 : ℤ) : ℚ))).toNat : ℚ)

end

end A371015.P9677436192569535889

namespace A371015

/-- `(n+1)/A097706((n+1)/∑{#}[n, floor((#+1)²/(n+1))-floor(((#+1)²-1)/(n+1))]²)` -/
def P9677436192569535889.Spec : Prop :=
  ∀ n, P9677436192569535889.a n = (A371015 (n + 1) : ℚ)

end A371015

/-! ## A371015.P10129837149637277996

`(n+1)/A170819((n+1)/∑{#}[n, floor((#+1)²/(n+1))-floor(((#+1)²-1)/(n+1))]²)`
-/

namespace A371015.P10129837149637277996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A170819 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (((∑ k ∈ Finset.range (f1 n + 1), (⌊((k + 1) ^ 2 : ℚ) / (n + 1 : ℚ)⌋ - ⌊(((k + 1) ^ 2 : ℤ) - 1 : ℚ) / (n + 1 : ℚ)⌋)) ^ 2 : ℤ) : ℚ))).toNat : ℚ)

end

end A371015.P10129837149637277996

namespace A371015

/-- `(n+1)/A170819((n+1)/∑{#}[n, floor((#+1)²/(n+1))-floor(((#+1)²-1)/(n+1))]²)` -/
def P10129837149637277996.Spec : Prop :=
  ∀ n, P10129837149637277996.a n = (A371015 (n + 1) : ℚ)

end A371015

/-!
# A371016: Centered square numbers which are semiprime.

The programs for A371016, the canonical program `A371016.P1608520957878014912` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371016 has offset 1).

The definition of A371016 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3705 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A371016.P1608520957878014912

`A099776(A108769(1+n))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A371016

/-- `A099776(A108769(1+n))` -/
def P1608520957878014912.Spec : Prop :=
  ∀ n, P1608520957878014912.a n = A371016 (n + 1)

theorem P1608520957878014912.correct : P1608520957878014912.Spec := by
  intro n
  simp only [A371016, Nat.add_sub_cancel]

end A371016

/-! ## A371016.P14039102908251075695

`A001844(A108769(n+1))`
-/

namespace A371016.P14039102908251075695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001844 (A108769 (n + 1)).toNat

end

end A371016.P14039102908251075695

namespace A371016

/-- `A001844(A108769(n+1))` -/
def P14039102908251075695.Spec : Prop :=
  ∀ n, P14039102908251075695.a n = A371016 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P14039102908251075695.correct : P14039102908251075695.Spec := by
  sequence_tactic Tactics.window7_closers_references [A371016] [A371016.P14039102908251075695.a, A371016.P1608520957878014912.a] [A001844, A001844.P5037395199076350534.a, A099776, A099776.P2051460282799887681.a, A108769, A108769.P354061444668757173.f1, A108769.P354061444668757173.f2, A108769.P354061444668757173.a, A309332, A309332.P8696043785207923791.a, A110654, A110654.P360289776162656549.a, A160651, A160651.P14045430326735677047.f1, A160651.P14045430326735677047.a, A147810, A147810.P3662463774335131867.a]

end A371016

/-! ## A371016.P4037395513035689284

`∩[A121387(n+1), A000982(n)]`
-/

namespace A371016.P4037395513035689284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121387 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000982 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371016.P4037395513035689284

namespace A371016

/-- `∩[A121387(n+1), A000982(n)]` -/
def P4037395513035689284.Spec : Prop :=
  ∀ n, (P4037395513035689284.a n : ℤ) = A371016 (n + 1)

end A371016

/-! ## A371016.P8305490539780505434

`∩[A121387(n+1), A001844(n)]`
-/

namespace A371016.P8305490539780505434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121387 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001844 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371016.P8305490539780505434

namespace A371016

/-- `∩[A121387(n+1), A001844(n)]` -/
def P8305490539780505434.Spec : Prop :=
  ∀ n, (P8305490539780505434.a n : ℤ) = A371016 (n + 1)

end A371016

/-! ## A371016.P12460334389615264879

`∩[A121387(n+1), A030978(n)]`
-/

namespace A371016.P12460334389615264879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121387 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030978 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371016.P12460334389615264879

namespace A371016

/-- `∩[A121387(n+1), A030978(n)]` -/
def P12460334389615264879.Spec : Prop :=
  ∀ n, (P12460334389615264879.a n : ℤ) = A371016 (n + 1)

end A371016

/-! ## A371016.P3341461090617048254

`∩[A121387(n+1), A104563(n)]`
-/

namespace A371016.P3341461090617048254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121387 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104563 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371016.P3341461090617048254

namespace A371016

/-- `∩[A121387(n+1), A104563(n)]` -/
def P3341461090617048254.Spec : Prop :=
  ∀ n, (P3341461090617048254.a n : ℤ) = A371016 (n + 1)

end A371016

/-! ## A371016.P18406605340278366740

`∩[A121387(n+1), A266723(n)]`
-/

namespace A371016.P18406605340278366740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121387 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266723 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371016.P18406605340278366740

namespace A371016

/-- `∩[A121387(n+1), A266723(n)]` -/
def P18406605340278366740.Spec : Prop :=
  ∀ n, (P18406605340278366740.a n : ℤ) = A371016 (n + 1)

end A371016

/-! ## A371016.P16289460790150917489

`∩[A121387(n+1), A266725(n)]`
-/

namespace A371016.P16289460790150917489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121387 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266725 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371016.P16289460790150917489

namespace A371016

/-- `∩[A121387(n+1), A266725(n)]` -/
def P16289460790150917489.Spec : Prop :=
  ∀ n, (P16289460790150917489.a n : ℤ) = A371016 (n + 1)

end A371016

/-! ## A371016.P10097149433892903977

`∩[A031878(n+1), A121387(n+1)]`
-/

namespace A371016.P10097149433892903977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031878 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121387 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371016.P10097149433892903977

namespace A371016

/-- `∩[A031878(n+1), A121387(n+1)]` -/
def P10097149433892903977.Spec : Prop :=
  ∀ n, (P10097149433892903977.a n : ℤ) = A371016 (n + 1)

end A371016

/-! ## A371016.P5746690122005943031

`∩[A087327(n+1), A121387(n+1)]`
-/

namespace A371016.P5746690122005943031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087327 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121387 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371016.P5746690122005943031

namespace A371016

/-- `∩[A087327(n+1), A121387(n+1)]` -/
def P5746690122005943031.Spec : Prop :=
  ∀ n, (P5746690122005943031.a n : ℤ) = A371016 (n + 1)

end A371016

/-! ## A371016.P11605106157864793875

`∩[A099776(n+1), A121387(n+1)]`
-/

namespace A371016.P11605106157864793875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099776 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121387 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371016.P11605106157864793875

namespace A371016

/-- `∩[A099776(n+1), A121387(n+1)]` -/
def P11605106157864793875.Spec : Prop :=
  ∀ n, (P11605106157864793875.a n : ℤ) = A371016 (n + 1)

end A371016

/-! ## A371016.P5402412738981232934

`∩[A109094(n+1), A121387(n+1)]`
-/

namespace A371016.P5402412738981232934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109094 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121387 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371016.P5402412738981232934

namespace A371016

/-- `∩[A109094(n+1), A121387(n+1)]` -/
def P5402412738981232934.Spec : Prop :=
  ∀ n, (P5402412738981232934.a n : ℤ) = A371016 (n + 1)

end A371016

/-! ## A371016.P17278125965981259561

`∩[A121387(n+1), A166080(n+1)]`
-/

namespace A371016.P17278125965981259561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121387 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166080 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371016.P17278125965981259561

namespace A371016

/-- `∩[A121387(n+1), A166080(n+1)]` -/
def P17278125965981259561.Spec : Prop :=
  ∀ n, (P17278125965981259561.a n : ℤ) = A371016 (n + 1)

end A371016

/-! ## A371016.P4252561741790237551

`∩[A121387(n+1), A236283(n+1)]`
-/

namespace A371016.P4252561741790237551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121387 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236283 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371016.P4252561741790237551

namespace A371016

/-- `∩[A121387(n+1), A236283(n+1)]` -/
def P4252561741790237551.Spec : Prop :=
  ∀ n, (P4252561741790237551.a n : ℤ) = A371016 (n + 1)

end A371016

/-! ## A371016.P11028148368146126513

`∩[A121387(n+1), A301758(n+1)]`
-/

namespace A371016.P11028148368146126513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121387 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301758 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371016.P11028148368146126513

namespace A371016

/-- `∩[A121387(n+1), A301758(n+1)]` -/
def P11028148368146126513.Spec : Prop :=
  ∀ n, (P11028148368146126513.a n : ℤ) = A371016 (n + 1)

end A371016

/-! ## A371016.P7278371873692385868

`∩[A121387(n+1), A340528(n+1)]`
-/

namespace A371016.P7278371873692385868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121387 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340528 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371016.P7278371873692385868

namespace A371016

/-- `∩[A121387(n+1), A340528(n+1)]` -/
def P7278371873692385868.Spec : Prop :=
  ∀ n, (P7278371873692385868.a n : ℤ) = A371016 (n + 1)

end A371016

/-! ## A371016.P17933523828608118180

`∩[A121387(n+1), A348484(n+1)]`
-/

namespace A371016.P17933523828608118180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121387 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348484 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371016.P17933523828608118180

namespace A371016

/-- `∩[A121387(n+1), A348484(n+1)]` -/
def P17933523828608118180.Spec : Prop :=
  ∀ n, (P17933523828608118180.a n : ℤ) = A371016 (n + 1)

end A371016

/-! ## A371016.P4034016471388329671

`∩[A001844(n), A085625(n+1)]`
-/

namespace A371016.P4034016471388329671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001844 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085625 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371016.P4034016471388329671

namespace A371016

/-- `∩[A001844(n), A085625(n+1)]` -/
def P4034016471388329671.Spec : Prop :=
  ∀ n, (P4034016471388329671.a n : ℤ) = A371016 (n + 1)

end A371016

/-! ## A371016.P13723613916774695535

`∩[A085625(n+1), A266723(n)]`
-/

namespace A371016.P13723613916774695535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085625 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266723 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371016.P13723613916774695535

namespace A371016

/-- `∩[A085625(n+1), A266723(n)]` -/
def P13723613916774695535.Spec : Prop :=
  ∀ n, (P13723613916774695535.a n : ℤ) = A371016 (n + 1)

end A371016

/-! ## A371016.P11389640014657835445

`∩[A085625(n+1), A099776(n+1)]`
-/

namespace A371016.P11389640014657835445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085625 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099776 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371016.P11389640014657835445

namespace A371016

/-- `∩[A085625(n+1), A099776(n+1)]` -/
def P11389640014657835445.Spec : Prop :=
  ∀ n, (P11389640014657835445.a n : ℤ) = A371016 (n + 1)

end A371016

/-!
# A371017: The second row of generalized Knuth's old sum.

The programs for A371017, the canonical program `A371017.P11316669434621766616` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371017 has offset 1).

The definition of A371017 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371017.P11316669434621766616

`4*(8*(n+1)-3)*C(2*(n+1)-2, n)*C(2*(n+1)+1, 2*(n+1)-2)/(n+1)`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371017

/-- `4*(8*(n+1)-3)*C(2*(n+1)-2, n)*C(2*(n+1)+1, 2*(n+1)-2)/(n+1)` -/
def P11316669434621766616.Spec : Prop :=
  ∀ n, P11316669434621766616.a n = (A371017 (n + 1) : ℚ)

end A371017

/-! ## A371017.P10572302603152977507

`A002802(n)*A008574(A004766(2*n+1))`
-/

namespace A371017.P10572302603152977507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002802 n * A008574 (A004766 (2 * n + 1)).toNat

end

end A371017.P10572302603152977507

namespace A371017

/-- `A002802(n)*A008574(A004766(2*n+1))` -/
def P10572302603152977507.Spec : Prop :=
  ∀ n, P10572302603152977507.a n = A371017 (n + 1)

end A371017

/-! ## A371017.P6089061378461804970

`A002802(n)*A005843(A301694(3*n+2))`
-/

namespace A371017.P6089061378461804970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002802 n * A005843 (A301694 (3 * n + 2)).toNat

end

end A371017.P6089061378461804970

namespace A371017

/-- `A002802(n)*A005843(A301694(3*n+2))` -/
def P6089061378461804970.Spec : Prop :=
  ∀ n, P6089061378461804970.a n = A371017 (n + 1)

end A371017

/-!
# A371018: Expansion of e.g.f. (1/x) * Series_Reversion( x/(1 + x^2*exp(x)) ).

The programs for A371018, the canonical program `A371018.P1909938632948627039` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371018 has offset 0).

The definition of A371018 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371018.P1909938632948627039

`n!/(n+1)*∑{#}[floor(n/2), #^(n-2*#)*C(n+1, #)/(n-2*#)!]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371018

/-- `n!/(n+1)*∑{#}[floor(n/2), #^(n-2*#)*C(n+1, #)/(n-2*#)!]` -/
def P1909938632948627039.Spec : Prop :=
  ∀ n, P1909938632948627039.a n = (A371018 n : ℚ)

end A371018

/-! ## A371018.P8705722916576021499

`A069557(A001405(n))-n`
-/

namespace A371018.P8705722916576021499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069557 (A001405 n).toNat - (n : ℤ)

end

end A371018.P8705722916576021499

namespace A371018

/-- `A069557(A001405(n))-n` -/
def P8705722916576021499.Spec : Prop :=
  ∀ n, P8705722916576021499.a n = A371018 n

end A371018

/-!
# A371019: Expansion of e.g.f. (1/x) * Series_Reversion( x/(1 + x^3*exp(x)) ).

The programs for A371019, the canonical program `A371019.P18061312400194273619` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371019 has offset 0).

The definition of A371019 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371019.P18061312400194273619

`n!/(n+1)*∑{#}[floor(n/3), #^(n-3*#)*C(n+1, #)/(n-3*#)!]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371019

/-- `n!/(n+1)*∑{#}[floor(n/3), #^(n-3*#)*C(n+1, #)/(n-3*#)!]` -/
def P18061312400194273619.Spec : Prop :=
  ∀ n, P18061312400194273619.a n = (A371019 n : ℚ)

end A371019

/-! ## A371019.P10170357540786005109

`A263273(A370985(n))`
-/

namespace A371019.P10170357540786005109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263273 (A370985 n).toNat

end

end A371019.P10170357540786005109

namespace A371019

/-- `A263273(A370985(n))` -/
def P10170357540786005109.Spec : Prop :=
  ∀ n, P10170357540786005109.a n = A371019 n

end A371019

/-!
# A371020: Expansion of e.g.f. (1/x) * Series_Reversion( x/(1 + x^2/2*exp(x)) ).

The programs for A371020, there is no canonical definition to state claims against.
-/

/-! ## A371020.P6586988615997996087

`A060426(A224916(n))`
-/

namespace A371020.P6586988615997996087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060426 (A224916 n).toNat

end

end A371020.P6586988615997996087

/-! ## A371020.P11939778124983655822

`A156552(A052851(abs(1-n))+1)`
-/

namespace A371020.P11939778124983655822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156552 (A052851 |1 - (n : ℤ)|.toNat + 1).toNat

end

end A371020.P11939778124983655822

/-!
# A371022: Numbers k with the property that there is a finite set W of groups of order divisible by k such that if k divides the order of a group G, then G has a subgroup isomorphic to a group in W.

The programs for A371022, there is no canonical definition to state claims against.
-/

/-! ## A371022.P12887286741982643050

`lt[A151708(A327778(n)), A008578(n+1)]`
-/

namespace A371022.P12887286741982643050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151708 (A327778 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A371022.P12887286741982643050

/-! ## A371022.P6209439768523076291

`∪[A345116(A051783(2*(n+1)))*n+4, A000961(n+2)]`
-/

namespace A371022.P6209439768523076291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345116 (A051783 (2 * (n + 1))).toNat * (n : ℤ) + 4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A371022.P6209439768523076291

/-! ## A371022.P15366353378358017850

`lt[A045503(A063698(n)), n]`
-/

namespace A371022.P15366353378358017850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045503 (A063698 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A371022.P15366353378358017850

/-! ## A371022.P2965258676380560376

`lt[A342098(n+1), A354933(n+1)]+1`
-/

namespace A371022.P2965258676380560376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342098 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354933 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A371022.P2965258676380560376

/-! ## A371022.P8922509608861768582

`lt[A113196(n+1), A113219(2*n+1)]+1`
-/

namespace A371022.P8922509608861768582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113196 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113219 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A371022.P8922509608861768582

/-!
# A371023: E.g.f. satisfies log(A(x)) = x*A(x)^2 * (exp(x*A(x)^2) - 1).

The programs for A371023, there is no canonical definition to state claims against.
-/

/-! ## A371023.P15502899283383257085

`A004526(A377392(n)+1)`
-/

namespace A371023.P15502899283383257085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A377392 n + 1).toNat

end

end A371023.P15502899283383257085

/-! ## A371023.P16983818304387616948

`A004525(A371271(n)+A371270(n))`
-/

namespace A371023.P16983818304387616948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A371271 n + A371270 n).toNat

end

end A371023.P16983818304387616948

/-!
# A371024: a(n) is the least prime p such that p + 4*k*(k+1) is prime for 0 <= k <= n-1 but not for k=n.

The programs for A371024, there is no canonical definition to state claims against.
-/

/-! ## A371024.P3401587578061148920

`A052180(or(A003689(n+1), A059851(2*n)))`
-/

namespace A371024.P3401587578061148920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052180 (Int.lor (A003689 (n + 1)) (A059851 (2 * n))).toNat

end

end A371024.P3401587578061148920

/-!
# A371025: Triangle read by rows: T(n, k) = 2^n*Sum_{j=0..k} (-1)^(k - j)*binomial(k, j)* Pochhammer(j/2, n).

The programs for A371025, the canonical program `A371025.P6339243896680828686` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371025 has offset 0).

The definition of A371025 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371025.P6339243896680828686

`col(n)*T(n-1,k-1)+(2*row(n)-2+col(n))*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371025

/-- `col(n)*T(n-1,k-1)+(2*row(n)-2+col(n))*T(n-1,k)` -/
def P6339243896680828686.Spec : Prop :=
  ∀ n, P6339243896680828686.a n = A371025 n

theorem P6339243896680828686.correct : P6339243896680828686.Spec := by
  intro n
  simp only [A371025]

end A371025

/-!
# A371026: Triangle read by rows: T(n, k) = 4^n*Sum_{j=0..k} (-1)^(k - j)*binomial(k, j)* Pochhammer(j/4, n).

The programs for A371026, the canonical program `A371026.P13542130393174563760` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371026 has offset 0).

The definition of A371026 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371026.P13542130393174563760

`col(n)*T(n-1,k-1)+(4*row(n)-4+col(n))*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371026

/-- `col(n)*T(n-1,k-1)+(4*row(n)-4+col(n))*T(n-1,k)` -/
def P13542130393174563760.Spec : Prop :=
  ∀ n, P13542130393174563760.a n = A371026 n

theorem P13542130393174563760.correct : P13542130393174563760.Spec := by
  intro n
  simp only [A371026]

end A371026

/-!
# A371027: a(n) = Sum_{k=1..n} binomial(n, k) * Pochhammer(1/4, k) * 4^k * a(n - k) for n > 0 and a(0) = 1. Row sums of triangle A371026.

The programs for A371027, there is no canonical definition to state claims against.
-/

/-! ## A371027.P1974229276921509777

`A057363(2*A008548(n))`
-/

namespace A371027.P1974229276921509777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057363 (2 * A008548 n).toNat

end

end A371027.P1974229276921509777

/-!
# A371028: a(n) = Sum_{k=1..n} (n + k - 1)! / (k!*(n - k)!) if n > 0 and a(0) = 1. Row sums of A370983.

The programs for A371028, there is no canonical definition to state claims against.
-/

/-! ## A371028.P7733251008070609019

`A126570(A038163(n))`
-/

namespace A371028.P7733251008070609019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126570 (A038163 n).toNat

end

end A371028.P7733251008070609019

/-!
# A371029: Numbers m such that if k = 27*m^3 + 3*m then k-1 and k+1 are primes.

The programs for A371029, there is no canonical definition to state claims against.
-/

/-! ## A371029.P6716050591024037814

`A236526(1+n)/3`
-/

namespace A371029.P6716050591024037814
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A236526 (1 + n) : ℚ) / 3

end

end A371029.P6716050591024037814

/-! ## A371029.P8563743668149748969

`A002264(A236526(n+1))`
-/

namespace A371029.P8563743668149748969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A236526 (n + 1)).toNat

end

end A371029.P8563743668149748969

/-! ## A371029.P9008558245246966951

`A008615(2*A236526(n+1))`
-/

namespace A371029.P9008558245246966951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (2 * A236526 (n + 1)).toNat

end

end A371029.P9008558245246966951

/-! ## A371029.P2060082909606243311

`A152467(2*A236526(n+1))`
-/

namespace A371029.P2060082909606243311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152467 (2 * A236526 (n + 1)).toNat

end

end A371029.P2060082909606243311

/-! ## A371029.P16387712312059822914

`A060789(A236526(n+1)+A236526(n+1))`
-/

namespace A371029.P16387712312059822914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060789 (A236526 (n + 1) + A236526 (n + 1)).toNat

end

end A371029.P16387712312059822914

/-!
# A371030: n written in compositorial base.

The programs for A371030, there is no canonical definition to state claims against.
-/

/-! ## A371030.P14933349831780451597

`∩[10*floor(n/4)+n%4, A007092(n)]`
-/

namespace A371030.P14933349831780451597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * ⌊(n : ℚ) / 4⌋ + ((n % 4 : ℕ) : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007092 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371030.P14933349831780451597

/-! ## A371030.P10128291951029238455

`A055643(A390774(n))`
-/

namespace A371030.P10128291951029238455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055643 (A390774 n).toNat

end

end A371030.P10128291951029238455

/-! ## A371030.P15755738560258719796

`A007092(A047246(n+1))`
-/

namespace A371030.P15755738560258719796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007092 (A047246 (n + 1)).toNat

end

end A371030.P15755738560258719796

/-! ## A371030.P1034062553544416513

`∩[A007092(n), A235499(n)]`
-/

namespace A371030.P1034062553544416513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007092 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235499 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371030.P1034062553544416513

/-! ## A371030.P15564292493376992708

`∩[A007092(n), A390774(n)]`
-/

namespace A371030.P15564292493376992708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007092 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390774 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371030.P15564292493376992708

/-! ## A371030.P16263959742809792714

`∩[A007092(n)-2, A007093(n)]`
-/

namespace A371030.P16263959742809792714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007092 n - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007093 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371030.P16263959742809792714

/-! ## A371030.P12482298963397151490

`∩[A007092(n+1)-2, A007092(n)]`
-/

namespace A371030.P12482298963397151490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007092 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007092 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371030.P12482298963397151490

/-!
# A371032: a(n) is the integer whose decimal digits are 0's or 1's in alternating runs of lengths n, n-1, n-2, ..., 3, 2, 1.

The programs for A371032, the canonical program `A371032.P15007671236305901022` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371032 has offset 1).

The definition of A371032 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371032.P15007671236305901022

`(10^((n+1)*(n+2)/2)-1)/9-a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371032

/-- `(10^((n+1)*(n+2)/2)-1)/9-a(n-1)` -/
def P15007671236305901022.Spec : Prop :=
  ∀ n, P15007671236305901022.a n = (A371032 (n + 1) : ℝ)

end A371032

/-!
# A371033: a(n) is the integer whose binary expansion starts with 1 and such that the runs of identical bits have lengths n, n-1, n-2, ..., 3, 2, 1.

The programs for A371033, the canonical program `A371033.P16093602155422367399` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371033 has offset 1).

The definition of A371033 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371033.P16093602155422367399

`2^((n+1)*(n+2)/2)-1-a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371033

/-- `2^((n+1)*(n+2)/2)-1-a(n-1)` -/
def P16093602155422367399.Spec : Prop :=
  ∀ n, P16093602155422367399.a n = (A371033 (n + 1) : ℝ)

end A371033

/-! ## A371033.P15240616321917231216

`2^∑[n+1]-(a(n-1)+1)` with `a(0)=1`
-/

namespace A371033.P15240616321917231216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 ^ (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) - (a (n - 1) + 1)

end

end A371033.P15240616321917231216

namespace A371033

/-- `2^∑[n+1]-(a(n-1)+1)` -/
def P15240616321917231216.Spec : Prop :=
  ∀ n, P15240616321917231216.a n = A371033 (n + 1)

end A371033

/-! ## A371033.P5822727701854850316

`A006125(n+2)-(1+a(n-1))` with `a(0)=1`
-/

namespace A371033.P5822727701854850316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A006125 (n + 2) - (1 + a (n - 1))

end

end A371033.P5822727701854850316

namespace A371033

/-- `A006125(n+2)-(1+a(n-1))` -/
def P5822727701854850316.Spec : Prop :=
  ∀ n, P5822727701854850316.a n = A371033 (n + 1)

end A371033

/-! ## A371033.P617882190005761739

`xor(A088041(∑[n+1]+2), a(n-1))` with `a(0)=1`
-/

namespace A371033.P617882190005761739
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor (A088041 (∑ j ∈ Finset.range (n + 1), f1 j + 2)) (a (n - 1))

end

end A371033.P617882190005761739

namespace A371033

/-- `xor(A088041(∑[n+1]+2), a(n-1))` -/
def P617882190005761739.Spec : Prop :=
  ∀ n, P617882190005761739.a n = A371033 (n + 1)

end A371033

/-! ## A371033.P15488708477595240861

`A355653(A279751(n+1))`
-/

namespace A371033.P15488708477595240861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355653 (A279751 (n + 1)).toNat

end

end A371033.P15488708477595240861

namespace A371033

/-- `A355653(A279751(n+1))` -/
def P15488708477595240861.Spec : Prop :=
  ∀ n, P15488708477595240861.a n = A371033 (n + 1)

end A371033

/-!
# A371034: For n >= 1, a(n) = A004086(n) if A055483(n) = 1, otherwise a(n) = n / A055483(n).

The programs for A371034, there is no canonical definition to state claims against.
-/

/-! ## A371034.P9134550973877564252

`A336168(C(n, 10))`
-/

namespace A371034.P9134550973877564252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336168 (Nat.choose n 10)

end

end A371034.P9134550973877564252

/-! ## A371034.P5403118643561822467

`A146564((a(n-1)+val(n, 11))!)` with `a(0)=1`
-/

namespace A371034.P5403118643561822467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A146564 (Nat.factorial (a (n - 1) + (SequenceMachineLib.valuation n 11 : ℤ)).toNat)

end

end A371034.P5403118643561822467

/-! ## A371034.P2457105375142286236

`A163253((a(n-1)+val(n, 11))!)` with `a(0)=1`
-/

namespace A371034.P2457105375142286236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A163253 (Nat.factorial (a (n - 1) + (SequenceMachineLib.valuation n 11 : ℤ)).toNat)

end

end A371034.P2457105375142286236

/-! ## A371034.P8844664631427161880

`A003263((2^∑{digits}[n, #%C(n, #)])²²)`
-/

namespace A371034.P8844664631427161880
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003263 (((2 ^ ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x % Nat.choose n x).sum) ^ 2) ^ 2)

end

end A371034.P8844664631427161880

/-! ## A371034.P2171515070904126871

`A261070(∑[∑[2*a(n-1)]])` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=0, a(5)=0, a(6)=0, a(7)=0, a(8)=0, a(9)=0, a(10)=1`
-/

namespace A371034.P2171515070904126871
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] fun n f2 =>
  2 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261070 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A371034.P2171515070904126871

/-!
# A371035: a(n) = A086330(prime(n)).

The programs for A371035, the canonical program `A371035.P16764897474429025175` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371035 has offset 1).

The definition of A371035 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371035.P16764897474429025175

`A086330(A000040(n+1))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A371035

/-- `A086330(A000040(n+1))` -/
def P16764897474429025175.Spec : Prop :=
  ∀ n, P16764897474429025175.a n = A371035 (n + 1)

theorem P16764897474429025175.correct : P16764897474429025175.Spec := by
  intro n
  simp only [A371035, Nat.add_sub_cancel]

end A371035

/-!
# A371036: a(n) is the number of ways to place n indistinguishable balls into n distinguishable boxes with at least one box remaining empty and not all balls placed in a single box.

The programs for A371036, the canonical program `A371036.P3088427061520026793` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371036 has offset 1).

The definition of A371036 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A371036.P1021589361548905626

`∑{#}[n-2, C(n+1, #+1)*C(n, #+1)]`
-/

namespace A371036.P1021589361548905626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (n + 1) (k + 1) * Nat.choose n (k + 1)

end

end A371036.P1021589361548905626

namespace A371036

/-- `∑{#}[n-2, C(n+1, #+1)*C(n, #+1)]` -/
def P1021589361548905626.Spec : Prop :=
  ∀ n, (P1021589361548905626.a n : ℤ) = A371036 (n + 1)

end A371036

/-! ## A371036.P4117695391933463883

`abs(record[a(n-1)/(floor(n/2)/n-1)])-(n+2)` with `a(0)=2, a(1)=1`
-/

namespace A371036.P4117695391933463883
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  f1 (n - 1) / ((⌊(n : ℚ) / 2⌋ : ℚ) / (n : ℚ) - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)| - (n + 2 : ℚ)

end

end A371036.P4117695391933463883

namespace A371036

/-- `abs(record[a(n-1)/(floor(n/2)/n-1)])-(n+2)` -/
def P4117695391933463883.Spec : Prop :=
  ∀ n, P4117695391933463883.a n = (A371036 (n + 1) : ℚ)

end A371036

/-! ## A371036.P1238854841690677458

`abs(A112849(n+1)-2-n)-1`
-/

namespace A371036.P1238854841690677458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A112849 (n + 1) - 2 - (n : ℤ)| - 1

end

end A371036.P1238854841690677458

namespace A371036

/-- `abs(A112849(n+1)-2-n)-1` -/
def P1238854841690677458.Spec : Prop :=
  ∀ n, P1238854841690677458.a n = A371036 (n + 1)

end A371036

/-! ## A371036.P756402143208679689

`record[(abs(1-n)+1)*A097331(n)]-(n+2)`
-/

namespace A371036.P756402143208679689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (|1 - (n : ℤ)| + 1) * A097331 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n + 2 : ℤ)

end

end A371036.P756402143208679689

namespace A371036

/-- `record[(abs(1-n)+1)*A097331(n)]-(n+2)` -/
def P756402143208679689.Spec : Prop :=
  ∀ n, P756402143208679689.a n = A371036 (n + 1)

end A371036

/-! ## A371036.P3088427061520026793

`A134759(n)-A141351(n)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A371036

/-- `A134759(n)-A141351(n)` -/
def P3088427061520026793.Spec : Prop :=
  ∀ n, P3088427061520026793.a n = A371036 (n + 1)

theorem P3088427061520026793.correct : P3088427061520026793.Spec := by
  intro n
  simp only [A371036, Nat.add_sub_cancel]

end A371036

/-! ## A371036.P8957354182892997415

`A001700(n)-A065475(n+1)`
-/

namespace A371036.P8957354182892997415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001700 n - A065475 (n + 1)

end

end A371036.P8957354182892997415

namespace A371036

/-- `A001700(n)-A065475(n+1)` -/
def P8957354182892997415.Spec : Prop :=
  ∀ n, P8957354182892997415.a n = A371036 (n + 1)

end A371036

/-! ## A371036.P1745499686448268670

`A010763(n)-A087156(n+1)`
-/

namespace A371036.P1745499686448268670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010763 n - A087156 (n + 1)

end

end A371036.P1745499686448268670

namespace A371036

/-- `A010763(n)-A087156(n+1)` -/
def P1745499686448268670.Spec : Prop :=
  ∀ n, P1745499686448268670.a n = A371036 (n + 1)

end A371036

/-! ## A371036.P10054394682967312647

`A242429(n+1)-A052940(n)`
-/

namespace A371036.P10054394682967312647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242429 (n + 1) - A052940 n

end

end A371036.P10054394682967312647

namespace A371036

/-- `A242429(n+1)-A052940(n)` -/
def P10054394682967312647.Spec : Prop :=
  ∀ n, P10054394682967312647.a n = A371036 (n + 1)

end A371036

/-! ## A371036.P8809323319098883592

`A001700(n)-(A040000(n)+n)`
-/

namespace A371036.P8809323319098883592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001700 n - (A040000 n + (n : ℤ))

end

end A371036.P8809323319098883592

namespace A371036

/-- `A001700(n)-(A040000(n)+n)` -/
def P8809323319098883592.Spec : Prop :=
  ∀ n, P8809323319098883592.a n = A371036 (n + 1)

end A371036

/-! ## A371036.P4749425554716348559

`A001700(n)+n-A103517(n)`
-/

namespace A371036.P4749425554716348559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001700 n + ((n : ℤ) - A103517 n)

end

end A371036.P4749425554716348559

namespace A371036

/-- `A001700(n)+n-A103517(n)` -/
def P4749425554716348559.Spec : Prop :=
  ∀ n, P4749425554716348559.a n = A371036 (n + 1)

end A371036

/-! ## A371036.P15690999884160480226

`A112849(n+1)-A171463(n+1)`
-/

namespace A371036.P15690999884160480226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112849 (n + 1) - A171463 (n + 1)

end

end A371036.P15690999884160480226

namespace A371036

/-- `A112849(n+1)-A171463(n+1)` -/
def P15690999884160480226.Spec : Prop :=
  ∀ n, P15690999884160480226.a n = A371036 (n + 1)

end A371036

/-! ## A371036.P3241130320948667734

`A001405(A004280(n+2))-(n+2)`
-/

namespace A371036.P3241130320948667734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001405 (A004280 (n + 2)).toNat - (n + 2 : ℤ)

end

end A371036.P3241130320948667734

namespace A371036

/-- `A001405(A004280(n+2))-(n+2)` -/
def P3241130320948667734.Spec : Prop :=
  ∀ n, P3241130320948667734.a n = A371036 (n + 1)

end A371036

/-! ## A371036.P3432124107120711554

`A001700(n)-(A036453(n+1)+n)`
-/

namespace A371036.P3432124107120711554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001700 n - (A036453 (n + 1) + (n : ℤ))

end

end A371036.P3432124107120711554

namespace A371036

/-- `A001700(n)-(A036453(n+1)+n)` -/
def P3432124107120711554.Spec : Prop :=
  ∀ n, P3432124107120711554.a n = A371036 (n + 1)

end A371036

/-! ## A371036.P12430074633945789272

`A037952(2*n+1)-A184985(n+2)`
-/

namespace A371036.P12430074633945789272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037952 (2 * n + 1) - A184985 (n + 2)

end

end A371036.P12430074633945789272

namespace A371036

/-- `A037952(2*n+1)-A184985(n+2)` -/
def P12430074633945789272.Spec : Prop :=
  ∀ n, P12430074633945789272.a n = A371036 (n + 1)

end A371036

/-! ## A371036.P11952686165566212418

`A088218(n+1)-A080820(A080820(2*n+1))`
-/

namespace A371036.P11952686165566212418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088218 (n + 1) - A080820 (A080820 (2 * n + 1)).toNat

end

end A371036.P11952686165566212418

namespace A371036

/-- `A088218(n+1)-A080820(A080820(2*n+1))` -/
def P11952686165566212418.Spec : Prop :=
  ∀ n, P11952686165566212418.a n = A371036 (n + 1)

end A371036

/-! ## A371036.P5105361095084387131

`A124133(n+1)%A000346(n)`
-/

namespace A371036.P5105361095084387131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A124133 (n + 1)) (A000346 n)

end

end A371036.P5105361095084387131

namespace A371036

/-- `A124133(n+1)%A000346(n)` -/
def P5105361095084387131.Spec : Prop :=
  ∀ n, P5105361095084387131.a n = A371036 (n + 1)

end A371036

/-! ## A371036.P15701724628190893413

`A092443(n+1)%A112849(n+1)`
-/

namespace A371036.P15701724628190893413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A092443 (n + 1)) (A112849 (n + 1))

end

end A371036.P15701724628190893413

namespace A371036

/-- `A092443(n+1)%A112849(n+1)` -/
def P15701724628190893413.Spec : Prop :=
  ∀ n, P15701724628190893413.a n = A371036 (n + 1)

end A371036

/-! ## A371036.P12704349291736804343

`∑{#}[n-1, C(2*n-#, n-1)-C(#, n-1)]`
-/

namespace A371036.P12704349291736804343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((Nat.choose ((2 * n : ℤ) - (k : ℤ)).toNat ((n : ℤ) - 1).toNat : ℤ) - (Nat.choose k ((n : ℤ) - 1).toNat : ℤ))

end

end A371036.P12704349291736804343

namespace A371036

/-- `∑{#}[n-1, C(2*n-#, n-1)-C(#, n-1)]` -/
def P12704349291736804343.Spec : Prop :=
  ∀ n, P12704349291736804343.a n = A371036 (n + 1)

end A371036

/-! ## A371036.P168877155908800473

`∑{#}[n-2, C(n+#+2, #+2)]`
-/

namespace A371036.P168877155908800473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (n + (k + 2)) (k + 2)

end

end A371036.P168877155908800473

namespace A371036

/-- `∑{#}[n-2, C(n+#+2, #+2)]` -/
def P168877155908800473.Spec : Prop :=
  ∀ n, (P168877155908800473.a n : ℤ) = A371036 (n + 1)

end A371036

/-! ## A371036.P11920445265193731418

`lcm(gcd(2, n), C(2*n+1, n))-(n+2)`
-/

namespace A371036.P11920445265193731418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (Nat.gcd 2 n) (Nat.choose (2 * n + 1) n) : ℤ) - (n + 2 : ℤ)

end

end A371036.P11920445265193731418

namespace A371036

/-- `lcm(gcd(2, n), C(2*n+1, n))-(n+2)` -/
def P11920445265193731418.Spec : Prop :=
  ∀ n, P11920445265193731418.a n = A371036 (n + 1)

end A371036

/-!
# A371037: Orders of almost simple groups.

The programs for A371037, there is no canonical definition to state claims against.
-/

/-! ## A371037.P4107751979865786163

`∩[A060793(n+1), A304391(n+1)]`
-/

namespace A371037.P4107751979865786163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060793 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304391 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371037.P4107751979865786163

/-! ## A371037.P16139611368289068505

`A060793(A032555(n+2))`
-/

namespace A371037.P16139611368289068505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060793 (A032555 (n + 2)).toNat

end

end A371037.P16139611368289068505

/-! ## A371037.P14516901172785729711

`∩[A060793(n+1), A277015(n)]`
-/

namespace A371037.P14516901172785729711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060793 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277015 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371037.P14516901172785729711

/-! ## A371037.P9655180916393598022

`∩[A060793(n+1), A064377(n+1)]`
-/

namespace A371037.P9655180916393598022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060793 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064377 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371037.P9655180916393598022

/-!
# A371038: E.g.f. satisfies A(x) = exp(x^2*A(x)) / (1-x).

The programs for A371038, the canonical program `A371038.P1511105417780843391` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371038 has offset 0).

The definition of A371038 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371038.P1511105417780843391

`n!*∑{#}[floor(n/2), (#+1)^(#-1)*C(n-#, n-2*#)/#!]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371038

/-- `n!*∑{#}[floor(n/2), (#+1)^(#-1)*C(n-#, n-2*#)/#!]` -/
def P1511105417780843391.Spec : Prop :=
  ∀ n, P1511105417780843391.a n = (A371038 n : ℚ)

end A371038

/-!
# A371039: E.g.f. satisfies A(x) = exp(x^3*A(x)) / (1-x).

The programs for A371039, the canonical program `A371039.P13576398742951306120` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371039 has offset 0).

The definition of A371039 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371039.P13576398742951306120

`n!*∑{#}[floor(n/3), (#+1)^(#-1)*C(n-2*#, n-3*#)/#!]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371039

/-- `n!*∑{#}[floor(n/3), (#+1)^(#-1)*C(n-2*#, n-3*#)/#!]` -/
def P13576398742951306120.Spec : Prop :=
  ∀ n, P13576398742951306120.a n = (A371039 n : ℚ)

end A371039

/-! ## A371039.P13437721093171638479

`A108548(A375607(n))`
-/

namespace A371039.P13437721093171638479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108548 (A375607 n).toNat

end

end A371039.P13437721093171638479

namespace A371039

/-- `A108548(A375607(n))` -/
def P13437721093171638479.Spec : Prop :=
  ∀ n, P13437721093171638479.a n = A371039 n

end A371039

/-! ## A371039.P6671922308416879805

`A032742(A000142(n)*A117117(n))`
-/

namespace A371039.P6671922308416879805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A000142 n * A117117 n).toNat

end

end A371039.P6671922308416879805

namespace A371039

/-- `A032742(A000142(n)*A117117(n))` -/
def P6671922308416879805.Spec : Prop :=
  ∀ n, P6671922308416879805.a n = A371039 n

end A371039

/-!
# A371040: E.g.f. satisfies A(x) = exp(x^3*A(x)^2) / (1-x).

The programs for A371040, the canonical program `A371040.P4624369633385746714` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371040 has offset 0).

The definition of A371040 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371040.P4624369633385746714

`n!*∑{#}[floor(n/3), (2*#+1)^(#-1)*C(n-#, n-3*#)/#!]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371040

/-- `n!*∑{#}[floor(n/3), (2*#+1)^(#-1)*C(n-#, n-3*#)/#!]` -/
def P4624369633385746714.Spec : Prop :=
  ∀ n, P4624369633385746714.a n = (A371040 n : ℚ)

end A371040

/-!
# A371041: E.g.f. satisfies A(x) = exp(x^2*A(x)^3) / (1-x).

The programs for A371041, the canonical program `A371041.P1089406304258450396` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371041 has offset 0).

The definition of A371041 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371041.P1089406304258450396

`n!*∑{#}[floor(n/2), (3*#+1)^(#-1)*C(n+#, n-2*#)/#!]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371041

/-- `n!*∑{#}[floor(n/2), (3*#+1)^(#-1)*C(n+#, n-2*#)/#!]` -/
def P1089406304258450396.Spec : Prop :=
  ∀ n, P1089406304258450396.a n = (A371041 n : ℚ)

end A371041

/-!
# A371042: E.g.f. satisfies A(x) = 1 + x^2*exp(x*A(x)).

The programs for A371042, there is no canonical definition to state claims against.
-/

/-! ## A371042.P1665158486795330315

`∏{p}[A057711(3*n), #+n-3]`
-/

namespace A371042.P1665158486795330315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057711 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, ((p : ℤ) + ((n : ℤ) - 3))

end

end A371042.P1665158486795330315

/-! ## A371042.P15929833927241623265

`A241477(A026787(n))`
-/

namespace A371042.P15929833927241623265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241477 (A026787 n).toNat

end

end A371042.P15929833927241623265

/-!
# A371043: E.g.f. satisfies A(x) = 1 + x^2*A(x)*exp(x*A(x)).

The programs for A371043, there is no canonical definition to state claims against.
-/

/-! ## A371043.P13543539160366649046

`A360952(A294563(n)-1)`
-/

namespace A371043.P13543539160366649046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360952 (A294563 n - 1).toNat

end

end A371043.P13543539160366649046

/-! ## A371043.P9588534915258353614

`A213424(A025202(n+3))`
-/

namespace A371043.P9588534915258353614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213424 ((A025202 (n + 3)).toNat + 10)

end

end A371043.P9588534915258353614

/-!
# A371044: E.g.f. satisfies A(x) = 1 + x^3*exp(x*A(x)).

The programs for A371044, there is no canonical definition to state claims against.
-/

/-! ## A371044.P13783905109315426131

`A010054(4^n)+6*C(n, 3)`
-/

namespace A371044.P13783905109315426131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (4 ^ n) + (6 * Nat.choose n 3 : ℤ)

end

end A371044.P13783905109315426131

/-! ## A371044.P308963639244794852

`xor(6*C(n, 3), A010054(∑[4*n]²))`
-/

namespace A371044.P308963639244794852
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (6 * Nat.choose n 3 : ℤ) (A010054 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2))

end

end A371044.P308963639244794852

/-! ## A371044.P8610639498847006070

`A386575(6^∑{e}[1+n, #])+6*C(n, 3)`
-/

namespace A371044.P8610639498847006070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386575 (6 ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) + (6 * Nat.choose n 3 : ℤ)

end

end A371044.P8610639498847006070

/-!
# A371046: E.g.f. satisfies A(x) = 1 + x^3*A(x)^2*exp(x*A(x)).

The programs for A371046, there is no canonical definition to state claims against.
-/

/-! ## A371046.P11370643450328471020

`A057889(A390648(n))`
-/

namespace A371046.P11370643450328471020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057889 (A390648 n).toNat

end

end A371046.P11370643450328471020

/-! ## A371046.P6924080835014168983

`A245092(A362703(n))`
-/

namespace A371046.P6924080835014168983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245092 (A362703 n).toNat

end

end A371046.P6924080835014168983

/-! ## A371046.P14238396928616652801

`A023443(A362703(n)+1)`
-/

namespace A371046.P14238396928616652801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A362703 n + 1).toNat

end

end A371046.P14238396928616652801

/-!
# A371047: Numbers k such that the digital sum of k^4 is a fourth power.

The programs for A371047, there is no canonical definition to state claims against.
-/

/-! ## A371047.P15115336625787836568

`A371004(n+1)^(1/4)`
-/

namespace A371047.P15115336625787836568
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A371004 (n + 1) : ℝ) ^ ((1 : ℚ) / 4 : ℝ)

end

end A371047.P15115336625787836568

/-! ## A371047.P9829061393719200541

`sqrt(sqrt(A371004(1+n)))`
-/

namespace A371047.P9829061393719200541
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Real.sqrt (A371004 (1 + n) : ℝ))

end

end A371047.P9829061393719200541

/-!
# A371050: Numbers whose ternary representation consists of a run of 1's, then a run of 2's, then a run of 0's.

The programs for A371050, there is no canonical definition to state claims against.
-/

/-! ## A371050.P1862663243821360211

`∩[A043583(n+1), A044058(n+1)]`
-/

namespace A371050.P1862663243821360211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043583 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044058 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371050.P1862663243821360211

/-! ## A371050.P10736585390574325808

`∩[A043809(n+1), A044058(n+1)]`
-/

namespace A371050.P10736585390574325808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043809 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044058 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371050.P10736585390574325808

/-! ## A371050.P1825620645194610975

`∩[A043818(n+1), A044058(n+1)]`
-/

namespace A371050.P1825620645194610975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043818 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044058 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371050.P1825620645194610975

/-! ## A371050.P2513662908447464831

`∩[A026222(n+1), A043583(n+1)]`
-/

namespace A371050.P2513662908447464831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043583 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371050.P2513662908447464831

/-! ## A371050.P6646416098464536999

`∩[A026222(n+1), A043801(n+1)]`
-/

namespace A371050.P6646416098464536999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043801 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371050.P6646416098464536999

/-! ## A371050.P6015903537477054774

`∩[A026222(n+1), A043809(n+1)]`
-/

namespace A371050.P6015903537477054774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043809 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371050.P6015903537477054774

/-! ## A371050.P13125150578635812658

`∩[A026222(n+1), A043818(n+1)]`
-/

namespace A371050.P13125150578635812658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043818 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371050.P13125150578635812658

/-! ## A371050.P17640946548208488856

`∩[A043801(n+1), A297251(n+1)+1]`
-/

namespace A371050.P17640946548208488856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297251 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371050.P17640946548208488856

/-! ## A371050.P3814116170985344462

`∩[A043809(n+1), A297251(n+1)+1]`
-/

namespace A371050.P3814116170985344462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043809 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297251 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371050.P3814116170985344462

/-! ## A371050.P13552809372690242910

`∩[A043818(n+1), A297251(n+1)+1]`
-/

namespace A371050.P13552809372690242910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043818 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297251 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371050.P13552809372690242910

/-!
# A371051: Ternary numbers consisting of a run of 1's, then a run of 2's, then a run of 0's.

The programs for A371051, there is no canonical definition to state claims against.
-/

/-! ## A371051.P9599133454527043271

`A007089(A371050(1+n))`
-/

namespace A371051.P9599133454527043271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007089 (A371050 (1 + n)).toNat

end

end A371051.P9599133454527043271

/-!
# A371052: Numbers whose ternary representation consists of a run of 2's, then a run of 1's, then a run of 0's.

The programs for A371052, there is no canonical definition to state claims against.
-/

/-! ## A371052.P12157773381959345303

`∩[A023759(n+1), A043583(n+1)]`
-/

namespace A371052.P12157773381959345303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023759 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043583 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371052.P12157773381959345303

/-! ## A371052.P15165425013904220280

`∩[A023759(n+1), A043818(n+1)]`
-/

namespace A371052.P15165425013904220280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023759 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043818 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371052.P15165425013904220280

/-! ## A371052.P17887924019209172000

`∩[A023759(n+1), A043809(n+1)]`
-/

namespace A371052.P17887924019209172000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023759 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043809 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371052.P17887924019209172000

/-! ## A371052.P14859825140268346293

`∩[A023759(n+1), A043801(n+1)]`
-/

namespace A371052.P14859825140268346293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023759 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043801 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371052.P14859825140268346293

/-! ## A371052.P13048356162502217766

`∩[A023759(n+1), A043794(n+1)]`
-/

namespace A371052.P13048356162502217766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023759 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043794 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371052.P13048356162502217766

/-! ## A371052.P13596947216552941782

`∩[A023759(n+1), A043788(n+1)]`
-/

namespace A371052.P13596947216552941782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023759 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043788 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371052.P13596947216552941782

/-! ## A371052.P15507852483231842392

`∩[A026229(n+1), A043583(n+1)]`
-/

namespace A371052.P15507852483231842392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026229 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043583 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371052.P15507852483231842392

/-! ## A371052.P11667056256364036912

`∩[A026229(n+1), A043801(n+1)]`
-/

namespace A371052.P11667056256364036912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026229 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043801 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371052.P11667056256364036912

/-! ## A371052.P18036890870187486345

`∩[A026229(n+1), A043809(n+1)]`
-/

namespace A371052.P18036890870187486345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026229 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043809 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371052.P18036890870187486345

/-! ## A371052.P4708589296395781130

`∩[A026229(n+1), A043818(n+1)]`
-/

namespace A371052.P4708589296395781130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026229 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043818 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371052.P4708589296395781130

/-! ## A371052.P8444145429931966354

`∩[A043583(n+1), A155504(n+1)]`
-/

namespace A371052.P8444145429931966354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043583 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155504 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371052.P8444145429931966354

/-! ## A371052.P5546724555416914561

`∩[A043801(n+1), A155504(n+1)]`
-/

namespace A371052.P5546724555416914561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155504 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371052.P5546724555416914561

/-! ## A371052.P13123450108406265798

`∩[A043809(n+1), A155504(n+1)]`
-/

namespace A371052.P13123450108406265798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043809 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155504 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371052.P13123450108406265798

/-! ## A371052.P3857298352692239134

`∩[A043818(n+1), A155504(n+1)]`
-/

namespace A371052.P3857298352692239134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043818 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155504 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371052.P3857298352692239134

/-!
# A371053: Ternary numbers consisting of a run of 2's, then a run of 1's, then a run of 0's.

The programs for A371053, there is no canonical definition to state claims against.
-/

/-! ## A371053.P4134450249608601927

`A007089(A371052(n+1))`
-/

namespace A371053.P4134450249608601927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007089 (A371052 (n + 1)).toNat

end

end A371053.P4134450249608601927

/-!
# A371054: Numbers whose ternary representation consists of a run of 1's, then a run of 0's, then a run of 2's.

The programs for A371054, the canonical program `A371054.P16164343174787979327` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371054 has offset 1).

The definition of A371054 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 375 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A371054.P3467784199971644353

`A089118(A238246(1+n))`
-/

namespace A371054.P3467784199971644353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089118 (A238246 (1 + n)).toNat

end

end A371054.P3467784199971644353

namespace A371054

/-- `A089118(A238246(1+n))` -/
def P3467784199971644353.Spec : Prop :=
  ∀ n, P3467784199971644353.a n = A371054 (n + 1)

end A371054

/-! ## A371054.P16164343174787979327

`∩[A043583(n+1), A089118(n+1)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A371054

/-- `∩[A043583(n+1), A089118(n+1)]` -/
def P16164343174787979327.Spec : Prop :=
  ∀ n, (P16164343174787979327.a n : ℤ) = A371054 (n + 1)

theorem P16164343174787979327.correct : P16164343174787979327.Spec := by
  intro n
  simp only [A371054, Nat.add_sub_cancel]

end A371054

/-! ## A371054.P2697204333697306138

`∩[A043809(n+1), A089118(n+1)]`
-/

namespace A371054.P2697204333697306138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043809 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089118 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371054.P2697204333697306138

namespace A371054

/-- `∩[A043809(n+1), A089118(n+1)]` -/
def P2697204333697306138.Spec : Prop :=
  ∀ n, (P2697204333697306138.a n : ℤ) = A371054 (n + 1)

end A371054

/-! ## A371054.P8463092392828859893

`∩[A043794(n+1), A089118(n+1)]`
-/

namespace A371054.P8463092392828859893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043794 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089118 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371054.P8463092392828859893

namespace A371054

/-- `∩[A043794(n+1), A089118(n+1)]` -/
def P8463092392828859893.Spec : Prop :=
  ∀ n, (P8463092392828859893.a n : ℤ) = A371054 (n + 1)

end A371054

/-! ## A371054.P8214869513462645745

`∩[A043583(n+1), A297251(n+1)]`
-/

namespace A371054.P8214869513462645745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043583 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297251 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371054.P8214869513462645745

namespace A371054

/-- `∩[A043583(n+1), A297251(n+1)]` -/
def P8214869513462645745.Spec : Prop :=
  ∀ n, (P8214869513462645745.a n : ℤ) = A371054 (n + 1)

end A371054

/-! ## A371054.P3277323925706500468

`∩[A043801(n+1), A297251(n+1)]`
-/

namespace A371054.P3277323925706500468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297251 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371054.P3277323925706500468

namespace A371054

/-- `∩[A043801(n+1), A297251(n+1)]` -/
def P3277323925706500468.Spec : Prop :=
  ∀ n, (P3277323925706500468.a n : ℤ) = A371054 (n + 1)

end A371054

/-! ## A371054.P4753421703811016801

`∩[A043809(n+1), A297251(n+1)]`
-/

namespace A371054.P4753421703811016801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043809 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297251 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371054.P4753421703811016801

namespace A371054

/-- `∩[A043809(n+1), A297251(n+1)]` -/
def P4753421703811016801.Spec : Prop :=
  ∀ n, (P4753421703811016801.a n : ℤ) = A371054 (n + 1)

end A371054

/-! ## A371054.P4659457067342720986

`∩[A043818(n+1), A297251(n+1)]`
-/

namespace A371054.P4659457067342720986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043818 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297251 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371054.P4659457067342720986

namespace A371054

/-- `∩[A043818(n+1), A297251(n+1)]` -/
def P4659457067342720986.Spec : Prop :=
  ∀ n, (P4659457067342720986.a n : ℤ) = A371054 (n + 1)

end A371054

/-! ## A371054.P7577535431456378277

`A004488(A371056(n+1))`
-/

namespace A371054.P7577535431456378277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004488 (A371056 (n + 1)).toNat

end

end A371054.P7577535431456378277

namespace A371054

/-- `A004488(A371056(n+1))` -/
def P7577535431456378277.Spec : Prop :=
  ∀ n, P7577535431456378277.a n = A371054 (n + 1)

end A371054

/-! ## A371054.P14427618529923398967

`∩[A043783(n+1), A089118(n+1)]`
-/

namespace A371054.P14427618529923398967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043783 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089118 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371054.P14427618529923398967

namespace A371054

/-- `∩[A043783(n+1), A089118(n+1)]` -/
def P14427618529923398967.Spec : Prop :=
  ∀ n, (P14427618529923398967.a n : ℤ) = A371054 (n + 1)

end A371054

/-! ## A371054.P7443692952839751645

`∩[A043583(n+1), A356447(n+1)]`
-/

namespace A371054.P7443692952839751645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043583 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356447 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371054.P7443692952839751645

namespace A371054

/-- `∩[A043583(n+1), A356447(n+1)]` -/
def P7443692952839751645.Spec : Prop :=
  ∀ n, (P7443692952839751645.a n : ℤ) = A371054 (n + 1)

end A371054

/-! ## A371054.P16763713222973129891

`∩[A043801(n+1), A356447(n+1)]`
-/

namespace A371054.P16763713222973129891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356447 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371054.P16763713222973129891

namespace A371054

/-- `∩[A043801(n+1), A356447(n+1)]` -/
def P16763713222973129891.Spec : Prop :=
  ∀ n, (P16763713222973129891.a n : ℤ) = A371054 (n + 1)

end A371054

/-! ## A371054.P16568555364153933680

`∩[A043809(n+1), A356447(n+1)]`
-/

namespace A371054.P16568555364153933680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043809 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356447 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371054.P16568555364153933680

namespace A371054

/-- `∩[A043809(n+1), A356447(n+1)]` -/
def P16568555364153933680.Spec : Prop :=
  ∀ n, (P16568555364153933680.a n : ℤ) = A371054 (n + 1)

end A371054

/-!
# A371055: Ternary numbers consisting of a run of 1's, then a run of 0's, then a run of 2's.

The programs for A371055, there is no canonical definition to state claims against.
-/

/-! ## A371055.P7859008133207242595

`A007089(A371054(n+1))`
-/

namespace A371055.P7859008133207242595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007089 (A371054 (n + 1)).toNat

end

end A371055.P7859008133207242595

/-!
# A371056: Numbers whose ternary representation consists of a run of 2's, then a run of 0's, then a run of 1's.

The programs for A371056, the canonical program `A371056.P998858038379397083` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371056 has offset 1).

The definition of A371056 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A371056.P998858038379397083

`A004488(A371054(1+n))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A371056

/-- `A004488(A371054(1+n))` -/
def P998858038379397083.Spec : Prop :=
  ∀ n, P998858038379397083.a n = A371056 (n + 1)

theorem P998858038379397083.correct : P998858038379397083.Spec := by
  intro n
  simp only [A371056, Nat.add_sub_cancel]

end A371056

/-! ## A371056.P2109231042084969124

`A372317(A371052(n+1))`
-/

namespace A371056.P2109231042084969124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372317 (A371052 (n + 1)).toNat

end

end A371056.P2109231042084969124

namespace A371056

/-- `A372317(A371052(n+1))` -/
def P2109231042084969124.Spec : Prop :=
  ∀ n, P2109231042084969124.a n = A371056 (n + 1)

end A371056

/-! ## A371056.P8461600679664307998

`∩[A043583(n+1), A371110(n+1)]`
-/

namespace A371056.P8461600679664307998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043583 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371110 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371056.P8461600679664307998

namespace A371056

/-- `∩[A043583(n+1), A371110(n+1)]` -/
def P8461600679664307998.Spec : Prop :=
  ∀ n, (P8461600679664307998.a n : ℤ) = A371056 (n + 1)

end A371056

/-! ## A371056.P5562554608581920341

`∩[A043779(n+1), A371110(n+1)]`
-/

namespace A371056.P5562554608581920341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043779 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371110 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371056.P5562554608581920341

namespace A371056

/-- `∩[A043779(n+1), A371110(n+1)]` -/
def P5562554608581920341.Spec : Prop :=
  ∀ n, (P5562554608581920341.a n : ℤ) = A371056 (n + 1)

end A371056

/-! ## A371056.P10039141904048784924

`∩[A043783(n+1), A371110(n+1)]`
-/

namespace A371056.P10039141904048784924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043783 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371110 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371056.P10039141904048784924

namespace A371056

/-- `∩[A043783(n+1), A371110(n+1)]` -/
def P10039141904048784924.Spec : Prop :=
  ∀ n, (P10039141904048784924.a n : ℤ) = A371056 (n + 1)

end A371056

/-!
# A371057: Ternary numbers consisting of a run of 2's, then a run of 0's, then a run of 1's.

The programs for A371057, there is no canonical definition to state claims against.
-/

/-! ## A371057.P16410691213071502376

`A007089(A371056(n+1))`
-/

namespace A371057.P16410691213071502376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007089 (A371056 (n + 1)).toNat

end

end A371057.P16410691213071502376

/-!
# A371058: Numbers k divisible by A075860(k).

The programs for A371058, there is no canonical definition to state claims against.
-/

/-! ## A371058.P2392024853838106229

`filter[A094275(n+2), A344885(#)]`
-/

namespace A371058.P2392024853838106229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094275 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A344885 (f1 j).toNat = 1) n)

end

end A371058.P2392024853838106229

/-! ## A371058.P1001373744513060352

`filter[A261466(n+2), A344885(#)]`
-/

namespace A371058.P1001373744513060352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261466 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A344885 (f1 j).toNat = 1) n)

end

end A371058.P1001373744513060352

/-!
# A371061: a(1)=1, a(2)=2; for n > 2, a(n) is the sum of the largest proper divisor of each of the previous two terms, except that the term itself is used if it has no proper divisors > 1.

The programs for A371061, the canonical program `A371061.P6701767755374458246` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371061 has offset 1).

The definition of A371061 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A117818, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A371061.P6701767755374458246

`A117818(a(n-1))+A117818(a(n-2))` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A371061

/-- `A117818(a(n-1))+A117818(a(n-2))` -/
def P6701767755374458246.Spec : Prop :=
  ∀ n, P6701767755374458246.a n = A371061 (n + 1)

theorem P6701767755374458246.correct : P6701767755374458246.Spec := by
  intro n
  simp only [A371061, Nat.add_sub_cancel]

end A371061

/-!
# A371062: Number of one-sided generalized polyforms on the tetrahedral-octahedral honeycomb with n cells.

The programs for A371062, there is no canonical definition to state claims against.
-/

/-! ## A371062.P7082398317871843925

`A391227(A391227(3*(n+1))-A086010(n))`
-/

namespace A371062.P7082398317871843925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391227 (A391227 (3 * (n + 1)) - A086010 n).toNat

end

end A371062.P7082398317871843925

/-!
# A371063: E.g.f. satisfies A(x) = 1 + x^2/2*exp(x*A(x)).

The programs for A371063, there is no canonical definition to state claims against.
-/

/-! ## A371063.P11451657575725652555

`gcd(n*(n-1)^3/2, A379625(A169888(n)))`
-/

namespace A371063.P11451657575725652555
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway (((n : ℤ) * ((n : ℤ) - 1) ^ 3 : ℚ) / 2)) (A379625 (A169888 n).toNat)

end

end A371063.P11451657575725652555

/-!
# A371064: Array read by ascending antidiagonals where T(n,k) is the number of paths of length k from the origin to a facet of the cross polytope of size k in Z^n.

The programs for A371064, there is no canonical definition to state claims against.
-/

/-! ## A371064.P12719702200606365988

`A104000(A043318(n+1))`
-/

namespace A371064.P12719702200606365988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104000 (A043318 (n + 1)).toNat

end

end A371064.P12719702200606365988

/-!
# A371065: a(1)=2; for n > 1, a(n) is the least prime number p > a(n-1) such that p + 2^(n-1) is a prime number.

The programs for A371065, there is no canonical definition to state claims against.
-/

/-! ## A371065.P17980595969293653761

`A000040(lt[A029053(n), A006530(n+1)])`
-/

namespace A371065.P17980595969293653761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029053 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A371065.P17980595969293653761

/-!
# A371067: E.g.f. satisfies A(x) = 1 + x*exp(x^2*A(x)^2).

The programs for A371067, there is no canonical definition to state claims against.
-/

/-! ## A371067.P7856182092197740773

`n*A003005(a(n-1)+1)*A062110(n+4)` with `a(0)=1, a(1)=1`
-/

namespace A371067.P7856182092197740773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (n : ℤ) * A003005 (a (n - 1) + 1).toNat * A062110 (n + 4)

end

end A371067.P7856182092197740773

/-! ## A371067.P15657537668868346755

`A278085(A144904(n)+A143338(n))`
-/

namespace A371067.P15657537668868346755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278085 (A144904 n + A143338 n).toNat

end

end A371067.P15657537668868346755

/-!
# A371068: E.g.f. satisfies A(x) = 1 + x*exp(x^3*A(x)^3).

The programs for A371068, there is no canonical definition to state claims against.
-/

/-! ## A371068.P11209476835328186239

`A163540(17*n!)*n!`
-/

namespace A371068.P11209476835328186239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163540 (17 * Nat.factorial n) * (Nat.factorial n : ℤ)

end

end A371068.P11209476835328186239

/-! ## A371068.P9498606071419571258

`A128582(n!*A007318(n))*n!`
-/

namespace A371068.P9498606071419571258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128582 ((Nat.factorial n : ℤ) * A007318 n).toNat * (Nat.factorial n : ℤ)

end

end A371068.P9498606071419571258

/-! ## A371068.P14990459075365364092

`and(n!, -7)*A087436(A147878(3*(n+1)))`
-/

namespace A371068.P14990459075365364092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (Nat.factorial n : ℤ) (-7) * A087436 (A147878 (3 * (n + 1))).toNat

end

end A371068.P14990459075365364092

/-!
# A371069: Positions of records in A370998.

The programs for A371069, there is no canonical definition to state claims against.
-/

/-! ## A371069.P15019739491447497632

`A000720(A101045(1+n))`
-/

namespace A371069.P15019739491447497632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A101045 (1 + n)).toNat

end

end A371069.P15019739491447497632

/-! ## A371069.P5250356200656508460

`A003963(A101045(n+1))`
-/

namespace A371069.P5250356200656508460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A101045 (n + 1)).toNat

end

end A371069.P5250356200656508460

/-! ## A371069.P812996357506999198

`A036234(A101045(n+1)-1)`
-/

namespace A371069.P812996357506999198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (A101045 (n + 1) - 1).toNat

end

end A371069.P812996357506999198

/-! ## A371069.P22123554122063117

`A056172(2*A101045(n+1))`
-/

namespace A371069.P22123554122063117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056172 (2 * A101045 (n + 1)).toNat

end

end A371069.P22123554122063117

/-! ## A371069.P1255322751879938372

`A061395(2*A101045(n+1))`
-/

namespace A371069.P1255322751879938372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (2 * A101045 (n + 1)).toNat

end

end A371069.P1255322751879938372

/-! ## A371069.P34469480976997078

`A156061(2*A101045(n+1))`
-/

namespace A371069.P34469480976997078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156061 (2 * A101045 (n + 1)).toNat

end

end A371069.P34469480976997078

/-! ## A371069.P8976202994966052517

`A056239(A101045(n+1)%A050278(n+1))`
-/

namespace A371069.P8976202994966052517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (Int.tmod (A101045 (n + 1)) (A050278 (n + 1))).toNat

end

end A371069.P8976202994966052517

/-!
# A371073: a(n)/144 is the maximum squared volume of a tetrahedron with the sum of its integer edge lengths equal to n.

The programs for A371073, there is no canonical definition to state claims against.
-/

/-! ## A371073.P14071584311118622660

`A174800(A349016(n)+A038804(n+1))`
-/

namespace A371073.P14071584311118622660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174800 (A349016 n + A038804 (n + 1)).toNat

end

end A371073.P14071584311118622660

/-!
# A371074: Number of the rightmost decimal digits of n that are the same as those of n^n.

The programs for A371074, there is no canonical definition to state claims against.
-/

/-! ## A371074.P3145976453484759799

`A190775(A042981(n+1)+1)-A196368(n)`
-/

namespace A371074.P3145976453484759799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190775 (A042981 (n + 1) + 1).toNat - A196368 n

end

end A371074.P3145976453484759799

/-! ## A371074.P8831997613346266518

`and(A002414(A268261(2*(n+1))), A038548(3*n+2))`
-/

namespace A371074.P8831997613346266518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A002414 (A268261 (2 * (n + 1))).toNat) (A038548 (3 * n + 2))

end

end A371074.P8831997613346266518

/-! ## A371074.P17304951006249291185

`A036584(n)%A036584(A036565(n+2))`
-/

namespace A371074.P17304951006249291185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A036584 n) (A036584 (A036565 (n + 2)).toNat)

end

end A371074.P17304951006249291185

/-! ## A371074.P17097686836882504909

`and(A144722(A025487(n+1)), A375766(n+1))`
-/

namespace A371074.P17097686836882504909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A144722 (A025487 (n + 1)).toNat) (A375766 (n + 1))

end

end A371074.P17097686836882504909

/-!
# A371076: Triangle read by rows: T(n, k) = 3^n*Sum_{j=0..k} (-1)^(k - j)*binomial(k, j) * Pochhammer(j/3, n).

The programs for A371076, the canonical program `A371076.P15176446664746737258` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371076 has offset 0).

The definition of A371076 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371076.P15176446664746737258

`col(n)*T(n-1,k-1)+(3*row(n)-3+col(n))*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371076

/-- `col(n)*T(n-1,k-1)+(3*row(n)-3+col(n))*T(n-1,k)` -/
def P15176446664746737258.Spec : Prop :=
  ∀ n, P15176446664746737258.a n = A371076 n

theorem P15176446664746737258.correct : P15176446664746737258.Spec := by
  intro n
  simp only [A371076]

end A371076

/-! ## A371076.P2920967370682455086

`A233543(n)*A371080(n)`
-/

namespace A371076.P2920967370682455086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233543 n * A371080 n

end

end A371076.P2920967370682455086

namespace A371076

/-- `A233543(n)*A371080(n)` -/
def P2920967370682455086.Spec : Prop :=
  ∀ n, P2920967370682455086.a n = A371076 n

end A371076

/-!
# A371077: Square array read by ascending antidiagonals: A(n, k) = 3^n*Pochhammer(k/3, n).

The programs for A371077, there is no canonical definition to state claims against.
-/

/-! ## A371077.P10600070382652193463

`A333223(A380841(n)+1)`
-/

namespace A371077.P10600070382652193463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333223 (A380841 n + 1).toNat

end

end A371077.P10600070382652193463

/-! ## A371077.P3339673805772317540

`A265435(n)+A108611(A265435(n))²`
-/

namespace A371077.P3339673805772317540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265435 n + A108611 (A265435 n).toNat ^ 2

end

end A371077.P3339673805772317540

/-! ## A371077.P13439786471684757865

`A233763(A394530(n))`
-/

namespace A371077.P13439786471684757865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233763 (A394530 n).toNat

end

end A371077.P13439786471684757865

/-! ## A371077.P16583836536797886306

`A374521(A255494(n))+A357705(n)`
-/

namespace A371077.P16583836536797886306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374521 (A255494 n).toNat + A357705 n

end

end A371077.P16583836536797886306

/-! ## A371077.P15874609704091947792

`A048723(n)*A136213(A049290(n+1))`
-/

namespace A371077.P15874609704091947792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048723 n * A136213 (A049290 (n + 1)).toNat

end

end A371077.P15874609704091947792

/-!
# A371079: a(n) = Sum_{k=0..n} 3^(n - k)*Pochhammer(k/3, n - k). Row sums of A371077.

The programs for A371079, there is no canonical definition to state claims against.
-/

/-! ## A371079.P15941504122329205548

`A191795(A297708(n))`
-/

namespace A371079.P15941504122329205548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191795 (A297708 n).toNat

end

end A371079.P15941504122329205548

/-! ## A371079.P10360176178206871788

`A272612(A166699(n!))`
-/

namespace A371079.P10360176178206871788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272612 (A166699 (Nat.factorial n)).toNat

end

end A371079.P10360176178206871788

/-!
# A371080: Triangle read by rows: BellMatrix(Product_{p in P(n)} p), where P(n) = {k : k mod m = 1 and 1 <= k <= m*(n + 1)} and m = 3.

The programs for A371080, the canonical program `A371080.P15925860782218306365` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371080 has offset 0).

The definition of A371080 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371080.P15925860782218306365

`T(n-1,k-1)+(3*(row(n)-1)+col(n))*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371080

/-- `T(n-1,k-1)+(3*(row(n)-1)+col(n))*T(n-1,k)` -/
def P15925860782218306365.Spec : Prop :=
  ∀ n, P15925860782218306365.a n = A371080 n

theorem P15925860782218306365.correct : P15925860782218306365.Spec := by
  intro n
  simp only [A371080]

end A371080

/-! ## A371080.P232374287606009345

`A371076(C(row(n)+1, 2)+col(n))/col(n)!`
-/

namespace A371080.P232374287606009345
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A371076 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n) : ℚ) / (Nat.factorial (SequenceMachineLib.triCol n) : ℚ)

end

end A371080.P232374287606009345

namespace A371080

/-- `A371076(C(row(n)+1, 2)+col(n))/col(n)!` -/
def P232374287606009345.Spec : Prop :=
  ∀ n, P232374287606009345.a n = (A371080 n : ℚ)

end A371080

/-! ## A371080.P5970566320503603633

`T(n-1,k-1)-(3*(1-row(n))-col(n))*T(n-1,k)` with `a(0)=1`
-/

namespace A371080.P5970566320503603633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (3 * (1 - (SequenceMachineLib.triRow n : ℤ)) - (SequenceMachineLib.triCol n : ℤ)) * SequenceMachineLib.triUp a n

end

end A371080.P5970566320503603633

namespace A371080

/-- `T(n-1,k-1)-(3*(1-row(n))-col(n))*T(n-1,k)` -/
def P5970566320503603633.Spec : Prop :=
  ∀ n, P5970566320503603633.a n = A371080 n

/-- Found by the tactic `unfold_ring`. -/
theorem P5970566320503603633.correct : P5970566320503603633.Spec := by
  sequence_tactic Tactics.unfold_ring [A371080] [A371080.P5970566320503603633.a, A371080.P15925860782218306365.a] []

end A371080

/-! ## A371080.P12387293932315365974

`A371076(n)/A233543(n)`
-/

namespace A371080.P12387293932315365974
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A371076 n : ℚ) / (A233543 n : ℚ)

end

end A371080.P12387293932315365974

namespace A371080

/-- `A371076(n)/A233543(n)` -/
def P12387293932315365974.Spec : Prop :=
  ∀ n, P12387293932315365974.a n = (A371080 n : ℚ)

end A371080

/-!
# A371082: Composite numbers for which A324644(n)/A324198(n) = 2 and sigma(n) == 2 (mod 4).

The programs for A371082, there is no canonical definition to state claims against.
-/

/-! ## A371082.P9365224669723633622

`∩[A228058(n+1), A364286(n+1)]`
-/

namespace A371082.P9365224669723633622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228058 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364286 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371082.P9365224669723633622

/-! ## A371082.P3789604767614228619

`∩[A191218(n+1), A364286(n+1)]`
-/

namespace A371082.P3789604767614228619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191218 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364286 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371082.P3789604767614228619

/-! ## A371082.P5440723955928629705

`filter[A364286(n+1), A353812(#)]`
-/

namespace A371082.P5440723955928629705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364286 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353812 (f1 j).toNat = 1) n)

end

end A371082.P5440723955928629705

/-! ## A371082.P2708203033188247182

`filter[A364286(n+1), A358678(#)]`
-/

namespace A371082.P2708203033188247182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364286 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358678 (f1 j).toNat = 1) n)

end

end A371082.P2708203033188247182

/-! ## A371082.P14735857482110266989

`filter[A364286(n+1), A347870(#)]`
-/

namespace A371082.P14735857482110266989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364286 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A347870 (f1 j).toNat = 1) n)

end

end A371082.P14735857482110266989

/-!
# A371083: Nonsquarefree numbers that are not divisible by p^p for any prime p.

The programs for A371083, the canonical program `A371083.P15128586750102198142` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371083 has offset 1).

The definition of A371083 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8024 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A371083.P9953729565013375088

`filter[A013929(1+n), A359550(#)]`
-/

namespace A371083.P9953729565013375088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359550 (f1 j).toNat = 1) n)

end

end A371083.P9953729565013375088

namespace A371083

/-- `filter[A013929(1+n), A359550(#)]` -/
def P9953729565013375088.Spec : Prop :=
  ∀ n, P9953729565013375088.a n = A371083 (n + 1)

end A371083

/-! ## A371083.P14687008197790697579

`filter[A013929(1+n), A371084(#)]`
-/

namespace A371083.P14687008197790697579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371084 (f1 j).toNat = 1) n)

end

end A371083.P14687008197790697579

namespace A371083

/-- `filter[A013929(1+n), A371084(#)]` -/
def P14687008197790697579.Spec : Prop :=
  ∀ n, P14687008197790697579.a n = A371083 (n + 1)

end A371083

/-! ## A371083.P9048025129956590117

`filter[A305800(n+1), A371084(#)]`
-/

namespace A371083.P9048025129956590117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305800 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371084 (f1 j).toNat = 1) n)

end

end A371083.P9048025129956590117

namespace A371083

/-- `filter[A305800(n+1), A371084(#)]` -/
def P9048025129956590117.Spec : Prop :=
  ∀ n, P9048025129956590117.a n = A371083 (n + 1)

end A371083

/-! ## A371083.P12459012016806798658

`filter[A305801(n+1), A371084(#)]`
-/

namespace A371083.P12459012016806798658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371084 (f1 j).toNat = 1) n)

end

end A371083.P12459012016806798658

namespace A371083

/-- `filter[A305801(n+1), A371084(#)]` -/
def P12459012016806798658.Spec : Prop :=
  ∀ n, P12459012016806798658.a n = A371083 (n + 1)

end A371083

/-! ## A371083.P2471780515274315267

`filter[A305890(n+1), A371084(#)]`
-/

namespace A371083.P2471780515274315267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305890 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371084 (f1 j).toNat = 1) n)

end

end A371083.P2471780515274315267

namespace A371083

/-- `filter[A305890(n+1), A371084(#)]` -/
def P2471780515274315267.Spec : Prop :=
  ∀ n, P2471780515274315267.a n = A371083 (n + 1)

end A371083

/-! ## A371083.P6909012951419256990

`filter[A305900(n+1), A371084(#)]`
-/

namespace A371083.P6909012951419256990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371084 (f1 j).toNat = 1) n)

end

end A371083.P6909012951419256990

namespace A371083

/-- `filter[A305900(n+1), A371084(#)]` -/
def P6909012951419256990.Spec : Prop :=
  ∀ n, P6909012951419256990.a n = A371083 (n + 1)

end A371083

/-! ## A371083.P951730771686886649

`filter[A305903(n+1), A371084(#)]`
-/

namespace A371083.P951730771686886649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371084 (f1 j).toNat = 1) n)

end

end A371083.P951730771686886649

namespace A371083

/-- `filter[A305903(n+1), A371084(#)]` -/
def P951730771686886649.Spec : Prop :=
  ∀ n, P951730771686886649.a n = A371083 (n + 1)

end A371083

/-! ## A371083.P9189565228323853736

`filter[A305975(n+1), A371084(#)]`
-/

namespace A371083.P9189565228323853736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305975 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371084 (f1 j).toNat = 1) n)

end

end A371083.P9189565228323853736

namespace A371083

/-- `filter[A305975(n+1), A371084(#)]` -/
def P9189565228323853736.Spec : Prop :=
  ∀ n, P9189565228323853736.a n = A371083 (n + 1)

end A371083

/-! ## A371083.P3488762160737111082

`filter[A305976(n+1), A371084(#)]`
-/

namespace A371083.P3488762160737111082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371084 (f1 j).toNat = 1) n)

end

end A371083.P3488762160737111082

namespace A371083

/-- `filter[A305976(n+1), A371084(#)]` -/
def P3488762160737111082.Spec : Prop :=
  ∀ n, P3488762160737111082.a n = A371083 (n + 1)

end A371083

/-! ## A371083.P8749773220529266210

`filter[A305979(n+1), A371084(#)]`
-/

namespace A371083.P8749773220529266210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305979 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371084 (f1 j).toNat = 1) n)

end

end A371083.P8749773220529266210

namespace A371083

/-- `filter[A305979(n+1), A371084(#)]` -/
def P8749773220529266210.Spec : Prop :=
  ∀ n, P8749773220529266210.a n = A371083 (n + 1)

end A371083

/-! ## A371083.P9383136031970871031

`filter[A319704(n+1), A371084(#)]`
-/

namespace A371083.P9383136031970871031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319704 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371084 (f1 j).toNat = 1) n)

end

end A371083.P9383136031970871031

namespace A371083

/-- `filter[A319704(n+1), A371084(#)]` -/
def P9383136031970871031.Spec : Prop :=
  ∀ n, P9383136031970871031.a n = A371083 (n + 1)

end A371083

/-! ## A371083.P7463706788020613654

`filter[A319707(n+1), A371084(#)]`
-/

namespace A371083.P7463706788020613654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319707 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371084 (f1 j).toNat = 1) n)

end

end A371083.P7463706788020613654

namespace A371083

/-- `filter[A319707(n+1), A371084(#)]` -/
def P7463706788020613654.Spec : Prop :=
  ∀ n, P7463706788020613654.a n = A371083 (n + 1)

end A371083

/-! ## A371083.P18420780333781092315

`filter[A331304(n+1), A371084(#)]`
-/

namespace A371083.P18420780333781092315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331304 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371084 (f1 j).toNat = 1) n)

end

end A371083.P18420780333781092315

namespace A371083

/-- `filter[A331304(n+1), A371084(#)]` -/
def P18420780333781092315.Spec : Prop :=
  ∀ n, P18420780333781092315.a n = A371083 (n + 1)

end A371083

/-! ## A371083.P12560903980978369036

`filter[A305901(n+1), A371084(#)]`
-/

namespace A371083.P12560903980978369036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305901 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371084 (f1 j).toNat = 1) n)

end

end A371083.P12560903980978369036

namespace A371083

/-- `filter[A305901(n+1), A371084(#)]` -/
def P12560903980978369036.Spec : Prop :=
  ∀ n, P12560903980978369036.a n = A371083 (n + 1)

end A371083

/-! ## A371083.P15128586750102198142

`filter[A319927(n+1), A359550(#)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A371083

/-- `filter[A319927(n+1), A359550(#)]` -/
def P15128586750102198142.Spec : Prop :=
  ∀ n, P15128586750102198142.a n = A371083 (n + 1)

theorem P15128586750102198142.correct : P15128586750102198142.Spec := by
  intro n
  simp only [A371083, Nat.add_sub_cancel]

end A371083

/-! ## A371083.P10027000340149255964

`filter[A319927(n+1), A371084(#)]`
-/

namespace A371083.P10027000340149255964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319927 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371084 (f1 j).toNat = 1) n)

end

end A371083.P10027000340149255964

namespace A371083

/-- `filter[A319927(n+1), A371084(#)]` -/
def P10027000340149255964.Spec : Prop :=
  ∀ n, P10027000340149255964.a n = A371083 (n + 1)

end A371083

/-! ## A371083.P6254676762666437380

`filter[A105570(n), A359550(#)]`
-/

namespace A371083.P6254676762666437380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359550 (f1 j).toNat = 1) n)

end

end A371083.P6254676762666437380

namespace A371083

/-- `filter[A105570(n), A359550(#)]` -/
def P6254676762666437380.Spec : Prop :=
  ∀ n, P6254676762666437380.a n = A371083 (n + 1)

end A371083

/-! ## A371083.P15511874188897966139

`filter[A013929(n+1), A327936(#)]`
-/

namespace A371083.P15511874188897966139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A327936 (f1 j).toNat = 1) n)

end

end A371083.P15511874188897966139

namespace A371083

/-- `filter[A013929(n+1), A327936(#)]` -/
def P15511874188897966139.Spec : Prop :=
  ∀ n, P15511874188897966139.a n = A371083 (n + 1)

end A371083

/-! ## A371083.P1120133430496998035

`filter[A013929(n+1), A327939(#)]`
-/

namespace A371083.P1120133430496998035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A327939 (f1 j).toNat = 1) n)

end

end A371083.P1120133430496998035

namespace A371083

/-- `filter[A013929(n+1), A327939(#)]` -/
def P1120133430496998035.Spec : Prop :=
  ∀ n, P1120133430496998035.a n = A371083 (n + 1)

end A371083

/-! ## A371083.P6494658339151035036

`filter[A344180(n), A371084(#)]`
-/

namespace A371083.P6494658339151035036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371084 (f1 j).toNat = 1) n)

end

end A371083.P6494658339151035036

namespace A371083

/-- `filter[A344180(n), A371084(#)]` -/
def P6494658339151035036.Spec : Prop :=
  ∀ n, P6494658339151035036.a n = A371083 (n + 1)

end A371083

/-!
# A371084: a(n) = 1 if n is a nonsquarefree number not divisible by p^p for any prime p, otherwise 0.

The programs for A371084, the canonical program `A371084.P12406112099946689418` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371084 has offset 1).

The definition of A371084 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A359550, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A371084.P12406112099946689418

`(1-A008966(n+1))*A359550(n+1)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A371084

/-- `(1-A008966(n+1))*A359550(n+1)` -/
def P12406112099946689418.Spec : Prop :=
  ∀ n, P12406112099946689418.a n = A371084 (n + 1)

theorem P12406112099946689418.correct : P12406112099946689418.Spec := by
  intro n
  simp only [A371084, Nat.add_sub_cancel]

end A371084

/-! ## A371084.P7579186626762505676

`Δ[fp[A371083(n+1)]]`
-/

namespace A371084.P7579186626762505676
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371083 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A371084.P7579186626762505676

namespace A371084

/-- `Δ[fp[A371083(n+1)]]` -/
def P7579186626762505676.Spec : Prop :=
  ∀ n, P7579186626762505676.a n = A371084 (n + 1)

end A371084

/-! ## A371084.P2995716045661198928

`char[A371083(1+n)-1]`
-/

namespace A371084.P2995716045661198928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371083 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A371084.P2995716045661198928

namespace A371084

/-- `char[A371083(1+n)-1]` -/
def P2995716045661198928.Spec : Prop :=
  ∀ n, (P2995716045661198928.a n : ℤ) = A371084 (n + 1)

end A371084

/-! ## A371084.P12662025318864663424

`Δ[A377982(n)]%∏{p}[n+1, #^val(n+1, #²)]`
-/

namespace A371084.P12662025318864663424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377982 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) ((∏ p ∈ Nat.primeFactors (f2 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2) : ℕ) : ℤ)

end

end A371084.P12662025318864663424

namespace A371084

/-- `Δ[A377982(n)]%∏{p}[n+1, #^val(n+1, #²)]` -/
def P12662025318864663424.Spec : Prop :=
  ∀ n, P12662025318864663424.a n = A371084 (n + 1)

end A371084

/-! ## A371084.P7378727914346161226

`and(∏{e}[n+1, -floor(1/#)]+1, A365632(n+1)!)`
-/

namespace A371084.P7378727914346161226
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (∏ p ∈ Nat.primeFactors (f1 n), (-⌊1 / (Nat.factorization (f1 n) p : ℚ)⌋) + 1) (Nat.factorial (A365632 (n + 1)).toNat : ℤ)

end

end A371084.P7378727914346161226

namespace A371084

/-- `and(∏{e}[n+1, -floor(1/#)]+1, A365632(n+1)!)` -/
def P7378727914346161226.Spec : Prop :=
  ∀ n, P7378727914346161226.a n = A371084 (n + 1)

end A371084

/-! ## A371084.P11843956672763280531

`Δ[A377982(n)]%A003557(n+1)`
-/

namespace A371084.P11843956672763280531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377982 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A003557 (n + 1))

end

end A371084.P11843956672763280531

namespace A371084

/-- `Δ[A377982(n)]%A003557(n+1)` -/
def P11843956672763280531.Spec : Prop :=
  ∀ n, P11843956672763280531.a n = A371084 (n + 1)

end A371084

/-! ## A371084.P6292581972175690554

`A359550(n+1)-A008966(n+1)`
-/

namespace A371084.P6292581972175690554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359550 (n + 1) - A008966 (n + 1)

end

end A371084.P6292581972175690554

namespace A371084

/-- `A359550(n+1)-A008966(n+1)` -/
def P6292581972175690554.Spec : Prop :=
  ∀ n, P6292581972175690554.a n = A371084 (n + 1)

end A371084

/-! ## A371084.P4870443944459727296

`A107078(n+1)-A342023(n+1)`
-/

namespace A371084.P4870443944459727296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107078 (n + 1) - A342023 (n + 1)

end

end A371084.P4870443944459727296

namespace A371084

/-- `A107078(n+1)-A342023(n+1)` -/
def P4870443944459727296.Spec : Prop :=
  ∀ n, P4870443944459727296.a n = A371084 (n + 1)

end A371084

/-! ## A371084.P18286036977814560075

`A359550((n+1)*A107078(n+1))`
-/

namespace A371084.P18286036977814560075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359550 ((n + 1 : ℤ) * A107078 (n + 1)).toNat

end

end A371084.P18286036977814560075

namespace A371084

/-- `A359550((n+1)*A107078(n+1))` -/
def P18286036977814560075.Spec : Prop :=
  ∀ n, P18286036977814560075.a n = A371084 (n + 1)

end A371084

/-! ## A371084.P17956094783291122805

`A008683(A327939(n+1))-A008683(n+1)²`
-/

namespace A371084.P17956094783291122805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A327939 (n + 1)).toNat - A008683 (n + 1) ^ 2

end

end A371084.P17956094783291122805

namespace A371084

/-- `A008683(A327939(n+1))-A008683(n+1)²` -/
def P17956094783291122805.Spec : Prop :=
  ∀ n, P17956094783291122805.a n = A371084 (n + 1)

end A371084

/-! ## A371084.P12710829871489775498

`and(A007097(∏{e}[n+1, #]), A359550(n+1))`
-/

namespace A371084.P12710829871489775498
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007097 (∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) (A359550 (n + 1))

end

end A371084.P12710829871489775498

namespace A371084

/-- `and(A007097(∏{e}[n+1, #]), A359550(n+1))` -/
def P12710829871489775498.Spec : Prop :=
  ∀ n, P12710829871489775498.a n = A371084 (n + 1)

end A371084

/-!
# A371085: Nonsquarefree numbers k such that A003415(k) divides A276086(k), where A003415 is the arithmetic derivative, and A276086 is the primorial base exp-function.

The programs for A371085, there is no canonical definition to state claims against.
-/

/-! ## A371085.P11121538483245553673

`∩[A358222(n+1), A371086(n+1)]`
-/

namespace A371085.P11121538483245553673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371086 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371085.P11121538483245553673

/-! ## A371085.P8183355267797932630

`∩[A013929(n+1), A358222(n+1)]`
-/

namespace A371085.P8183355267797932630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358222 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371085.P8183355267797932630

/-! ## A371085.P7384806300915710576

`filter[A013929(n+1), A358220(#)]`
-/

namespace A371085.P7384806300915710576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358220 (f1 j).toNat = 1) n)

end

end A371085.P7384806300915710576

/-! ## A371085.P11198312766548221766

`filter[A358222(n+1), A359467(#)]`
-/

namespace A371085.P11198312766548221766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358222 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359467 (f1 j).toNat = 1) n)

end

end A371085.P11198312766548221766

/-! ## A371085.P16281312375434008118

`filter[A358222(n+1), A371084(#)]`
-/

namespace A371085.P16281312375434008118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358222 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371084 (f1 j).toNat = 1) n)

end

end A371085.P16281312375434008118

/-! ## A371085.P8503695172642514329

`filter[A371086(n+1), A358220(#)]`
-/

namespace A371085.P8503695172642514329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371086 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358220 (f1 j).toNat = 1) n)

end

end A371085.P8503695172642514329

/-! ## A371085.P5389485467193221521

`filter[A358221(n+1), A359467(#)]`
-/

namespace A371085.P5389485467193221521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359467 (f1 j).toNat = 1) n)

end

end A371085.P5389485467193221521

/-! ## A371085.P4123305955015081135

`filter[A371083(n+1), A358220(#)]`
-/

namespace A371085.P4123305955015081135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371083 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358220 (f1 j).toNat = 1) n)

end

end A371085.P4123305955015081135

/-! ## A371085.P18342158755141990497

`filter[A358221(n+1), A371084(#)]`
-/

namespace A371085.P18342158755141990497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371084 (f1 j).toNat = 1) n)

end

end A371085.P18342158755141990497

/-! ## A371085.P4161509078801273693

`filter[A400161(n+1), A358220(#)]`
-/

namespace A371085.P4161509078801273693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400161 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358220 (f1 j).toNat = 1) n)

end

end A371085.P4161509078801273693

/-!
# A371086: Nonsquarefree numbers k such that A003557(k) divides A276086(k), where A003557(k) is k divided by its largest squarefree divisor, and A276086 is the primorial base exp-function.

The programs for A371086, the canonical program `A371086.P1671055704542211525` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371086 has offset 1).

The definition of A371086 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7279 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A371086.P1671055704542211525

`filter[A013929(1+n), A371087(#)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A371086

/-- `filter[A013929(1+n), A371087(#)]` -/
def P1671055704542211525.Spec : Prop :=
  ∀ n, P1671055704542211525.a n = A371086 (n + 1)

theorem P1671055704542211525.correct : P1671055704542211525.Spec := by
  intro n
  simp only [A371086, Nat.add_sub_cancel]

end A371086

/-! ## A371086.P14910058198076418983

`filter[A319927(n+1), A371087(#)]`
-/

namespace A371086.P14910058198076418983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319927 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371086.P14910058198076418983

namespace A371086

/-- `filter[A319927(n+1), A371087(#)]` -/
def P14910058198076418983.Spec : Prop :=
  ∀ n, P14910058198076418983.a n = A371086 (n + 1)

end A371086

/-! ## A371086.P10799553914222098966

`filter[A307579(n+1), A371087(#)]`
-/

namespace A371086.P10799553914222098966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307579 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371086.P10799553914222098966

namespace A371086

/-- `filter[A307579(n+1), A371087(#)]` -/
def P10799553914222098966.Spec : Prop :=
  ∀ n, P10799553914222098966.a n = A371086 (n + 1)

end A371086

/-! ## A371086.P8149636461072619154

`filter[A038838(n+1), A371087(#)]`
-/

namespace A371086.P8149636461072619154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038838 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371086.P8149636461072619154

namespace A371086

/-- `filter[A038838(n+1), A371087(#)]` -/
def P8149636461072619154.Spec : Prop :=
  ∀ n, P8149636461072619154.a n = A371086 (n + 1)

end A371086

/-! ## A371086.P9942774527458959689

`filter[A335437(n+1), A371087(#)]`
-/

namespace A371086.P9942774527458959689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335437 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371086.P9942774527458959689

namespace A371086

/-- `filter[A335437(n+1), A371087(#)]` -/
def P9942774527458959689.Spec : Prop :=
  ∀ n, P9942774527458959689.a n = A371086 (n + 1)

end A371086

/-! ## A371086.P18363382533074450727

`filter[A393869(n+1), A371087(#)]`
-/

namespace A371086.P18363382533074450727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393869 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371086.P18363382533074450727

namespace A371086

/-- `filter[A393869(n+1), A371087(#)]` -/
def P18363382533074450727.Spec : Prop :=
  ∀ n, P18363382533074450727.a n = A371086 (n + 1)

end A371086

/-! ## A371086.P7895735406477905312

`filter[A046790(n+1), A371087(#)]`
-/

namespace A371086.P7895735406477905312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046790 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371086.P7895735406477905312

namespace A371086

/-- `filter[A046790(n+1), A371087(#)]` -/
def P7895735406477905312.Spec : Prop :=
  ∀ n, P7895735406477905312.a n = A371086 (n + 1)

end A371086

/-! ## A371086.P12523600527233835465

`filter[A072903(n+1), A371087(#)]`
-/

namespace A371086.P12523600527233835465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371086.P12523600527233835465

namespace A371086

/-- `filter[A072903(n+1), A371087(#)]` -/
def P12523600527233835465.Spec : Prop :=
  ∀ n, P12523600527233835465.a n = A371086 (n + 1)

end A371086

/-! ## A371086.P3824138495337277129

`filter[A359468(n+1), A371087(#)]`
-/

namespace A371086.P3824138495337277129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359468 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371086.P3824138495337277129

namespace A371086

/-- `filter[A359468(n+1), A371087(#)]` -/
def P3824138495337277129.Spec : Prop :=
  ∀ n, P3824138495337277129.a n = A371086 (n + 1)

end A371086

/-! ## A371086.P2065260681445153058

`filter[A143720(n+1), A371087(#)]`
-/

namespace A371086.P2065260681445153058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143720 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371086.P2065260681445153058

namespace A371086

/-- `filter[A143720(n+1), A371087(#)]` -/
def P2065260681445153058.Spec : Prop :=
  ∀ n, P2065260681445153058.a n = A371086 (n + 1)

end A371086

/-! ## A371086.P18103330018569952418

`filter[A080756(n+1), A371087(#)]`
-/

namespace A371086.P18103330018569952418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080756 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371086.P18103330018569952418

namespace A371086

/-- `filter[A080756(n+1), A371087(#)]` -/
def P18103330018569952418.Spec : Prop :=
  ∀ n, P18103330018569952418.a n = A371086 (n + 1)

end A371086

/-! ## A371086.P10344876610127535460

`filter[A162966(n+2), A371087(#)]`
-/

namespace A371086.P10344876610127535460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162966 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371086.P10344876610127535460

namespace A371086

/-- `filter[A162966(n+2), A371087(#)]` -/
def P10344876610127535460.Spec : Prop :=
  ∀ n, P10344876610127535460.a n = A371086 (n + 1)

end A371086

/-! ## A371086.P16648343537140973346

`filter[A230542(n+1), A371087(#)]`
-/

namespace A371086.P16648343537140973346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230542 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371086.P16648343537140973346

namespace A371086

/-- `filter[A230542(n+1), A371087(#)]` -/
def P16648343537140973346.Spec : Prop :=
  ∀ n, P16648343537140973346.a n = A371086 (n + 1)

end A371086

/-! ## A371086.P781462782346836891

`filter[A159836(n+1), A371087(#)]`
-/

namespace A371086.P781462782346836891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159836 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371086.P781462782346836891

namespace A371086

/-- `filter[A159836(n+1), A371087(#)]` -/
def P781462782346836891.Spec : Prop :=
  ∀ n, P781462782346836891.a n = A371086 (n + 1)

end A371086

/-! ## A371086.P12348960958640474814

`filter[A371088(n+1), A353626(#)]`
-/

namespace A371086.P12348960958640474814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371088 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353626 (f1 j).toNat = 1) n)

end

end A371086.P12348960958640474814

namespace A371086

/-- `filter[A371088(n+1), A353626(#)]` -/
def P12348960958640474814.Spec : Prop :=
  ∀ n, P12348960958640474814.a n = A371086 (n + 1)

end A371086

/-! ## A371086.P10913715980749622151

`filter[A371088(n+1), A359467(#)]`
-/

namespace A371086.P10913715980749622151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371088 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359467 (f1 j).toNat = 1) n)

end

end A371086.P10913715980749622151

namespace A371086

/-- `filter[A371088(n+1), A359467(#)]` -/
def P10913715980749622151.Spec : Prop :=
  ∀ n, P10913715980749622151.a n = A371086 (n + 1)

end A371086

/-! ## A371086.P11572477318839367831

`filter[A371088(n+1), A371084(#)]`
-/

namespace A371086.P11572477318839367831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371088 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371084 (f1 j).toNat = 1) n)

end

end A371086.P11572477318839367831

namespace A371086

/-- `filter[A371088(n+1), A371084(#)]` -/
def P11572477318839367831.Spec : Prop :=
  ∀ n, P11572477318839367831.a n = A371086 (n + 1)

end A371086

/-! ## A371086.P6238848343080667436

`∩[A013929(n+1), A371088(n+1)]`
-/

namespace A371086.P6238848343080667436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371086.P6238848343080667436

namespace A371086

/-- `∩[A013929(n+1), A371088(n+1)]` -/
def P6238848343080667436.Spec : Prop :=
  ∀ n, (P6238848343080667436.a n : ℤ) = A371086 (n + 1)

end A371086

/-! ## A371086.P2031100124358287054

`∩[A038838(n+1), A371088(n+1)]`
-/

namespace A371086.P2031100124358287054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038838 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371086.P2031100124358287054

namespace A371086

/-- `∩[A038838(n+1), A371088(n+1)]` -/
def P2031100124358287054.Spec : Prop :=
  ∀ n, (P2031100124358287054.a n : ℤ) = A371086 (n + 1)

end A371086

/-! ## A371086.P5096581548608558435

`∩[A046790(n+1), A371088(n+1)]`
-/

namespace A371086.P5096581548608558435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046790 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371086.P5096581548608558435

namespace A371086

/-- `∩[A046790(n+1), A371088(n+1)]` -/
def P5096581548608558435.Spec : Prop :=
  ∀ n, (P5096581548608558435.a n : ℤ) = A371086 (n + 1)

end A371086

/-!
# A371087: a(n) = 1 if A003557(n) divides A276086(n), otherwise a(n) = 0, where A003557(k) is k divided by its largest squarefree divisor, and A276086 is the primorial base exp-function.

The programs for A371087, the canonical program `A371087.P11975484603000500801` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371087 has offset 1).

The definition of A371087 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A371087.P12553622375854179632

`Δ[fp[A371088(n+1)]]`
-/

namespace A371087.P12553622375854179632
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371088 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A371087.P12553622375854179632

namespace A371087

/-- `Δ[fp[A371088(n+1)]]` -/
def P12553622375854179632.Spec : Prop :=
  ∀ n, P12553622375854179632.a n = A371087 (n + 1)

end A371087

/-! ## A371087.P3225075484878997165

`char[A371088(1+n)-1]`
-/

namespace A371087.P3225075484878997165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371088 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A371087.P3225075484878997165

namespace A371087

/-- `char[A371088(1+n)-1]` -/
def P3225075484878997165.Spec : Prop :=
  ∀ n, (P3225075484878997165.a n : ℤ) = A371087 (n + 1)

end A371087

/-! ## A371087.P16451268926762328280

`char[comp[A371089(1+n)-1]]`
-/

namespace A371087.P16451268926762328280
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371089 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A371087.P16451268926762328280

namespace A371087

/-- `char[comp[A371089(1+n)-1]]` -/
def P16451268926762328280.Spec : Prop :=
  ∀ n, (P16451268926762328280.a n : ℤ) = A371087 (n + 1)

end A371087

/-! ## A371087.P11975484603000500801

`A008966(A351250(1+n))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A371087

/-- `A008966(A351250(1+n))` -/
def P11975484603000500801.Spec : Prop :=
  ∀ n, P11975484603000500801.a n = A371087 (n + 1)

theorem P11975484603000500801.correct : P11975484603000500801.Spec := by
  intro n
  simp only [A371087, Nat.add_sub_cancel]

end A371087

/-! ## A371087.P14264032357681296103

`A000007(A276086(n+1)%((n+1)/∏{p}[n+1, #]))`
-/

namespace A371087.P14264032357681296103
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (Int.tmod (A276086 (n + 1)) (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ)))).toNat

end

end A371087.P14264032357681296103

namespace A371087

/-- `A000007(A276086(n+1)%((n+1)/∏{p}[n+1, #]))` -/
def P14264032357681296103.Spec : Prop :=
  ∀ n, P14264032357681296103.a n = A371087 (n + 1)

end A371087

/-! ## A371087.P4203617759851444288

`A359550(A165998(n)%A234208(n+1))`
-/

namespace A371087.P4203617759851444288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359550 (Int.tmod (A165998 n) (A234208 (n + 1))).toNat

end

end A371087.P4203617759851444288

namespace A371087

/-- `A359550(A165998(n)%A234208(n+1))` -/
def P4203617759851444288.Spec : Prop :=
  ∀ n, P4203617759851444288.a n = A371087 (n + 1)

end A371087

/-! ## A371087.P5802699816583469083

`A356172(A356151(A356164(A356151(A191002(n+1)))))`
-/

namespace A371087.P5802699816583469083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356172 (A356151 (A356164 (A356151 (A191002 (n + 1)).toNat).toNat).toNat).toNat

end

end A371087.P5802699816583469083

namespace A371087

/-- `A356172(A356151(A356164(A356151(A191002(n+1)))))` -/
def P5802699816583469083.Spec : Prop :=
  ∀ n, P5802699816583469083.a n = A371087 (n + 1)

end A371087

/-! ## A371087.P11740197962589847171

`A359429(A195199(n+1))`
-/

namespace A371087.P11740197962589847171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359429 (A195199 (n + 1)).toNat

end

end A371087.P11740197962589847171

namespace A371087

/-- `A359429(A195199(n+1))` -/
def P11740197962589847171.Spec : Prop :=
  ∀ n, P11740197962589847171.a n = A371087 (n + 1)

end A371087

/-!
# A371088: Numbers k such that A003557(k) divides A276086(k), where A003557(k) is k divided by its largest squarefree divisor, and A276086 is the primorial base exp-function.

The programs for A371088, the canonical program `A371088.P2231272270736928938` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371088 has offset 1).

The definition of A371088 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A371088.P2231272270736928938

`eq[1, A371087(1+n)]+1`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A371088

/-- `eq[1, A371087(1+n)]+1` -/
def P2231272270736928938.Spec : Prop :=
  ∀ n, (P2231272270736928938.a n : ℤ) = A371088 (n + 1)

theorem P2231272270736928938.correct : P2231272270736928938.Spec := by
  intro n
  simp only [A371088, Nat.add_sub_cancel]

end A371088

/-! ## A371088.P18155588447678151763

`comp[A371089(1+n)-1]+1`
-/

namespace A371088.P18155588447678151763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371089 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A371088.P18155588447678151763

namespace A371088

/-- `comp[A371089(1+n)-1]+1` -/
def P18155588447678151763.Spec : Prop :=
  ∀ n, (P18155588447678151763.a n : ℤ) = A371088 (n + 1)

end A371088

/-! ## A371088.P16055193592674178246

`filter[A317468(n+1), A371087(#)]`
-/

namespace A371088.P16055193592674178246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317468 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371088.P16055193592674178246

namespace A371088

/-- `filter[A317468(n+1), A371087(#)]` -/
def P16055193592674178246.Spec : Prop :=
  ∀ n, P16055193592674178246.a n = A371088 (n + 1)

end A371088

/-! ## A371088.P17929132233045149274

`record[A000027(n+1)*A371087(n+1)]`
-/

namespace A371088.P17929132233045149274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) * A371087 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A371088.P17929132233045149274

namespace A371088

/-- `record[A000027(n+1)*A371087(n+1)]` -/
def P17929132233045149274.Spec : Prop :=
  ∀ n, P17929132233045149274.a n = A371088 (n + 1)

end A371088

/-! ## A371088.P3009887668274776017

`filter[A048103(n+1), A371087(#)]`
-/

namespace A371088.P3009887668274776017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048103 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371088.P3009887668274776017

namespace A371088

/-- `filter[A048103(n+1), A371087(#)]` -/
def P3009887668274776017.Spec : Prop :=
  ∀ n, P3009887668274776017.a n = A371088 (n + 1)

end A371088

/-! ## A371088.P17097307522532840206

`filter[A042968(n+1), A371087(#)]`
-/

namespace A371088.P17097307522532840206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042968 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371088.P17097307522532840206

namespace A371088

/-- `filter[A042968(n+1), A371087(#)]` -/
def P17097307522532840206.Spec : Prop :=
  ∀ n, P17097307522532840206.a n = A371088 (n + 1)

end A371088

/-! ## A371088.P6348787360104379675

`filter[A359794(n+1), A371087(#)]`
-/

namespace A371088.P6348787360104379675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359794 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371088.P6348787360104379675

namespace A371088

/-- `filter[A359794(n+1), A371087(#)]` -/
def P6348787360104379675.Spec : Prop :=
  ∀ n, P6348787360104379675.a n = A371088 (n + 1)

end A371088

/-! ## A371088.P7784016141659596130

`filter[A207481(n+1), A371087(#)]`
-/

namespace A371088.P7784016141659596130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207481 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371088.P7784016141659596130

namespace A371088

/-- `filter[A207481(n+1), A371087(#)]` -/
def P7784016141659596130.Spec : Prop :=
  ∀ n, P7784016141659596130.a n = A371088 (n + 1)

end A371088

/-! ## A371088.P14109964869159363472

`filter[A047592(n+1), A371087(#)]`
-/

namespace A371088.P14109964869159363472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047592 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371088.P14109964869159363472

namespace A371088

/-- `filter[A047592(n+1), A371087(#)]` -/
def P14109964869159363472.Spec : Prop :=
  ∀ n, P14109964869159363472.a n = A371088 (n + 1)

end A371088

/-! ## A371088.P10995269371708189585

`filter[A047588(n+2), A371087(#)]`
-/

namespace A371088.P10995269371708189585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047588 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371088.P10995269371708189585

namespace A371088

/-- `filter[A047588(n+2), A371087(#)]` -/
def P10995269371708189585.Spec : Prop :=
  ∀ n, P10995269371708189585.a n = A371088 (n + 1)

end A371088

/-! ## A371088.P4240241784872361900

`filter[A382746(n+1), A371087(#)]`
-/

namespace A371088.P4240241784872361900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382746 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371088.P4240241784872361900

namespace A371088

/-- `filter[A382746(n+1), A371087(#)]` -/
def P4240241784872361900.Spec : Prop :=
  ∀ n, P4240241784872361900.a n = A371088 (n + 1)

end A371088

/-! ## A371088.P12156398748440847090

`filter[A168186(n+1), A371087(#)]`
-/

namespace A371088.P12156398748440847090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168186 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371088.P12156398748440847090

namespace A371088

/-- `filter[A168186(n+1), A371087(#)]` -/
def P12156398748440847090.Spec : Prop :=
  ∀ n, P12156398748440847090.a n = A371088 (n + 1)

end A371088

/-! ## A371088.P10787076245119533447

`filter[A064598(n+1), A371087(#)]`
-/

namespace A371088.P10787076245119533447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064598 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371088.P10787076245119533447

namespace A371088

/-- `filter[A064598(n+1), A371087(#)]` -/
def P10787076245119533447.Spec : Prop :=
  ∀ n, P10787076245119533447.a n = A371088 (n + 1)

end A371088

/-! ## A371088.P1234324159615672780

`filter[A110303(n+1), A371087(#)]`
-/

namespace A371088.P1234324159615672780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110303 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371088.P1234324159615672780

namespace A371088

/-- `filter[A110303(n+1), A371087(#)]` -/
def P1234324159615672780.Spec : Prop :=
  ∀ n, P1234324159615672780.a n = A371088 (n + 1)

end A371088

/-! ## A371088.P972469031780199446

`filter[A386807(n+1), A371087(#)]`
-/

namespace A371088.P972469031780199446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386807 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371088.P972469031780199446

namespace A371088

/-- `filter[A386807(n+1), A371087(#)]` -/
def P972469031780199446.Spec : Prop :=
  ∀ n, P972469031780199446.a n = A371088 (n + 1)

end A371088

/-! ## A371088.P5149058261023921540

`filter[A352796(n+1), A371087(#)]`
-/

namespace A371088.P5149058261023921540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352796 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371088.P5149058261023921540

namespace A371088

/-- `filter[A352796(n+1), A371087(#)]` -/
def P5149058261023921540.Spec : Prop :=
  ∀ n, P5149058261023921540.a n = A371088 (n + 1)

end A371088

/-! ## A371088.P14087420936755227851

`filter[A144972(n+1), A371087(#)]`
-/

namespace A371088.P14087420936755227851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144972 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371088.P14087420936755227851

namespace A371088

/-- `filter[A144972(n+1), A371087(#)]` -/
def P14087420936755227851.Spec : Prop :=
  ∀ n, P14087420936755227851.a n = A371088 (n + 1)

end A371088

/-! ## A371088.P8401931247609053329

`filter[A068937(n+1), A371087(#)]`
-/

namespace A371088.P8401931247609053329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068937 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371088.P8401931247609053329

namespace A371088

/-- `filter[A068937(n+1), A371087(#)]` -/
def P8401931247609053329.Spec : Prop :=
  ∀ n, P8401931247609053329.a n = A371088 (n + 1)

end A371088

/-! ## A371088.P3190899547467822615

`filter[A069782(n+1), A371087(#)]`
-/

namespace A371088.P3190899547467822615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371088.P3190899547467822615

namespace A371088

/-- `filter[A069782(n+1), A371087(#)]` -/
def P3190899547467822615.Spec : Prop :=
  ∀ n, P3190899547467822615.a n = A371088 (n + 1)

end A371088

/-! ## A371088.P439084000785336274

`filter[A099479(n+1), A371087(#)]`
-/

namespace A371088.P439084000785336274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099479 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371087 (f1 j).toNat = 1) n)

end

end A371088.P439084000785336274

namespace A371088

/-- `filter[A099479(n+1), A371087(#)]` -/
def P439084000785336274.Spec : Prop :=
  ∀ n, P439084000785336274.a n = A371088 (n + 1)

end A371088

/-!
# A371089: Numbers k such that A003557(k) does not divide A276086(k), where A003557(k) is k divided by its largest squarefree divisor, and A276086 is the primorial base exp-function.

The programs for A371089, the canonical program `A371089.P15191308244992065629` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371089 has offset 1).

The definition of A371089 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A371089.P15191308244992065629

`lt[1, gcd(n, A351230(n))]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A371089

/-- `lt[1, gcd(n, A351230(n))]` -/
def P15191308244992065629.Spec : Prop :=
  ∀ n, (P15191308244992065629.a n : ℤ) = A371089 (n + 1)

theorem P15191308244992065629.correct : P15191308244992065629.Spec := by
  intro n
  simp only [A371089, Nat.add_sub_cancel]

end A371089

/-! ## A371089.P14949748269332565006

`eq[0, A371087(1+n)]+1`
-/

namespace A371089.P14949748269332565006
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371087 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A371089.P14949748269332565006

namespace A371089

/-- `eq[0, A371087(1+n)]+1` -/
def P14949748269332565006.Spec : Prop :=
  ∀ n, (P14949748269332565006.a n : ℤ) = A371089 (n + 1)

end A371089

/-! ## A371089.P18309123445410607081

`comp[(n+1)*A371087(n+1)]`
-/

namespace A371089.P18309123445410607081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A371087 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A371089.P18309123445410607081

namespace A371089

/-- `comp[(n+1)*A371087(n+1)]` -/
def P18309123445410607081.Spec : Prop :=
  ∀ n, (P18309123445410607081.a n : ℤ) = A371089 (n + 1)

end A371089

/-! ## A371089.P14001072456774032533

`eq[2, 2+A008966(A351250(n+1))]+1`
-/

namespace A371089.P14001072456774032533
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + A008966 (A351250 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A371089.P14001072456774032533

namespace A371089

/-- `eq[2, 2+A008966(A351250(n+1))]+1` -/
def P14001072456774032533.Spec : Prop :=
  ∀ n, (P14001072456774032533.a n : ℤ) = A371089 (n + 1)

end A371089

/-! ## A371089.P6531472930534754107

`comp[A371088(n+1)-1]+1`
-/

namespace A371089.P6531472930534754107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371088 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A371089.P6531472930534754107

namespace A371089

/-- `comp[A371088(n+1)-1]+1` -/
def P6531472930534754107.Spec : Prop :=
  ∀ n, (P6531472930534754107.a n : ℤ) = A371089 (n + 1)

end A371089

/-! ## A371089.P8821475060162738437

`lt[A371087(n+1), A157928(n)]+1`
-/

namespace A371089.P8821475060162738437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371087 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157928 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A371089.P8821475060162738437

namespace A371089

/-- `lt[A371087(n+1), A157928(n)]+1` -/
def P8821475060162738437.Spec : Prop :=
  ∀ n, (P8821475060162738437.a n : ℤ) = A371089 (n + 1)

end A371089

/-!
# A371091: Number of 1's in the recursive decomposition of primorial base expansion of n.

The programs for A371091, the canonical program `A371091.P8417304100596818762` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371091 has offset 0).

The definition of A371091 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A371091.P8417304100596818762

`a(A276093(n))+a(A276088(n))` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A371091

/-- `a(A276093(n))+a(A276088(n))` -/
def P8417304100596818762.Spec : Prop :=
  ∀ n, (P8417304100596818762.a n : ℤ) = A371091 n

theorem P8417304100596818762.correct : P8417304100596818762.Spec := by
  intro n
  simp only [A371091]

end A371091

/-!
# A371092: a(n) = floor((A000265(3*n+1)+5)/6), where A000265 gives the odd part of its argument.

The programs for A371092, the canonical program `A371092.P362407384602994436` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371092 has offset 0).

The definition of A371092 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor((A000265(3*n+1)+5)/6)` (program `A371092.P362407384602994436`, by `A371092.P362407384602994436.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A371092.P1671906542229753097

`floor((A000265(1+3*n)+5)/6)`
-/

namespace A371092.P1671906542229753097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000265 (1 + 3 * n) + 5 : ℚ) / 6⌋

end

end A371092.P1671906542229753097

namespace A371092

/-- `floor((A000265(1+3*n)+5)/6)` -/
def P1671906542229753097.Spec : Prop :=
  ∀ n, P1671906542229753097.a n = A371092 n

/-- Found by the tactic `unfold_ring`. -/
theorem P1671906542229753097.correct : P1671906542229753097.Spec := by
  sequence_tactic Tactics.unfold_ring [A371092] [A371092.P1671906542229753097.a, A371092.P362407384602994436.a] []

end A371092

/-! ## A371092.P362407384602994436

`floor((A000265(3*n+1)+5)/6)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A371092

/-- `floor((A000265(3*n+1)+5)/6)` -/
def P362407384602994436.Spec : Prop :=
  ∀ n, P362407384602994436.a n = A371092 n

theorem P362407384602994436.correct : P362407384602994436.Spec := by
  intro n
  simp only [A371092]

end A371092

/-! ## A371092.P6266770049959804626

`ceil(A067745(1+n)/6)`
-/

namespace A371092.P6266770049959804626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A067745 (1 + n) : ℚ) / 6⌉

end

end A371092.P6266770049959804626

namespace A371092

/-- `ceil(A067745(1+n)/6)` -/
def P6266770049959804626.Spec : Prop :=
  ∀ n, P6266770049959804626.a n = A371092 n

/-- Found by the tactic `floor_residues_references`. -/
theorem P6266770049959804626.correct : P6266770049959804626.Spec := by
  sequence_tactic Tactics.floor_residues_references [A371092] [A371092.P6266770049959804626.a, A371092.P362407384602994436.a] [A000265, A000265.P16482698636471710744.a, A067745, A067745.P11467522278281817014.a]

end A371092

/-! ## A371092.P15919955939456391271

`ceil(A000265(3*n+1)/6)`
-/

namespace A371092.P15919955939456391271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000265 (3 * n + 1) : ℚ) / 6⌉

end

end A371092.P15919955939456391271

namespace A371092

/-- `ceil(A000265(3*n+1)/6)` -/
def P15919955939456391271.Spec : Prop :=
  ∀ n, P15919955939456391271.a n = A371092 n

/-- Found by the tactic `floor_residues_references`. -/
theorem P15919955939456391271.correct : P15919955939456391271.Spec := by
  sequence_tactic Tactics.floor_residues_references [A371092] [A371092.P15919955939456391271.a, A371092.P362407384602994436.a] [A000265, A000265.P16482698636471710744.a]

end A371092

/-! ## A371092.P4463431353106895563

`ceil(A126760(3*n+1)/2)`
-/

namespace A371092.P4463431353106895563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A126760 (3 * n + 1) : ℚ) / 2⌉

end

end A371092.P4463431353106895563

namespace A371092

/-- `ceil(A126760(3*n+1)/2)` -/
def P4463431353106895563.Spec : Prop :=
  ∀ n, P4463431353106895563.a n = A371092 n

end A371092

/-! ## A371092.P16255908346319526878

`floor(A126759(3*n+1)/2)`
-/

namespace A371092.P16255908346319526878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A126759 (3 * n + 1) : ℚ) / 2⌋

end

end A371092.P16255908346319526878

namespace A371092

/-- `floor(A126759(3*n+1)/2)` -/
def P16255908346319526878.Spec : Prop :=
  ∀ n, P16255908346319526878.a n = A371092 n

end A371092

/-! ## A371092.P15855391748457567849

`floor(A025480(3*n)/3)+1`
-/

namespace A371092.P15855391748457567849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A025480 (3 * n) : ℚ) / 3⌋ + 1

end

end A371092.P15855391748457567849

namespace A371092

/-- `floor(A025480(3*n)/3)+1` -/
def P15855391748457567849.Spec : Prop :=
  ∀ n, P15855391748457567849.a n = A371092 n

end A371092

/-! ## A371092.P5080868269877121413

`ceil(A003602(3*n+1)/3)`
-/

namespace A371092.P5080868269877121413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A003602 (3 * n + 1) : ℚ) / 3⌉

end

end A371092.P5080868269877121413

namespace A371092

/-- `ceil(A003602(3*n+1)/3)` -/
def P5080868269877121413.Spec : Prop :=
  ∀ n, P5080868269877121413.a n = A371092 n

end A371092

/-! ## A371092.P13570988122323793357

`A097992(A067745(n+1))`
-/

namespace A371092.P13570988122323793357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097992 (A067745 (n + 1)).toNat

end

end A371092.P13570988122323793357

namespace A371092

/-- `A097992(A067745(n+1))` -/
def P13570988122323793357.Spec : Prop :=
  ∀ n, P13570988122323793357.a n = A371092 n

end A371092

/-! ## A371092.P17265355492404049082

`A008615(A067745(n+1)+1)`
-/

namespace A371092.P17265355492404049082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (A067745 (n + 1) + 1).toNat

end

end A371092.P17265355492404049082

namespace A371092

/-- `A008615(A067745(n+1)+1)` -/
def P17265355492404049082.Spec : Prop :=
  ∀ n, P17265355492404049082.a n = A371092 n

end A371092

/-!
# A371093: a(n) is the 2-adic valuation of 3n+1.

The programs for A371093, the canonical program `A371093.P8625920196172340784` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371093 has offset 0).

The definition of A371093 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371093.P8795550066380334970

`val(1+3*n, 2)`
-/

namespace A371093.P8795550066380334970
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (1 + 3 * n) 2

end

end A371093.P8795550066380334970

namespace A371093

/-- `val(1+3*n, 2)` -/
def P8795550066380334970.Spec : Prop :=
  ∀ n, (P8795550066380334970.a n : ℤ) = A371093 n

end A371093

/-! ## A371093.P8625920196172340784

`A007814(A016777(n))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A371093

/-- `A007814(A016777(n))` -/
def P8625920196172340784.Spec : Prop :=
  ∀ n, P8625920196172340784.a n = A371093 n

theorem P8625920196172340784.correct : P8625920196172340784.Spec := by
  intro n
  simp only [A371093]

end A371093

/-! ## A371093.P3123777429169323420

`val(n+Δ[n²], 2)%19`
-/

namespace A371093.P3123777429169323420
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation ((n : ℤ) + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))).toNat 2 % 19

end

end A371093.P3123777429169323420

namespace A371093

/-- `val(n+Δ[n²], 2)%19` -/
def P3123777429169323420.Spec : Prop :=
  ∀ n, (P3123777429169323420.a n : ℤ) = A371093 n

end A371093

/-! ## A371093.P16171687075523236244

`val((Δ[n²]+n)², 2)/2`
-/

namespace A371093.P16171687075523236244
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (((f1 (n + 1) : ℤ) - (f1 n : ℤ) + (n : ℤ)) ^ 2).toNat 2 : ℚ) / 2

end

end A371093.P16171687075523236244

namespace A371093

/-- `val((Δ[n²]+n)², 2)/2` -/
def P16171687075523236244.Spec : Prop :=
  ∀ n, P16171687075523236244.a n = (A371093 n : ℚ)

end A371093

/-! ## A371093.P8238742553876021324

`A375961(n)-1`
-/

namespace A371093.P8238742553876021324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375961 n - 1

end

end A371093.P8238742553876021324

namespace A371093

/-- `A375961(n)-1` -/
def P8238742553876021324.Spec : Prop :=
  ∀ n, P8238742553876021324.a n = A371093 n

/-- Found by the tactic `unfold_references`. -/
theorem P8238742553876021324.correct : P8238742553876021324.Spec := by
  sequence_tactic Tactics.unfold_references [A371093] [A371093.P8238742553876021324.a, A371093.P8625920196172340784.a] [A007814, A007814.P13537437864234730737.a, A016777, A016777.P9931792138852554157.a, A375961, A375961.P871565758720273220.a, A001511, A001511.P17146462531039486101.a, A006519, A006519.P10435570611646570274.a, A171977, A171977.P14092944863121073856.a] {features := []}

end A371093

/-! ## A371093.P8200878778211984517

`A087229(n)-2`
-/

namespace A371093.P8200878778211984517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087229 n - 2

end

end A371093.P8200878778211984517

namespace A371093

/-- `A087229(n)-2` -/
def P8200878778211984517.Spec : Prop :=
  ∀ n, P8200878778211984517.a n = A371093 n

end A371093

/-! ## A371093.P12215266296710756118

`val(A016933(n), 2)-1`
-/

namespace A371093.P12215266296710756118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (A016933 n).toNat 2 : ℤ) - 1

end

end A371093.P12215266296710756118

namespace A371093

/-- `val(A016933(n), 2)-1` -/
def P12215266296710756118.Spec : Prop :=
  ∀ n, P12215266296710756118.a n = A371093 n

end A371093

/-! ## A371093.P3503578152224172973

`A023444(A087229(n))`
-/

namespace A371093.P3503578152224172973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A087229 n).toNat

end

end A371093.P3503578152224172973

namespace A371093

/-- `A023444(A087229(n))` -/
def P3503578152224172973.Spec : Prop :=
  ∀ n, P3503578152224172973.a n = A371093 n

end A371093

/-! ## A371093.P11598560976508260076

`A036555(n)-A240883(n)`
-/

namespace A371093.P11598560976508260076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036555 n - A240883 n

end

end A371093.P11598560976508260076

namespace A371093

/-- `A036555(n)-A240883(n)` -/
def P11598560976508260076.Spec : Prop :=
  ∀ n, P11598560976508260076.a n = A371093 n

end A371093

/-! ## A371093.P11772890964799770785

`A268726(A396059(n))`
-/

namespace A371093.P11772890964799770785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268726 (A396059 n).toNat

end

end A371093.P11772890964799770785

namespace A371093

/-- `A268726(A396059(n))` -/
def P11772890964799770785.Spec : Prop :=
  ∀ n, P11772890964799770785.a n = A371093 n

end A371093

/-! ## A371093.P4591793650939374199

`A244417(3*n+1)`
-/

namespace A371093.P4591793650939374199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244417 (3 * n + 1)

end

end A371093.P4591793650939374199

namespace A371093

/-- `A244417(3*n+1)` -/
def P4591793650939374199.Spec : Prop :=
  ∀ n, P4591793650939374199.a n = A371093 n

end A371093

/-! ## A371093.P18143596395732932828

`A085058(3*n)-2`
-/

namespace A371093.P18143596395732932828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085058 (3 * n) - 2

end

end A371093.P18143596395732932828

namespace A371093

/-- `A085058(3*n)-2` -/
def P18143596395732932828.Spec : Prop :=
  ∀ n, P18143596395732932828.a n = A371093 n

/-- Found by the tactic `unfold_grind_references`. -/
theorem P18143596395732932828.correct : P18143596395732932828.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A371093] [A371093.P18143596395732932828.a, A371093.P8625920196172340784.a] [A007814, A007814.P13537437864234730737.a, A016777, A016777.P9931792138852554157.a, A085058, A085058.P14130226451424256143.a, A001511, A001511.P17146462531039486101.a, A006519, A006519.P10435570611646570274.a, A171977, A171977.P14092944863121073856.a]

end A371093

/-! ## A371093.P17868765906765609153

`A002487(A135481(3*n))`
-/

namespace A371093.P17868765906765609153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (A135481 (3 * n)).toNat

end

end A371093.P17868765906765609153

namespace A371093

/-- `A002487(A135481(3*n))` -/
def P17868765906765609153.Spec : Prop :=
  ∀ n, P17868765906765609153.a n = A371093 n

end A371093

/-! ## A371093.P4200521484776823288

`A087230(2*n)-2`
-/

namespace A371093.P4200521484776823288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087230 (2 * n) - 2

end

end A371093.P4200521484776823288

namespace A371093

/-- `A087230(2*n)-2` -/
def P4200521484776823288.Spec : Prop :=
  ∀ n, P4200521484776823288.a n = A371093 n

end A371093

/-! ## A371093.P7622091884157800961

`A063574(A266303(n))`
-/

namespace A371093.P7622091884157800961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063574 (A266303 n).toNat

end

end A371093.P7622091884157800961

namespace A371093

/-- `A063574(A266303(n))` -/
def P7622091884157800961.Spec : Prop :=
  ∀ n, P7622091884157800961.a n = A371093 n

end A371093

/-! ## A371093.P18437122842066773533

`A046818(2*n)-A046818(n)`
-/

namespace A371093.P18437122842066773533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046818 (2 * n) - A046818 n

end

end A371093.P18437122842066773533

namespace A371093

/-- `A046818(2*n)-A046818(n)` -/
def P18437122842066773533.Spec : Prop :=
  ∀ n, P18437122842066773533.a n = A371093 n

end A371093

/-! ## A371093.P5182625421754750555

`A240883(2*n)-A240883(n)`
-/

namespace A371093.P5182625421754750555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240883 (2 * n) - A240883 n

end

end A371093.P5182625421754750555

namespace A371093

/-- `A240883(2*n)-A240883(n)` -/
def P5182625421754750555.Spec : Prop :=
  ∀ n, P5182625421754750555.a n = A371093 n

end A371093

/-! ## A371093.P12046889869657029870

`A007814(1+3*n)`
-/

namespace A371093.P12046889869657029870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (1 + 3 * n)

end

end A371093.P12046889869657029870

namespace A371093

/-- `A007814(1+3*n)` -/
def P12046889869657029870.Spec : Prop :=
  ∀ n, P12046889869657029870.a n = A371093 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12046889869657029870.correct : P12046889869657029870.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371093] [A371093.P12046889869657029870.a, A371093.P8625920196172340784.a] [A007814, A007814.P13537437864234730737.a, A016777, A016777.P9931792138852554157.a, A001511, A001511.P17146462531039486101.a, A006519, A006519.P10435570611646570274.a, A171977, A171977.P14092944863121073856.a]

end A371093

/-! ## A371093.P1772534206596525579

`A169611(3*n+1)`
-/

namespace A371093.P1772534206596525579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169611 (3 * n + 1)

end

end A371093.P1772534206596525579

namespace A371093

/-- `A169611(3*n+1)` -/
def P1772534206596525579.Spec : Prop :=
  ∀ n, P1772534206596525579.a n = A371093 n

end A371093

/-! ## A371093.P8815211146804857563

`A375782(A016813(n))-1`
-/

namespace A371093.P8815211146804857563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375782 (A016813 n).toNat - 1

end

end A371093.P8815211146804857563

namespace A371093

/-- `A375782(A016813(n))-1` -/
def P8815211146804857563.Spec : Prop :=
  ∀ n, P8815211146804857563.a n = A371093 n

end A371093

/-!
# A371094: a(n) = m*(2^e) + ((4^e)-1)/3, where m = 3n+1, and e is the 2-adic valuation of m.

The programs for A371094, there is no canonical definition to state claims against.
-/

/-! ## A371094.P2905489187249185875

`A372289(A016777(n))`
-/

namespace A371094.P2905489187249185875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372289 (A016777 n).toNat

end

end A371094.P2905489187249185875

/-! ## A371094.P11457079218261408123

`A372289(1+3*n)`
-/

namespace A371094.P11457079218261408123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372289 (1 + 3 * n)

end

end A371094.P11457079218261408123

/-!
# A371097: Array A read by upward antidiagonals in which the entry A(n,k) in row n and column k is defined by A(n, k) = A371092(A371095(n, k)), n,k >= 1.

The programs for A371097, there is no canonical definition to state claims against.
-/

/-! ## A371097.P4654188037348844574

`A371092(A371095(n+1))`
-/

namespace A371097.P4654188037348844574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371092 (A371095 (n + 1)).toNat

end

end A371097.P4654188037348844574

/-! ## A371097.P10166324463395332027

`A371092(A371095(C(col(n)+1+row(n)-col(n)+1-1, 2)+col(n)+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A371097.P10166324463395332027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371092 (A371095 (Nat.choose ((SequenceMachineLib.triCol n + 1 : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) - 1).toNat 2 + (SequenceMachineLib.triCol n + 1))).toNat

end

end A371097.P10166324463395332027

/-! ## A371097.P6725562008267826355

`A371092(A371095(C(row(n)-col(n)+1+col(n)+1-1, 2)+col(n)+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A371097.P6725562008267826355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371092 (A371095 (Nat.choose ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 + (SequenceMachineLib.triCol n + 1 : ℤ) - 1).toNat 2 + (SequenceMachineLib.triCol n + 1))).toNat

end

end A371097.P6725562008267826355

/-! ## A371097.P3658268837908037955

`A001222(∑[A007053(n+3)-A060683(n+1)])`
-/

namespace A371097.P3658268837908037955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007053 (n + 3) - A060683 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A371097.P3658268837908037955

/-! ## A371097.P9436961266364183932

`A105265(A397422(n))`
-/

namespace A371097.P9436961266364183932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105265 (A397422 n).toNat

end

end A371097.P9436961266364183932

/-!
# A371098: a(n) = gcd(2n+1, A276086(2n+1)), where A276086 is the primorial base exp-function.

The programs for A371098, the canonical program `A371098.P1484971539305867927` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371098 has offset 0).

The definition of A371098 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(2*n+1, A276086(2*n))` (program `A371098.P1484971539305867927`, by `A371098.P1484971539305867927.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A371098.P3018448202097454328

`A324198(2*n+1)`
-/

namespace A371098.P3018448202097454328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324198 (2 * n + 1)

end

end A371098.P3018448202097454328

namespace A371098

/-- `A324198(2*n+1)` -/
def P3018448202097454328.Spec : Prop :=
  ∀ n, P3018448202097454328.a n = A371098 n

end A371098

/-! ## A371098.P1484971539305867927

`gcd(2*n+1, A276086(2*n))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A371098

/-- `gcd(2*n+1, A276086(2*n))` -/
def P1484971539305867927.Spec : Prop :=
  ∀ n, (P1484971539305867927.a n : ℤ) = A371098 n

theorem P1484971539305867927.correct : P1484971539305867927.Spec := by
  intro n
  simp only [A371098]

end A371098

/-! ## A371098.P18049894779714331695

`gcd(2*n+1, A276086(2*n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A371098.P18049894779714331695
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * n + 1 : ℤ) (A276086 (2 * n + 1))

end

end A371098.P18049894779714331695

namespace A371098

/-- `gcd(2*n+1, A276086(2*n+1))` -/
def P18049894779714331695.Spec : Prop :=
  ∀ n, (P18049894779714331695.a n : ℤ) = A371098 n

end A371098

/-! ## A371098.P10218434447404585719

`A324646(Δ[n²])`
-/

namespace A371098.P10218434447404585719
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324646 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A371098.P10218434447404585719

namespace A371098

/-- `A324646(Δ[n²])` -/
def P10218434447404585719.Spec : Prop :=
  ∀ n, P10218434447404585719.a n = A371098 n

/-- Found by the tactic `unfold_grind_references`. -/
theorem P10218434447404585719.correct : P10218434447404585719.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A371098] [A371098.P10218434447404585719.f1, A371098.P10218434447404585719.a, A371098.P1484971539305867927.a] [A276086, A276086.P2628529171982043184.a, A324646, A324646.P12832863063281471246.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a]

end A371098

/-! ## A371098.P350538566207709669

`A324198(record[xor(1, n)])`
-/

namespace A371098.P350538566207709669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324198 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A371098.P350538566207709669

namespace A371098

/-- `A324198(record[xor(1, n)])` -/
def P350538566207709669.Spec : Prop :=
  ∀ n, P350538566207709669.a n = A371098 n

end A371098

/-! ## A371098.P10661201435508869077

`(2*n+1)/A351250(2*n+1)`
-/

namespace A371098.P10661201435508869077
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℚ) / (A351250 (2 * n + 1) : ℚ)

end

end A371098.P10661201435508869077

namespace A371098

/-- `(2*n+1)/A351250(2*n+1)` -/
def P10661201435508869077.Spec : Prop :=
  ∀ n, P10661201435508869077.a n = (A371098 n : ℚ)

end A371098

/-! ## A371098.P2675410717908232233

`A276086(A351254(2*n+1))`
-/

namespace A371098.P2675410717908232233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 (A351254 (2 * n + 1)).toNat

end

end A371098.P2675410717908232233

namespace A371098

/-- `A276086(A351254(2*n+1))` -/
def P2675410717908232233.Spec : Prop :=
  ∀ n, P2675410717908232233.a n = A371098 n

end A371098

/-! ## A371098.P901902492179883026

`filter[A324646(n+1), A035263(#)]`
-/

namespace A371098.P901902492179883026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324646 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A035263 (f1 j).toNat = 1) n)

end

end A371098.P901902492179883026

namespace A371098

/-- `filter[A324646(n+1), A035263(#)]` -/
def P901902492179883026.Spec : Prop :=
  ∀ n, P901902492179883026.a n = A371098 n

end A371098

/-! ## A371098.P16230688741412901764

`filter[A324646(n+1), A152822(#)]`
-/

namespace A371098.P16230688741412901764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324646 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A152822 (f1 j).toNat = 1) n)

end

end A371098.P16230688741412901764

namespace A371098

/-- `filter[A324646(n+1), A152822(#)]` -/
def P16230688741412901764.Spec : Prop :=
  ∀ n, P16230688741412901764.a n = A371098 n

end A371098

/-! ## A371098.P6867809097507787978

`filter[A324646(n+1), A373157(#)]`
-/

namespace A371098.P6867809097507787978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324646 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373157 (f1 j).toNat = 1) n)

end

end A371098.P6867809097507787978

namespace A371098

/-- `filter[A324646(n+1), A373157(#)]` -/
def P6867809097507787978.Spec : Prop :=
  ∀ n, P6867809097507787978.a n = A371098 n

end A371098

/-! ## A371098.P14049394710992660039

`filter[A324646(n+1), A379952(#)]`
-/

namespace A371098.P14049394710992660039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324646 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379952 (f1 j).toNat = 1) n)

end

end A371098.P14049394710992660039

namespace A371098

/-- `filter[A324646(n+1), A379952(#)]` -/
def P14049394710992660039.Spec : Prop :=
  ∀ n, P14049394710992660039.a n = A371098 n

end A371098

/-! ## A371098.P4006182224014402501

`A346243(2*n+1)-A346242(2*n+1)`
-/

namespace A371098.P4006182224014402501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346243 (2 * n + 1) - A346242 (2 * n + 1)

end

end A371098.P4006182224014402501

namespace A371098

/-- `A346243(2*n+1)-A346242(2*n+1)` -/
def P4006182224014402501.Spec : Prop :=
  ∀ n, P4006182224014402501.a n = A371098 n

end A371098

/-! ## A371098.P11884050457789450551

`filter[A324646(n+1), A000035(#)]`
-/

namespace A371098.P11884050457789450551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324646 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A371098.P11884050457789450551

namespace A371098

/-- `filter[A324646(n+1), A000035(#)]` -/
def P11884050457789450551.Spec : Prop :=
  ∀ n, P11884050457789450551.a n = A371098 n

end A371098

/-! ## A371098.P16837064283207700893

`filter[A324646(n+1), A104106(#)]`
-/

namespace A371098.P16837064283207700893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324646 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A104106 (f1 j).toNat = 1) n)

end

end A371098.P16837064283207700893

namespace A371098

/-- `filter[A324646(n+1), A104106(#)]` -/
def P16837064283207700893.Spec : Prop :=
  ∀ n, P16837064283207700893.a n = A371098 n

end A371098

/-! ## A371098.P9571874051371257385

`filter[A324646(n+1), A141260(#)]`
-/

namespace A371098.P9571874051371257385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324646 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A141260 (f1 j).toNat = 1) n)

end

end A371098.P9571874051371257385

namespace A371098

/-- `filter[A324646(n+1), A141260(#)]` -/
def P9571874051371257385.Spec : Prop :=
  ∀ n, P9571874051371257385.a n = A371098 n

end A371098

/-! ## A371098.P12651978143413836824

`filter[A324646(n+1), A259044(#)]`
-/

namespace A371098.P12651978143413836824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324646 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A259044 (f1 j).toNat = 1) n)

end

end A371098.P12651978143413836824

namespace A371098

/-- `filter[A324646(n+1), A259044(#)]` -/
def P12651978143413836824.Spec : Prop :=
  ∀ n, P12651978143413836824.a n = A371098 n

end A371098

/-! ## A371098.P4922766466904695038

`filter[A324646(n+1), A259599(#)]`
-/

namespace A371098.P4922766466904695038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324646 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A259599 (f1 j).toNat = 1) n)

end

end A371098.P4922766466904695038

namespace A371098

/-- `filter[A324646(n+1), A259599(#)]` -/
def P4922766466904695038.Spec : Prop :=
  ∀ n, P4922766466904695038.a n = A371098 n

end A371098

/-! ## A371098.P8013989854707321759

`filter[A324646(n+1), A260390(#)]`
-/

namespace A371098.P8013989854707321759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324646 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A260390 (f1 j).toNat = 1) n)

end

end A371098.P8013989854707321759

namespace A371098

/-- `filter[A324646(n+1), A260390(#)]` -/
def P8013989854707321759.Spec : Prop :=
  ∀ n, P8013989854707321759.a n = A371098 n

end A371098

/-! ## A371098.P3651670621189444695

`A276086(2*n+1)/A351251(2*n+1)`
-/

namespace A371098.P3651670621189444695
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276086 (2 * n + 1) : ℚ) / (A351251 (2 * n + 1) : ℚ)

end

end A371098.P3651670621189444695

namespace A371098

/-- `A276086(2*n+1)/A351251(2*n+1)` -/
def P3651670621189444695.Spec : Prop :=
  ∀ n, P3651670621189444695.a n = (A371098 n : ℚ)

end A371098

/-! ## A371098.P11903297095795786956

`A324580(2*n+1)/A328584(2*n+1)`
-/

namespace A371098.P11903297095795786956
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324580 (2 * n + 1) : ℚ) / (A328584 (2 * n + 1) : ℚ)

end

end A371098.P11903297095795786956

namespace A371098

/-- `A324580(2*n+1)/A328584(2*n+1)` -/
def P11903297095795786956.Spec : Prop :=
  ∀ n, P11903297095795786956.a n = (A371098 n : ℚ)

end A371098

/-!
# A371099: a(n) = gcd(36*n+9, A276086(36*n+9)), where A276086 is the primorial base exp-function.

The programs for A371099, the canonical program `A371099.P15014661802858807569` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371099 has offset 0).

The definition of A371099 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(36*n+9, A276086(36*n+9))` (program `A371099.P15014661802858807569`, by `A371099.P15014661802858807569.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A371099.P2326464606676642411

`A324198(36*n+9)`
-/

namespace A371099.P2326464606676642411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324198 (36 * n + 9)

end

end A371099.P2326464606676642411

namespace A371099

/-- `A324198(36*n+9)` -/
def P2326464606676642411.Spec : Prop :=
  ∀ n, P2326464606676642411.a n = A371099 n

/-- Found by the tactic `unfold_references`. -/
theorem P2326464606676642411.correct : P2326464606676642411.Spec := by
  sequence_tactic Tactics.unfold_references [A371099] [A371099.P2326464606676642411.a, A371099.P15014661802858807569.a] [A276086, A276086.P2628529171982043184.a, A324198, A324198.P3143808062619626115.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a] {features := ["zpow", "choose"]}

end A371099

/-! ## A371099.P15014661802858807569

`gcd(36*n+9, A276086(36*n+9))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A371099

/-- `gcd(36*n+9, A276086(36*n+9))` -/
def P15014661802858807569.Spec : Prop :=
  ∀ n, (P15014661802858807569.a n : ℤ) = A371099 n

theorem P15014661802858807569.correct : P15014661802858807569.Spec := by
  intro n
  simp only [A371099]

end A371099

/-! ## A371099.P10405632698051705612

`A371098(A350521(n))`
-/

namespace A371099.P10405632698051705612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371098 (A350521 n).toNat

end

end A371099.P10405632698051705612

namespace A371099

/-- `A371098(A350521(n))` -/
def P10405632698051705612.Spec : Prop :=
  ∀ n, P10405632698051705612.a n = A371099 n

end A371099

/-! ## A371099.P6467466648300158048

`A324646(A139609(n))`
-/

namespace A371099.P6467466648300158048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324646 (A139609 n).toNat

end

end A371099.P6467466648300158048

namespace A371099

/-- `A324646(A139609(n))` -/
def P6467466648300158048.Spec : Prop :=
  ∀ n, P6467466648300158048.a n = A371099 n

end A371099

