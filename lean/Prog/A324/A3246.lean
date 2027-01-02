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
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C046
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
import Seq.B002.C000
import Seq.B002.C001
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
import SequenceMachineLib.Triangle
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers
import Tactics.Generated.unfold_grind_references
import Tactics.Generated.unfold_ring
import Tactics.Generated.window7_closers_references
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A324600: a(n) = (k(n)*(k(n) + 1))/2 with k = A018252 (nonprime numbers), for n >= 1.

The programs for A324600, the canonical program `A324600.P4691746058931788140` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A324600 has offset 1).

The definition of A324600 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A324600.P4691746058931788140

`A000217(A018252(n+1))`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A324600

/-- `A000217(A018252(n+1))` -/
def P4691746058931788140.Spec : Prop :=
  ∀ n, P4691746058931788140.a n = A324600 (n + 1)

theorem P4691746058931788140.correct : P4691746058931788140.Spec := by
  intro n
  simp only [A324600, Nat.add_sub_cancel]

end A324600

/-! ## A324600.P7971200079652808587

`C(Δ[A051349(n)]+1, 2)`
-/

namespace A324600.P7971200079652808587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051349 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (n + 1) - f1 n + 1).toNat 2

end

end A324600.P7971200079652808587

namespace A324600

/-- `C(Δ[A051349(n)]+1, 2)` -/
def P7971200079652808587.Spec : Prop :=
  ∀ n, (P7971200079652808587.a n : ℤ) = A324600 (n + 1)

end A324600

/-! ## A324600.P7693824960827796749

`A161570(n+1)+∑[n]`
-/

namespace A324600.P7693824960827796749
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161570 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A324600.P7693824960827796749

namespace A324600

/-- `A161570(n+1)+∑[n]` -/
def P7693824960827796749.Spec : Prop :=
  ∀ n, P7693824960827796749.a n = A324600 (n + 1)

end A324600

/-! ## A324600.P18007394788094456631

`C(1+A018252(n+1), 2)`
-/

namespace A324600.P18007394788094456631
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + A018252 (n + 1)).toNat 2

end

end A324600.P18007394788094456631

namespace A324600

/-- `C(1+A018252(n+1), 2)` -/
def P18007394788094456631.Spec : Prop :=
  ∀ n, (P18007394788094456631.a n : ℤ) = A324600 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P18007394788094456631.correct : P18007394788094456631.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A324600] [A324600.P18007394788094456631.a, A324600.P4691746058931788140.a] [A000217, A000217.P10269402890581615239.a, A018252, A018252.P12209368398324920531.a, A141468, A141468.P3389662916050695948.f1, A141468.P3389662916050695948.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A324600

/-! ## A324600.P4330827473533592819

`C(1+A141468(2+n), 2)`
-/

namespace A324600.P4330827473533592819
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + A141468 (2 + n)).toNat 2

end

end A324600.P4330827473533592819

namespace A324600

/-- `C(1+A141468(2+n), 2)` -/
def P4330827473533592819.Spec : Prop :=
  ∀ n, (P4330827473533592819.a n : ℤ) = A324600 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P4330827473533592819.correct : P4330827473533592819.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A324600] [A324600.P4330827473533592819.a, A324600.P4691746058931788140.a] [A000217, A000217.P10269402890581615239.a, A018252, A018252.P12209368398324920531.a, A141468, A141468.P3389662916050695948.f1, A141468.P3389662916050695948.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A324600

/-! ## A324600.P12523091552260078257

`C(A073425(n)+2+n, 2)`
-/

namespace A324600.P12523091552260078257
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A073425 n + 2 + (n : ℤ)).toNat 2

end

end A324600.P12523091552260078257

namespace A324600

/-- `C(A073425(n)+2+n, 2)` -/
def P12523091552260078257.Spec : Prop :=
  ∀ n, (P12523091552260078257.a n : ℤ) = A324600 (n + 1)

end A324600

/-! ## A324600.P5108166221621734609

`C(A171504(n+1)-n, 2)`
-/

namespace A324600.P5108166221621734609
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A171504 (n + 1) - (n : ℤ)).toNat 2

end

end A324600.P5108166221621734609

namespace A324600

/-- `C(A171504(n+1)-n, 2)` -/
def P5108166221621734609.Spec : Prop :=
  ∀ n, (P5108166221621734609.a n : ℤ) = A324600 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P5108166221621734609.correct : P5108166221621734609.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A324600] [A324600.P5108166221621734609.a, A324600.P4691746058931788140.a] [A000217, A000217.P10269402890581615239.a, A018252, A018252.P12209368398324920531.a, A171504, A171504.P6118621284767366624.a, A141468, A141468.P3389662916050695948.f1, A141468.P3389662916050695948.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A324600

/-! ## A324600.P9547927525164543009

`C(∑[A054546(n+1)]+1, 2)`
-/

namespace A324600.P9547927525164543009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054546 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat 2

end

end A324600.P9547927525164543009

namespace A324600

/-- `C(∑[A054546(n+1)]+1, 2)` -/
def P9547927525164543009.Spec : Prop :=
  ∀ n, (P9547927525164543009.a n : ℤ) = A324600 (n + 1)

end A324600

/-! ## A324600.P1249492778337721020

`C(comp[A057237(n+1)]+2, 2)`
-/

namespace A324600.P1249492778337721020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057237 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2) 2

end

end A324600.P1249492778337721020

namespace A324600

/-- `C(comp[A057237(n+1)]+2, 2)` -/
def P1249492778337721020.Spec : Prop :=
  ∀ n, (P1249492778337721020.a n : ℤ) = A324600 (n + 1)

end A324600

/-! ## A324600.P4632947733270761599

`C(A222307(2*n+1)+1, 2)`
-/

namespace A324600.P4632947733270761599
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A222307 (2 * n + 1) + 1).toNat 2

end

end A324600.P4632947733270761599

namespace A324600

/-- `C(A222307(2*n+1)+1, 2)` -/
def P4632947733270761599.Spec : Prop :=
  ∀ n, (P4632947733270761599.a n : ℤ) = A324600 (n + 1)

end A324600

/-! ## A324600.P2980925699258922895

`C(comp[record[A000010(n+1)]]+2, 2)`
-/

namespace A324600.P2980925699258922895
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2) 2

end

end A324600.P2980925699258922895

namespace A324600

/-- `C(comp[record[A000010(n+1)]]+2, 2)` -/
def P2980925699258922895.Spec : Prop :=
  ∀ n, (P2980925699258922895.a n : ℤ) = A324600 (n + 1)

end A324600

/-! ## A324600.P2991557637067496420

`A000217(comp[p?[xor(1, n)]-1]+1)`
-/

namespace A324600.P2991557637067496420
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1)

end

end A324600.P2991557637067496420

namespace A324600

/-- `A000217(comp[p?[xor(1, n)]-1]+1)` -/
def P2991557637067496420.Spec : Prop :=
  ∀ n, P2991557637067496420.a n = A324600 (n + 1)

end A324600

/-! ## A324600.P7913962833967441022

`A161777(n+1)+A018252(n+1)`
-/

namespace A324600.P7913962833967441022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161777 (n + 1) + A018252 (n + 1)

end

end A324600.P7913962833967441022

namespace A324600

/-- `A161777(n+1)+A018252(n+1)` -/
def P7913962833967441022.Spec : Prop :=
  ∀ n, P7913962833967441022.a n = A324600 (n + 1)

end A324600

/-! ## A324600.P11944547988837457466

`A062312(n+1)-A161777(n+1)`
-/

namespace A324600.P11944547988837457466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062312 (n + 1) - A161777 (n + 1)

end

end A324600.P11944547988837457466

namespace A324600

/-- `A062312(n+1)-A161777(n+1)` -/
def P11944547988837457466.Spec : Prop :=
  ∀ n, P11944547988837457466.a n = A324600 (n + 1)

end A324600

/-! ## A324600.P12219872233320888086

`A051349(n+1)+A007504(A073425(n))`
-/

namespace A324600.P12219872233320888086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051349 (n + 1) + A007504 (A073425 n).toNat

end

end A324600.P12219872233320888086

namespace A324600

/-- `A051349(n+1)+A007504(A073425(n))` -/
def P12219872233320888086.Spec : Prop :=
  ∀ n, P12219872233320888086.a n = A324600 (n + 1)

end A324600

/-! ## A324600.P15169078440845246456

`A034953(n+1)+A161570(n+1)-A161624(n+1)`
-/

namespace A324600.P15169078440845246456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034953 (n + 1) + (A161570 (n + 1) - A161624 (n + 1))

end

end A324600.P15169078440845246456

namespace A324600

/-- `A034953(n+1)+A161570(n+1)-A161624(n+1)` -/
def P15169078440845246456.Spec : Prop :=
  ∀ n, P15169078440845246456.a n = A324600 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15169078440845246456.correct : P15169078440845246456.Spec := by
  sequence_tactic Tactics.unfold_references [A324600] [A324600.P15169078440845246456.a, A324600.P4691746058931788140.a] [A000217, A000217.P10269402890581615239.a, A018252, A018252.P12209368398324920531.a, A034953, A034953.P12568728140146877898.a, A161570, A161570.P5322671682470775106.a, A161624, A161624.P3059567341113547704.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A141468, A141468.P3389662916050695948.f1, A141468.P3389662916050695948.a] {features := ["choose"]}

end A324600

/-! ## A324600.P400633198774843386

`A100542(A065090(n+2))`
-/

namespace A324600.P400633198774843386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100542 (A065090 (n + 2)).toNat

end

end A324600.P400633198774843386

namespace A324600

/-- `A100542(A065090(n+2))` -/
def P400633198774843386.Spec : Prop :=
  ∀ n, P400633198774843386.a n = A324600 (n + 1)

end A324600

/-! ## A324600.P3195736681639760172

`A075303(A139270(n+1))`
-/

namespace A324600.P3195736681639760172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075303 (A139270 (n + 1)).toNat

end

end A324600.P3195736681639760172

namespace A324600

/-- `A075303(A139270(n+1))` -/
def P3195736681639760172.Spec : Prop :=
  ∀ n, P3195736681639760172.a n = A324600 (n + 1)

end A324600

/-! ## A324600.P3931864697866893073

`A001971(A176393(n+2))`
-/

namespace A324600.P3931864697866893073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001971 (A176393 (n + 2)).toNat

end

end A324600.P3931864697866893073

namespace A324600

/-- `A001971(A176393(n+2))` -/
def P3931864697866893073.Spec : Prop :=
  ∀ n, P3931864697866893073.a n = A324600 (n + 1)

end A324600

/-! ## A324600.P3970610217285953672

`A008805(A166257(n+1))`
-/

namespace A324600.P3970610217285953672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008805 (A166257 (n + 1)).toNat

end

end A324600.P3970610217285953672

namespace A324600

/-- `A008805(A166257(n+1))` -/
def P3970610217285953672.Spec : Prop :=
  ∀ n, P3970610217285953672.a n = A324600 (n + 1)

end A324600

/-!
# A324601: Unique solution x of the congruence x^2 = -1 (mod m(n)), with m(n) = A002559(n) (Markoff numbers) in the interval [1, floor(m(n)/2)], assuming the Markoff uniqueness conjecture, for n >= 3.

The programs for A324601, there is no canonical definition to state claims against.
-/

/-! ## A324601.P1862204662810661422

`A305310(A073790(n)+3)`
-/

namespace A324601.P1862204662810661422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305310 (A073790 n + 3).toNat

end

end A324601.P1862204662810661422

/-!
# A324602: Irregular triangle read by rows: T(n, k) gives the coefficients of the Girard-Waring formula for the sum of n-th power of four indeterminates in terms of their elementary symmetric functions (reverse Abramowitz-Stegun order of partitions).

The programs for A324602, there is no canonical definition to state claims against.
-/

/-! ## A324602.P9321355154699132712

`A307449(lt[A326541(n), A292257(n+1)])`
-/

namespace A324602.P9321355154699132712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326541 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292257 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307449 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A324602.P9321355154699132712

/-! ## A324602.P16575755686750088195

`A307449(n+1)%A035116(A256801(n+1))`
-/

namespace A324602.P16575755686750088195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A307449 (n + 1)) (A035116 (A256801 (n + 1)).toNat)

end

end A324602.P16575755686750088195

/-! ## A324602.P17652975601618236187

`A307449(A043320(n+1))`
-/

namespace A324602.P17652975601618236187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307449 (A043320 (n + 1)).toNat

end

end A324602.P17652975601618236187

/-! ## A324602.P13278259152933781183

`A307449(A077168(n))`
-/

namespace A324602.P13278259152933781183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307449 (A077168 n).toNat

end

end A324602.P13278259152933781183

/-!
# A324603: Number of non-intersecting loops starting at (0,0) on the n X n torus consisting of steps up and to the right.

The programs for A324603, there is no canonical definition to state claims against.
-/

/-! ## A324603.P9276563021282254249

`A324604(∑[1+n])`
-/

namespace A324603.P9276563021282254249
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324604 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A324603.P9276563021282254249

/-! ## A324603.P15865600170494742289

`record[A324604(comp[∑[n-1]])]`
-/

namespace A324603.P15865600170494742289
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324604 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A324603.P15865600170494742289

/-! ## A324603.P417601240204580658

`record[2-Δ[A324604(n+1)]]`
-/

namespace A324603.P417601240204580658
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324604 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A324603.P417601240204580658

/-! ## A324603.P2030715046288043072

`record[A324604(n+1)/A022185(n)]`
-/

namespace A324603.P2030715046288043072
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324604 (n + 1) : ℚ) / (A022185 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A324603.P2030715046288043072

/-!
# A324604: Triangle read by rows: T(n,k) is the number of non-intersecting loops starting at (0,0) on the n X k torus consisting of steps up and to the right, 1 <= k <= n.

The programs for A324604, there is no canonical definition to state claims against.
-/

/-! ## A324604.P16992411542353578755

`A002024(3^A076110(n+1))`
-/

namespace A324604.P16992411542353578755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A076110 (n + 1) : ℤ))).toNat

end

end A324604.P16992411542353578755

/-! ## A324604.P7820289008308600827

`A107436(3^A076110(n+1))`
-/

namespace A324604.P7820289008308600827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107436 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A076110 (n + 1) : ℤ))).toNat

end

end A324604.P7820289008308600827

/-! ## A324604.P16173043961522124489

`A123578(3^A076110(n+1))`
-/

namespace A324604.P16173043961522124489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123578 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A076110 (n + 1) : ℤ))).toNat

end

end A324604.P16173043961522124489

/-!
# A324606: The x-coordinates of squares visited by knight moves on a spirally numbered board and moving to the lowest available unvisited square at each step.

The programs for A324606, there is no canonical definition to state claims against.
-/

/-! ## A324606.P9568200704053469677

`A174344(A316667(n+1))`
-/

namespace A324606.P9568200704053469677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174344 (A316667 (n + 1)).toNat

end

end A324606.P9568200704053469677

/-! ## A324606.P17176993387060139499

`A174344(A316328(n)+1)`
-/

namespace A324606.P17176993387060139499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174344 (A316328 n + 1).toNat

end

end A324606.P17176993387060139499

/-! ## A324606.P15045286118211203577

`A296030(2*A316328(n)+1)`
-/

namespace A324606.P15045286118211203577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296030 (2 * A316328 n + 1).toNat

end

end A324606.P15045286118211203577

/-! ## A324606.P12446125801613385540

`A174344(A317620(n+1))/2`
-/

namespace A324606.P12446125801613385540
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A174344 (A317620 (n + 1)).toNat : ℚ) / 2

end

end A324606.P12446125801613385540

/-!
# A324607: The y-coordinates of squares visited by knight moves on a spirally numbered board and moving to the lowest available unvisited square at each step.

The programs for A324607, there is no canonical definition to state claims against.
-/

/-! ## A324607.P1692333084939824874

`A274923(A316667(n+1))`
-/

namespace A324607.P1692333084939824874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274923 (A316667 (n + 1)).toNat

end

end A324607.P1692333084939824874

/-! ## A324607.P2752122630236525931

`A274923(A316328(n)+1)`
-/

namespace A324607.P2752122630236525931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274923 (A316328 n + 1).toNat

end

end A324607.P2752122630236525931

/-! ## A324607.P10934029631333866668

`A296030(2*(A316328(n)+1))`
-/

namespace A324607.P10934029631333866668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296030 (2 * (A316328 n + 1)).toNat

end

end A324607.P10934029631333866668

/-! ## A324607.P16836295024972955063

`A274923(A317620(n+1))/2`
-/

namespace A324607.P16836295024972955063
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A274923 (A317620 (n + 1)).toNat : ℚ) / 2

end

end A324607.P16836295024972955063

/-!
# A324609: E.g.f. C(x,y) = cos(y) / sqrt(1 - sin(x)^2 - sin(y)^2).

The programs for A324609, there is no canonical definition to state claims against.
-/

/-! ## A324609.P307438419112347109

`A324611(∑[char[∑[n]]]²-n-1)`
-/

namespace A324609.P307438419112347109
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324611 ((((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - (n : ℤ) - 1).toNat

end

end A324609.P307438419112347109

/-!
# A324610: E.g.f. S(x,y) = sin(x) / sqrt(1 - sin(x)^2 - sin(y)^2).

The programs for A324610, there is no canonical definition to state claims against.
-/

/-! ## A324610.P15006432297060392600

`A324612(A061579(n))`
-/

namespace A324610.P15006432297060392600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324612 (A061579 n).toNat

end

end A324610.P15006432297060392600

/-!
# A324611: E.g.f. C(y,x) = cos(x) / sqrt(1 - sin(x)^2 - sin(y)^2).

The programs for A324611, there is no canonical definition to state claims against.
-/

/-! ## A324611.P7136265349025792666

`A324609(A061579(n))`
-/

namespace A324611.P7136265349025792666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324609 (A061579 n).toNat

end

end A324611.P7136265349025792666

/-!
# A324612: E.g.f. S(y,x) = sin(y) / sqrt(1 - sin(x)^2 - sin(y)^2).

The programs for A324612, there is no canonical definition to state claims against.
-/

/-! ## A324612.P18121114443259410090

`A324610(row(n)*(row(n)+3)/2-col(n))`
-/

namespace A324612.P18121114443259410090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324610 (SequenceMachineLib.roundAway ((SequenceMachineLib.triRow n * (SequenceMachineLib.triRow n + 3) : ℚ) / 2 - (SequenceMachineLib.triCol n : ℚ))).toNat

end

end A324612.P18121114443259410090

/-!
# A324615: G.f. A(x) satisfies: 1 = Sum_{n>=0} x^n / A(x)^(n+1) * Product_{k=1..n} (1 + k*x).

The programs for A324615, there is no canonical definition to state claims against.
-/

/-! ## A324615.P6237074325749847606

`ceil(A319629(n+1)/4)`
-/

namespace A324615.P6237074325749847606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A319629 (n + 1) : ℚ) / 4⌉

end

end A324615.P6237074325749847606

/-! ## A324615.P9158250124215104432

`A197432(A048736(n))`
-/

namespace A324615.P9158250124215104432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197432 (A048736 n).toNat

end

end A324615.P9158250124215104432

/-! ## A324615.P15604841726743126764

`A347707(Δ[A000055(n)])`
-/

namespace A324615.P15604841726743126764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000055 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347707 (f1 (n + 1) - f1 n).toNat

end

end A324615.P15604841726743126764

/-! ## A324615.P14456241727213433167

`A110029(A080498(n+1))`
-/

namespace A324615.P14456241727213433167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110029 (A080498 (n + 1)).toNat

end

end A324615.P14456241727213433167

/-! ## A324615.P8856449028975587015

`A050761(A327734(n+2))`
-/

namespace A324615.P8856449028975587015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050761 (A327734 (n + 2)).toNat

end

end A324615.P8856449028975587015

/-!
# A324618: G.f. A(x) = Sum_{n>=0} x^n*(A(x)^n - 1)^n/(1 - x*A(x)^n)^(n+1).

The programs for A324618, there is no canonical definition to state claims against.
-/

/-! ## A324618.P15842231742075537555

`A107037(A049774(n))`
-/

namespace A324618.P15842231742075537555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107037 (A049774 n).toNat

end

end A324618.P15842231742075537555

/-! ## A324618.P3810730133046691164

`∑[A242062(∑[A053418(n)])]`
-/

namespace A324618.P3810730133046691164
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053418 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242062 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A324618.P3810730133046691164

/-! ## A324618.P15693141977262575020

`A108954(or(2*n, A155857(n)))`
-/

namespace A324618.P15693141977262575020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108954 (Int.lor (2 * n : ℤ) (A155857 n)).toNat

end

end A324618.P15693141977262575020

/-!
# A324619: G.f. A(x) = Sum_{n>=0} x^n*(A(x)^n + i)^n/(1 + i*x*A(x)^n)^(n+1), where i^2 = -1.

The programs for A324619, there is no canonical definition to state claims against.
-/

/-! ## A324619.P13184986137690096943

`A208529(n+2)-A000120(A032315(n+1))`
-/

namespace A324619.P13184986137690096943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208529 (n + 2) - A000120 (A032315 (n + 1)).toNat

end

end A324619.P13184986137690096943

/-! ## A324619.P4059062210383435109

`A318757(2*n²)+A028242(A248869(2*n))`
-/

namespace A324619.P4059062210383435109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318757 (2 * n ^ 2) + A028242 (A248869 (2 * n)).toNat

end

end A324619.P4059062210383435109

/-! ## A324619.P16415576561745057604

`A028242(A248869(2*n))+A095341(n+1)/(n+1)`
-/

namespace A324619.P16415576561745057604
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028242 (A248869 (2 * n)).toNat : ℚ) + (A095341 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A324619.P16415576561745057604

/-!
# A324620: G.f. A(x) = Sum_{n>=0} x^n*(A(x)^n + sqrt(2))^n/(1 + sqrt(2)*x*A(x)^n)^(n+1).

The programs for A324620, there is no canonical definition to state claims against.
-/

/-! ## A324620.P14438916173574288257

`A070868(A010055(n+1)+n!)`
-/

namespace A324620.P14438916173574288257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070868 (A010055 (n + 1) + (Nat.factorial n : ℤ)).toNat

end

end A324620.P14438916173574288257

/-!
# A324621: Number of permutations p of [1+n] such that n is the maximum of the number of elements in any integer interval [p(i)..i+(1+n)*[i<p(i)]].

The programs for A324621, there is no canonical definition to state claims against.
-/

/-! ## A324621.P13166792487954707260

`A000166(n+1)-A335700(n+1)`
-/

namespace A324621.P13166792487954707260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000166 (n + 1) - A335700 (n + 1)

end

end A324621.P13166792487954707260

/-! ## A324621.P166453209929857175

`A324564(eq[1, col(n)])`
-/

namespace A324621.P166453209929857175
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324564 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A324621.P166453209929857175

/-! ## A324621.P2790515783785610639

`A324563(∑[n+2]-1)`
-/

namespace A324621.P2790515783785610639
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324563 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A324621.P2790515783785610639

/-!
# A324622: Number of permutations p of [2+n] such that n is the maximum of the number of elements in any integer interval [p(i)..i+(2+n)*[i<p(i)]].

The programs for A324622, there is no canonical definition to state claims against.
-/

/-! ## A324622.P14237928663464808705

`A000179(n+2)-A000183(n+2)`
-/

namespace A324622.P14237928663464808705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000179 (n + 2) - A000183 (n + 2)

end

end A324622.P14237928663464808705

/-! ## A324622.P10955419070948314978

`Δ[A000271(n+1)]-A000183(n+2)`
-/

namespace A324622.P10955419070948314978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000271 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A000183 (n + 2)

end

end A324622.P10955419070948314978

/-! ## A324622.P16239268163327748623

`A094314(A253145(n+1))-A000183(n+2)`
-/

namespace A324622.P16239268163327748623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094314 (A253145 (n + 1)).toNat - A000183 (n + 2)

end

end A324622.P16239268163327748623

/-! ## A324622.P1949720250327361731

`A058087(A000096(n+2))-A000183(n+2)`
-/

namespace A324622.P1949720250327361731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058087 (A000096 (n + 2)).toNat - A000183 (n + 2)

end

end A324622.P1949720250327361731

/-! ## A324622.P16187714438554270139

`A094314(A000217(n+2))-A000183(n+2)`
-/

namespace A324622.P16187714438554270139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094314 (A000217 (n + 2)).toNat - A000183 (n + 2)

end

end A324622.P16187714438554270139

/-!
# A324623: Number of permutations p of [3+n] such that n is the maximum of the number of elements in any integer interval [p(i)..i+(3+n)*[i<p(i)]].

The programs for A324623, there is no canonical definition to state claims against.
-/

/-! ## A324623.P13212200036729068207

`A324563(∑[n+3]+n+3)`
-/

namespace A324623.P13212200036729068207
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324563 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A324623.P13212200036729068207

/-! ## A324623.P7201270467610972363

`A324564(A167614(n+2))`
-/

namespace A324623.P7201270467610972363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324564 (A167614 (n + 2)).toNat

end

end A324623.P7201270467610972363

/-!
# A324624: Number of permutations p of [4+n] such that n is the maximum of the number of elements in any integer interval [p(i)..i+(4+n)*[i<p(i)]].

The programs for A324624, there is no canonical definition to state claims against.
-/

/-! ## A324624.P16909705141769991649

`A004307(n+4)-A189389(n+4)`
-/

namespace A324624.P16909705141769991649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004307 (n + 4) - A189389 (n + 4)

end

end A324624.P16909705141769991649

/-! ## A324624.P13873056734040916044

`A324563(A052905(n+2))`
-/

namespace A324624.P13873056734040916044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324563 (A052905 (n + 2)).toNat

end

end A324624.P13873056734040916044

/-! ## A324624.P16241152865582064602

`A324564(eq[3, A141169(n)])`
-/

namespace A324624.P16241152865582064602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141169 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324564 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A324624.P16241152865582064602

/-!
# A324625: Number of permutations p of [5+n] such that n is the maximum of the number of elements in any integer interval [p(i)..i+(5+n)*[i<p(i)]].

The programs for A324625, there is no canonical definition to state claims against.
-/

/-! ## A324625.P5487521338788695529

`A189389(n+5)-A184965(n+5)`
-/

namespace A324625.P5487521338788695529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189389 (n + 5) - A184965 (n + 5)

end

end A324625.P5487521338788695529

/-! ## A324625.P14445309612790052855

`A324563(∑[n+6]+9)`
-/

namespace A324625.P14445309612790052855
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324563 (∑ j ∈ Finset.range (n + 1), f1 j + 9)

end

end A324625.P14445309612790052855

/-! ## A324625.P7748811947796904681

`A324564(eq[5, A002262(n)])`
-/

namespace A324625.P7748811947796904681
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324564 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A324625.P7748811947796904681

/-!
# A324626: Number of permutations p of [6+n] such that n is the maximum of the number of elements in any integer interval [p(i)..i+(6+n)*[i<p(i)]].

The programs for A324626, there is no canonical definition to state claims against.
-/

/-! ## A324626.P6415066372418425506

`A324564(eq[6, A002262(n)])`
-/

namespace A324626.P6415066372418425506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324564 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A324626.P6415066372418425506

/-! ## A324626.P16703966558834714354

`A324563(eq[6, A025581(n)])`
-/

namespace A324626.P16703966558834714354
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324563 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A324626.P16703966558834714354

/-!
# A324627: Number of permutations p of [7+n] such that n is the maximum of the number of elements in any integer interval [p(i)..i+(7+n)*[i<p(i)]].

The programs for A324627, there is no canonical definition to state claims against.
-/

/-! ## A324627.P10823778275210788971

`A324563(A155212(n+4))`
-/

namespace A324627.P10823778275210788971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324563 (A155212 (n + 4)).toNat

end

end A324627.P10823778275210788971

/-! ## A324627.P9251537364648395529

`A324564(eq[7, A002262(n)])`
-/

namespace A324627.P9251537364648395529
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324564 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A324627.P9251537364648395529

/-!
# A324628: Number of permutations p of [8+n] such that n is the maximum of the number of elements in any integer interval [p(i)..i+(8+n)*[i<p(i)]].

The programs for A324628, there is no canonical definition to state claims against.
-/

/-! ## A324628.P7642523848769890220

`A324564(eq[8, A002262(n)])`
-/

namespace A324628.P7642523848769890220
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324564 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A324628.P7642523848769890220

/-! ## A324628.P5527025448387701092

`A324563(eq[8, A025581(n)])`
-/

namespace A324628.P5527025448387701092
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324563 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A324628.P5527025448387701092

/-!
# A324629: Number of permutations p of [9+n] such that n is the maximum of the number of elements in any integer interval [p(i)..i+(9+n)*[i<p(i)]].

The programs for A324629, there is no canonical definition to state claims against.
-/

/-! ## A324629.P10689040077757430930

`A324563(eq[8, A116598(n)])`
-/

namespace A324629.P10689040077757430930
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116598 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324563 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A324629.P10689040077757430930

/-! ## A324629.P3853237765850265628

`A324564(eq[9, A002262(n)])`
-/

namespace A324629.P3853237765850265628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324564 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A324629.P3853237765850265628

/-!
# A324630: Number of permutations p of [10+n] such that n is the maximum of the number of elements in any integer interval [p(i)..i+(10+n)*[i<p(i)]].

The programs for A324630, there is no canonical definition to state claims against.
-/

/-! ## A324630.P5838167581051285977

`A324564(eq[10, A002262(n)])`
-/

namespace A324630.P5838167581051285977
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324564 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A324630.P5838167581051285977

/-! ## A324630.P9785756432924511571

`A324563(eq[10, A025581(n)])`
-/

namespace A324630.P9785756432924511571
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324563 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A324630.P9785756432924511571

/-!
# A324631: Number of permutations p of [n] such that four is the maximum of the number of elements in any integer interval [p(i)..i+n*[i<p(i)]].

The programs for A324631, the canonical program `A324631.P476453411250371200` is in `Seq.B000.C046`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A324631 has offset 4).

The definition of A324631 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A324631.P476453411250371200

`ogf((15+x-17x^2-23x^3-10x^4)/(1-2x-x^2+x^3+2x^4+x^5))`

The canonical program, it is in `Seq.B000.C046`.
-/

namespace A324631

/-- `ogf((15+x-17x^2-23x^3-10x^4)/(1-2x-x^2+x^3+2x^4+x^5))` -/
def P476453411250371200.Spec : Prop :=
  ∀ n, P476453411250371200.a n = A324631 (n + 4)

theorem P476453411250371200.correct : P476453411250371200.Spec := by
  intro n
  simp only [A324631, Nat.add_sub_cancel]

end A324631

/-! ## A324631.P5598610693582606053

`A004306(n+4)-A000211(n+4)`
-/

namespace A324631.P5598610693582606053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004306 (n + 4) - A000211 (n + 4)

end

end A324631.P5598610693582606053

namespace A324631

/-- `A004306(n+4)-A000211(n+4)` -/
def P5598610693582606053.Spec : Prop :=
  ∀ n, P5598610693582606053.a n = A324631 (n + 4)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5598610693582606053.correct : P5598610693582606053.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A324631] [A324631.P5598610693582606053.a, A324631.P476453411250371200.a] [A000211, A000211.P1894842817277107205.a, A004306, A004306.P13145349110925903010.a]

end A324631

/-! ## A324631.P16020048618488710876

`A000803(n+6)-A000211(n+4)`
-/

namespace A324631.P16020048618488710876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000803 (n + 6) - A000211 (n + 4)

end

end A324631.P16020048618488710876

namespace A324631

/-- `A000803(n+6)-A000211(n+4)` -/
def P16020048618488710876.Spec : Prop :=
  ∀ n, P16020048618488710876.a n = A324631 (n + 4)

/-- Found by the tactic `window7_closers_references`. -/
theorem P16020048618488710876.correct : P16020048618488710876.Spec := by
  sequence_tactic Tactics.window7_closers_references [A324631] [A324631.P16020048618488710876.a, A324631.P476453411250371200.a] [A000211, A000211.P1894842817277107205.a, A000803, A000803.P10674870317702186638.a]

end A324631

/-! ## A324631.P15889780765473356896

`A001644(n+1)+A001644(n+5)-A000204(n+4)`
-/

namespace A324631.P15889780765473356896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001644 (n + 1) + (A001644 (n + 5) - A000204 (n + 4))

end

end A324631.P15889780765473356896

namespace A324631

/-- `A001644(n+1)+A001644(n+5)-A000204(n+4)` -/
def P15889780765473356896.Spec : Prop :=
  ∀ n, P15889780765473356896.a n = A324631 (n + 4)

end A324631

/-! ## A324631.P10492481048496888645

`A324564(A052905(n+2))`
-/

namespace A324631.P10492481048496888645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324564 (A052905 (n + 2)).toNat

end

end A324631.P10492481048496888645

namespace A324631

/-- `A324564(A052905(n+2))` -/
def P10492481048496888645.Spec : Prop :=
  ∀ n, P10492481048496888645.a n = A324631 (n + 4)

end A324631

/-!
# A324632: Number of permutations p of [n] such that five is the maximum of the number of elements in any integer interval [p(i)..i+n*[i<p(i)]].

The programs for A324632, the canonical program `A324632.P2269544596294507983` is in `Seq.B000.C046`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A324632 has offset 5).

The definition of A324632 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A324632.P2269544596294507983

`ogf((76-43x-196x^2-261x^3-128x^4+445x^5+807x^6+765x^7+397x^8-14x^9-167x^10-136x^11-41x^12)/(1-3x-x^2+3x^3+6x^4+8x^5-4x^6-14x^7-16x^8-10x^9-x^10+3x^11+3x^12+x^13))`

The canonical program, it is in `Seq.B000.C046`.
-/

namespace A324632

/-- `ogf((76-43x-196x^2-261x^3-128x^4+445x^5+807x^6+765x^7+397x^8-14x^9-167x^10-136x^11-41x^12)/(1-3x-x^2+3x^3+6x^4+8x^5-4x^6-14x^7-16x^8-10x^9-x^10+3x^11+3x^12+x^13))` -/
def P2269544596294507983.Spec : Prop :=
  ∀ n, P2269544596294507983.a n = A324632 (n + 5)

theorem P2269544596294507983.correct : P2269544596294507983.Spec := by
  intro n
  simp only [A324632, Nat.add_sub_cancel]

end A324632

/-! ## A324632.P11605738518403815654

`A000804(n+5)-A004306(n+5)`
-/

namespace A324632.P11605738518403815654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000804 (n + 5) - A004306 (n + 5)

end

end A324632.P11605738518403815654

namespace A324632

/-- `A000804(n+5)-A004306(n+5)` -/
def P11605738518403815654.Spec : Prop :=
  ∀ n, P11605738518403815654.a n = A324632 (n + 5)

end A324632

/-! ## A324632.P17466601621216028891

`A000804(n+5)-A000803(n+7)`
-/

namespace A324632.P17466601621216028891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000804 (n + 5) - A000803 (n + 7)

end

end A324632.P17466601621216028891

namespace A324632

/-- `A000804(n+5)-A000803(n+7)` -/
def P17466601621216028891.Spec : Prop :=
  ∀ n, P17466601621216028891.a n = A324632 (n + 5)

end A324632

/-! ## A324632.P11688364921390315668

`A324564(A055999(n+3))`
-/

namespace A324632.P11688364921390315668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324564 (A055999 (n + 3)).toNat

end

end A324632.P11688364921390315668

namespace A324632

/-- `A324564(A055999(n+3))` -/
def P11688364921390315668.Spec : Prop :=
  ∀ n, P11688364921390315668.a n = A324632 (n + 5)

end A324632

/-! ## A324632.P9263290556271760026

`A324563(eq[5, A002262(n)])`
-/

namespace A324632.P9263290556271760026
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324563 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A324632.P9263290556271760026

namespace A324632

/-- `A324563(eq[5, A002262(n)])` -/
def P9263290556271760026.Spec : Prop :=
  ∀ n, P9263290556271760026.a n = A324632 (n + 5)

end A324632

/-!
# A324633: Number of permutations p of [n] such that six is the maximum of the number of elements in any integer interval [p(i)..i+n*[i<p(i)]].

The programs for A324633, there is no canonical definition to state claims against.
-/

/-! ## A324633.P10066025787501694898

`A324563(eq[6, A002262(n)])`
-/

namespace A324633.P10066025787501694898
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324563 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A324633.P10066025787501694898

/-!
# A324634: Number of permutations p of [n] such that seven is the maximum of the number of elements in any integer interval [p(i)..i+n*[i<p(i)]].

The programs for A324634, there is no canonical definition to state claims against.
-/

/-! ## A324634.P10993181779386957176

`A324563(eq[7, A002262(n)])`
-/

namespace A324634.P10993181779386957176
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324563 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A324634.P10993181779386957176

/-! ## A324634.P3288125916821668743

`A324564(eq[7, A025581(n)])`
-/

namespace A324634.P3288125916821668743
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324564 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A324634.P3288125916821668743

/-!
# A324635: Number of permutations p of [n] such that eight is the maximum of the number of elements in any integer interval [p(i)..i+n*[i<p(i)]].

The programs for A324635, there is no canonical definition to state claims against.
-/

/-! ## A324635.P12018915249693471948

`A324563(eq[8, A002262(n)])`
-/

namespace A324635.P12018915249693471948
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324563 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A324635.P12018915249693471948

/-! ## A324635.P5254110397450485974

`A324564(eq[8, A025581(n)])`
-/

namespace A324635.P5254110397450485974
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324564 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A324635.P5254110397450485974

/-!
# A324636: Number of permutations p of [n] such that nine is the maximum of the number of elements in any integer interval [p(i)..i+n*[i<p(i)]].

The programs for A324636, there is no canonical definition to state claims against.
-/

/-! ## A324636.P12375918634234883734

`A324564(A056000(n+6))`
-/

namespace A324636.P12375918634234883734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324564 (A056000 (n + 6)).toNat

end

end A324636.P12375918634234883734

/-! ## A324636.P8906239662045391179

`A324563(eq[9, A002262(n)])`
-/

namespace A324636.P8906239662045391179
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324563 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A324636.P8906239662045391179

/-!
# A324637: Number of permutations p of [n] such that ten is the maximum of the number of elements in any integer interval [p(i)..i+n*[i<p(i)]].

The programs for A324637, there is no canonical definition to state claims against.
-/

/-! ## A324637.P14834079875096420025

`A324563(eq[10, A002262(n)])`
-/

namespace A324637.P14834079875096420025
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324563 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A324637.P14834079875096420025

/-! ## A324637.P8461517719839010217

`A324564(eq[10, A025581(n)])`
-/

namespace A324637.P8461517719839010217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324564 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A324637.P8461517719839010217

/-!
# A324638: Number of permutations p of [2n] such that n is the maximum of 0 and the number of elements in any integer interval [p(i)..i+2n*[i<p(i)]].

The programs for A324638, there is no canonical definition to state claims against.
-/

/-! ## A324638.P12220257863447663165

`A324563(∑[4*n])`
-/

namespace A324638.P12220257863447663165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324563 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A324638.P12220257863447663165

/-! ## A324638.P10875594904028692205

`A324564(∑[4*n])`
-/

namespace A324638.P10875594904028692205
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324564 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A324638.P10875594904028692205

/-!
# A324639: Numbers k such that bitand(2k,sigma(k)) = 2*bitand(k,sigma(k)-k), where bitand is bitwise-AND, A004198.

The programs for A324639, the canonical program `A324639.P17877870540520381496` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A324639 has offset 1).

The definition of A324639 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 872 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A324639.P17877870540520381496

`eq[(A318466(n+1)-A318467(n+1))/2, A318458(n+1)]+1`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A324639

/-- `eq[(A318466(n+1)-A318467(n+1))/2, A318458(n+1)]+1` -/
def P17877870540520381496.Spec : Prop :=
  ∀ n, (P17877870540520381496.a n : ℤ) = A324639 (n + 1)

theorem P17877870540520381496.correct : P17877870540520381496.Spec := by
  intro n
  simp only [A324639, Nat.add_sub_cancel]

end A324639

/-! ## A324639.P11714803893178368850

`eq[A318458(n+1), A324659(n+1)]+1`
-/

namespace A324639.P11714803893178368850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318458 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324659 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A324639.P11714803893178368850

namespace A324639

/-- `eq[A318458(n+1), A324659(n+1)]+1` -/
def P11714803893178368850.Spec : Prop :=
  ∀ n, (P11714803893178368850.a n : ℤ) = A324639 (n + 1)

end A324639

/-! ## A324639.P14093348877226993139

`eq[A324648(n+1), A324658(n+1)]+1`
-/

namespace A324639.P14093348877226993139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324648 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324658 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A324639.P14093348877226993139

namespace A324639

/-- `eq[A324648(n+1), A324658(n+1)]+1` -/
def P14093348877226993139.Spec : Prop :=
  ∀ n, (P14093348877226993139.a n : ℤ) = A324639 (n + 1)

end A324639

/-! ## A324639.P8075282939659800070

`eq[A001221(A270339(n+1)), A333939(n)]`
-/

namespace A324639.P8075282939659800070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A270339 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333939 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A324639.P8075282939659800070

namespace A324639

/-- `eq[A001221(A270339(n+1)), A333939(n)]` -/
def P8075282939659800070.Spec : Prop :=
  ∀ n, (P8075282939659800070.a n : ℤ) = A324639 (n + 1)

end A324639

/-! ## A324639.P15553995884629350017

`lt[A121400(A210971(n+1)), A211006(n+1)]`
-/

namespace A324639.P15553995884629350017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121400 (A210971 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211006 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A324639.P15553995884629350017

namespace A324639

/-- `lt[A121400(A210971(n+1)), A211006(n+1)]` -/
def P15553995884629350017.Spec : Prop :=
  ∀ n, (P15553995884629350017.a n : ℤ) = A324639 (n + 1)

end A324639

/-!
# A324640: Dirichlet inverse of the Doudna sequence, A005940.

The programs for A324640, there is no canonical definition to state claims against.
-/

/-! ## A324640.P12251038867036080326

`A324641(n+1)-A005940(n+1)`
-/

namespace A324640.P12251038867036080326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324641 (n + 1) - A005940 (n + 1)

end

end A324640.P12251038867036080326

/-! ## A324640.P15821153730396285547

`A324641(n+1)-(A364499(1+n)+n+1)`
-/

namespace A324640.P15821153730396285547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324641 (n + 1) - (A364499 (1 + n) + (n + 1 : ℤ))

end

end A324640.P15821153730396285547

/-! ## A324640.P8832665233511620839

`A324641(n+1)-(A340362(n+1)+A324106(n+1))`
-/

namespace A324640.P8832665233511620839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324641 (n + 1) - (A340362 (n + 1) + A324106 (n + 1))

end

end A324640.P8832665233511620839

/-! ## A324640.P9005185633551312133

`A324641(n+1)-A243353(A006068(n))`
-/

namespace A324640.P9005185633551312133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324641 (n + 1) - A243353 (A006068 n).toNat

end

end A324640.P9005185633551312133

/-! ## A324640.P18124822676571627633

`A324641(n+1)-A279338(A279344(n))`
-/

namespace A324640.P18124822676571627633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324641 (n + 1) - A279338 (A279344 n).toNat

end

end A324640.P18124822676571627633

/-! ## A324640.P11436800160241266031

`A324641(n+1)-A253565(A030109(2*n+1))`
-/

namespace A324640.P11436800160241266031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324641 (n + 1) - A253565 (A030109 (2 * n + 1)).toNat

end

end A324640.P11436800160241266031

/-! ## A324640.P15147557936978439217

`A324641(n+1)-A292602(4*n+3)`
-/

namespace A324640.P15147557936978439217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324641 (n + 1) - A292602 (4 * n + 3)

end

end A324640.P15147557936978439217

/-! ## A324640.P17341203791400221427

`A324641(n+1)-A250246(A252753(n))`
-/

namespace A324640.P17341203791400221427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324641 (n + 1) - A250246 (A252753 n).toNat

end

end A324640.P17341203791400221427

/-! ## A324640.P3034818987177015977

`A324641(n+1)-A302026(A269387(n))`
-/

namespace A324640.P3034818987177015977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324641 (n + 1) - A302026 (A269387 n).toNat

end

end A324640.P3034818987177015977

/-! ## A324640.P13243495621227093514

`A324641(n+1)-A091203(A305417(n))`
-/

namespace A324640.P13243495621227093514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324641 (n + 1) - A091203 (A305417 n).toNat

end

end A324640.P13243495621227093514

/-! ## A324640.P10777167337744242898

`A324641(n+1)-A332808(A332815(n))`
-/

namespace A324640.P10777167337744242898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324641 (n + 1) - A332808 (A332815 n).toNat

end

end A324640.P10777167337744242898

/-!
# A324641: Sum of the Doudna sequence and its Dirichlet inverse: a(n) = A005940(n) + A324640(n).

The programs for A324641, there is no canonical definition to state claims against.
-/

/-! ## A324641.P8193503702710211294

`A005940(n+1)+A324640(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A324641.P8193503702710211294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (n + 1) + A324640 (n + 1)

end

end A324641.P8193503702710211294

/-! ## A324641.P13590259939331423893

`A364499(n+1)+A324640(n+1)+n+1`
-/

namespace A324641.P13590259939331423893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364499 (n + 1) + A324640 (n + 1) + (n + 1 : ℤ)

end

end A324641.P13590259939331423893

/-! ## A324641.P8971543522840861819

`A324640(n+1)+A324394(n)*A324395(n)`
-/

namespace A324641.P8971543522840861819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324640 (n + 1) + A324394 n * A324395 n

end

end A324641.P8971543522840861819

/-! ## A324641.P13948509187663666524

`A324640(n+1)+(A324055(n)+A324054(n))/2`
-/

namespace A324641.P13948509187663666524
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324640 (n + 1) : ℚ) + (A324055 n + A324054 n : ℚ) / 2

end

end A324641.P13948509187663666524

/-! ## A324641.P17600597633124949290

`A324640(n+1)+A324106(n+1)*A340365(n+1)/A340366(n+1)`
-/

namespace A324641.P17600597633124949290
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324640 (n + 1) : ℚ) + (A324106 (n + 1) * A340365 (n + 1) : ℚ) / (A340366 (n + 1) : ℚ)

end

end A324641.P17600597633124949290

/-! ## A324641.P9251371239491571862

`A324640(n+1)+A243353(A006068(n))`
-/

namespace A324641.P9251371239491571862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324640 (n + 1) + A243353 (A006068 n).toNat

end

end A324641.P9251371239491571862

/-! ## A324641.P16251034122902800574

`A324640(n+1)+A337375(n)*A337376(n)`
-/

namespace A324641.P16251034122902800574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324640 (n + 1) + A337375 n * A337376 n

end

end A324641.P16251034122902800574

/-! ## A324641.P4386690466913165660

`A324640(n+1)+A279338(A279344(n))`
-/

namespace A324641.P4386690466913165660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324640 (n + 1) + A279338 (A279344 n).toNat

end

end A324641.P4386690466913165660

/-! ## A324641.P17398833712073320969

`A324640(n+1)+A292602(4*n+3)`
-/

namespace A324641.P17398833712073320969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324640 (n + 1) + A292602 (4 * n + 3)

end

end A324641.P17398833712073320969

/-! ## A324641.P12538467266764568194

`A324640(n+1)+A250246(A252753(n))`
-/

namespace A324641.P12538467266764568194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324640 (n + 1) + A250246 (A252753 n).toNat

end

end A324641.P12538467266764568194

/-! ## A324641.P3341350127161885587

`A324640(n+1)+A302026(A269387(n))`
-/

namespace A324641.P3341350127161885587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324640 (n + 1) + A302026 (A269387 n).toNat

end

end A324641.P3341350127161885587

/-! ## A324641.P13612781414268486175

`A324640(n+1)+A091203(A305417(n))`
-/

namespace A324641.P13612781414268486175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324640 (n + 1) + A091203 (A305417 n).toNat

end

end A324641.P13612781414268486175

/-! ## A324641.P5493020077422024214

`A332808(A332815(n))+A324640(n+1)`
-/

namespace A324641.P5493020077422024214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332808 (A332815 n).toNat + A324640 (n + 1)

end

end A324641.P5493020077422024214

/-! ## A324641.P10401328119444151736

`A324640(n+1)+A246367(A227413(n+1))`
-/

namespace A324641.P10401328119444151736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324640 (n + 1) + A246367 (A227413 (n + 1)).toNat

end

end A324641.P10401328119444151736

/-! ## A324641.P5936921870734151189

`A324640(n+1)+A064216(A244154(n))`
-/

namespace A324641.P5936921870734151189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324640 (n + 1) + A064216 (A244154 n).toNat

end

end A324641.P5936921870734151189

/-! ## A324641.P2075265109312281615

`A324640(n+1)+A241916(A253565(n))`
-/

namespace A324641.P2075265109312281615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324640 (n + 1) + A241916 (A253565 n).toNat

end

end A324641.P2075265109312281615

/-! ## A324641.P13949653769320969939

`A324640(n+1)+A302024(A052330(n))`
-/

namespace A324641.P13949653769320969939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324640 (n + 1) + A302024 (A052330 n).toNat

end

end A324641.P13949653769320969939

/-!
# A324642: Number of iterations of map x -> x + A002110(A235224(x)) required to reach a composite when starting from x = n. Here A002110(A235224(x)) gives the least primorial number > x.

The programs for A324642, there is no canonical definition to state claims against.
-/

/-! ## A324642.P8860253386470553642

`A007920(A002817(n)*A080339(n+1))*A080339(n+1)`
-/

namespace A324642.P8860253386470553642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 (A002817 n * A080339 (n + 1)).toNat * A080339 (n + 1)

end

end A324642.P8860253386470553642

/-! ## A324642.P5130908548617252939

`char[A248614(n)]*A007920(A002817(n))`
-/

namespace A324642.P5130908548617252939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248614 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A007920 (A002817 n).toNat

end

end A324642.P5130908548617252939

/-! ## A324642.P4500860476958284700

`A007920(A002817(n))*A080339(n+1)`
-/

namespace A324642.P4500860476958284700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 (A002817 n).toNat * A080339 (n + 1)

end

end A324642.P4500860476958284700

/-! ## A324642.P13517281309346056101

`A007920(A002817(n))%A014963(n+7)`
-/

namespace A324642.P13517281309346056101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007920 (A002817 n).toNat) (A014963 (n + 7))

end

end A324642.P13517281309346056101

/-! ## A324642.P14898597264829054220

`C(A000010(n+1), n)*A007920(A002817(n))`
-/

namespace A324642.P14898597264829054220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (A000010 (n + 1)).toNat n : ℤ) * A007920 (A002817 n).toNat

end

end A324642.P14898597264829054220

/-!
# A324643: Numbers k such that bitand(2k,sigma(k))/2 = k = bitand(k,sigma(k)-k), where bitand is bitwise-AND, A004198.

The programs for A324643, the canonical program `A324643.P7794025302369254202` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A324643 has offset 1).

The definition of A324643 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1199 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A324643.P7794025302369254202

`∩[A324639(n+1), A324652(n+1)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A324643

/-- `∩[A324639(n+1), A324652(n+1)]` -/
def P7794025302369254202.Spec : Prop :=
  ∀ n, (P7794025302369254202.a n : ℤ) = A324643 (n + 1)

theorem P7794025302369254202.correct : P7794025302369254202.Spec := by
  intro n
  simp only [A324643, Nat.add_sub_cancel]

end A324643

/-! ## A324643.P15709554982803149006

`∩[A324639(n+1), A324649(n+1)]`
-/

namespace A324643.P15709554982803149006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324639 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324649 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A324643.P15709554982803149006

namespace A324643

/-- `∩[A324639(n+1), A324649(n+1)]` -/
def P15709554982803149006.Spec : Prop :=
  ∀ n, (P15709554982803149006.a n : ℤ) = A324643 (n + 1)

end A324643

/-! ## A324643.P8667008675667676600

`∩[A324649(n+1), A324652(n+1)]`
-/

namespace A324643.P8667008675667676600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324649 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324652 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A324643.P8667008675667676600

namespace A324643

/-- `∩[A324649(n+1), A324652(n+1)]` -/
def P8667008675667676600.Spec : Prop :=
  ∀ n, (P8667008675667676600.a n : ℤ) = A324643 (n + 1)

end A324643

/-! ## A324643.P3335246914162540983

`∩[A324652(n+1), A324639(A020705(n))]`
-/

namespace A324643.P3335246914162540983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324652 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324639 (A020705 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A324643.P3335246914162540983

namespace A324643

/-- `∩[A324652(n+1), A324639(A020705(n))]` -/
def P3335246914162540983.Spec : Prop :=
  ∀ n, (P3335246914162540983.a n : ℤ) = A324643 (n + 1)

end A324643

/-! ## A324643.P7155798759503101504

`∩[A324649(n+1), eq[n+1, A318468(n+1)-(n+1)]+1]`
-/

namespace A324643.P7155798759503101504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324649 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318468 (n + 1) - (n + 1 : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f3 j : ℤ) = f4 j) n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A324643.P7155798759503101504

namespace A324643

/-- `∩[A324649(n+1), eq[n+1, A318468(n+1)-(n+1)]+1]` -/
def P7155798759503101504.Spec : Prop :=
  ∀ n, (P7155798759503101504.a n : ℤ) = A324643 (n + 1)

end A324643

/-! ## A324643.P11120230963146546682

`∩[eq[1, A324658(n+1)+1]+1, A324649(n+1)]`
-/

namespace A324643.P11120230963146546682
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324658 (n + 1) + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324649 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A324643.P11120230963146546682

namespace A324643

/-- `∩[eq[1, A324658(n+1)+1]+1, A324649(n+1)]` -/
def P11120230963146546682.Spec : Prop :=
  ∀ n, (P11120230963146546682.a n : ℤ) = A324643 (n + 1)

end A324643

/-!
# A324644: a(n) = gcd(sigma(n), A276086(n)), where A276086 is the primorial base exp-function, and sigma gives the sum of divisors of its argument.

The programs for A324644, the canonical program `A324644.P14423492273909074289` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A324644 has offset 1).

The definition of A324644 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(A000203(n+1), A276086(n+1))` (program `A324644.P14423492273909074289`, by `A324644.P14423492273909074289.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A324644.P14423492273909074289

`gcd(A000203(n+1), A276086(n+1))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A324644

/-- `gcd(A000203(n+1), A276086(n+1))` -/
def P14423492273909074289.Spec : Prop :=
  ∀ n, (P14423492273909074289.a n : ℤ) = A324644 (n + 1)

theorem P14423492273909074289.correct : P14423492273909074289.Spec := by
  intro n
  simp only [A324644, Nat.add_sub_cancel]

end A324644

/-! ## A324644.P9653839020235090225

`A000203(n+1)/A369445(n+1)`
-/

namespace A324644.P9653839020235090225
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A369445 (n + 1) : ℚ)

end

end A324644.P9653839020235090225

namespace A324644

/-- `A000203(n+1)/A369445(n+1)` -/
def P9653839020235090225.Spec : Prop :=
  ∀ n, P9653839020235090225.a n = (A324644 (n + 1) : ℚ)

end A324644

/-! ## A324644.P4313602429129933760

`A379487(n+1)/A322361(n+1)`
-/

namespace A324644.P4313602429129933760
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A379487 (n + 1) : ℚ) / (A322361 (n + 1) : ℚ)

end

end A324644.P4313602429129933760

namespace A324644

/-- `A379487(n+1)/A322361(n+1)` -/
def P4313602429129933760.Spec : Prop :=
  ∀ n, P4313602429129933760.a n = (A324644 (n + 1) : ℚ)

end A324644

/-! ## A324644.P18025092819541581

`(A328844(n+1)+A328843(n+1))/A369446(n+1)`
-/

namespace A324644.P18025092819541581
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A328844 (n + 1) + A328843 (n + 1) : ℚ) / (A369446 (n + 1) : ℚ)

end

end A324644.P18025092819541581

namespace A324644

/-- `(A328844(n+1)+A328843(n+1))/A369446(n+1)` -/
def P18025092819541581.Spec : Prop :=
  ∀ n, P18025092819541581.a n = (A324644 (n + 1) : ℚ)

end A324644

/-! ## A324644.P3572450470494699570

`gcd(∑{d}[n+1, #], A276086(n+1))`
-/

namespace A324644.P3572450470494699570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) (A276086 (n + 1))

end

end A324644.P3572450470494699570

namespace A324644

/-- `gcd(∑{d}[n+1, #], A276086(n+1))` -/
def P3572450470494699570.Spec : Prop :=
  ∀ n, (P3572450470494699570.a n : ℤ) = A324644 (n + 1)

end A324644

/-! ## A324644.P18425544912061508661

`gcd(Δ[A160664(n)], A276086(n+1))`
-/

namespace A324644.P18425544912061508661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A276086 (n + 1))

end

end A324644.P18425544912061508661

namespace A324644

/-- `gcd(Δ[A160664(n)], A276086(n+1))` -/
def P18425544912061508661.Spec : Prop :=
  ∀ n, (P18425544912061508661.a n : ℤ) = A324644 (n + 1)

end A324644

/-! ## A324644.P10290292240019713440

`A276086(n+1)/A369446(n+1)`
-/

namespace A324644.P10290292240019713440
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276086 (n + 1) : ℚ) / (A369446 (n + 1) : ℚ)

end

end A324644.P10290292240019713440

namespace A324644

/-- `A276086(n+1)/A369446(n+1)` -/
def P10290292240019713440.Spec : Prop :=
  ∀ n, P10290292240019713440.a n = (A324644 (n + 1) : ℚ)

end A324644

/-! ## A324644.P11347403410159754723

`gcd(A143348(n+1), A276086(A000027(n+1)))`
-/

namespace A324644.P11347403410159754723
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A143348 (n + 1)) (A276086 (A000027 (n + 1)).toNat)

end

end A324644.P11347403410159754723

namespace A324644

/-- `gcd(A143348(n+1), A276086(A000027(n+1)))` -/
def P11347403410159754723.Spec : Prop :=
  ∀ n, (P11347403410159754723.a n : ℤ) = A324644 (n + 1)

end A324644

/-! ## A324644.P13555961568416080467

`gcd(A245092(A004273(n+1)), A276086(2*n+1-n))`
-/

namespace A324644.P13555961568416080467
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A245092 (A004273 (n + 1)).toNat) (A276086 (2 * n + 1 - n))

end

end A324644.P13555961568416080467

namespace A324644

/-- `gcd(A245092(A004273(n+1)), A276086(2*n+1-n))` -/
def P13555961568416080467.Spec : Prop :=
  ∀ n, (P13555961568416080467.a n : ℤ) = A324644 (n + 1)

end A324644

/-! ## A324644.P16277978252139442778

`gcd(A276086(n+1)+A245092(2*n+1), A245092(2*n+1))`
-/

namespace A324644.P16277978252139442778
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A276086 (n + 1) + A245092 (2 * n + 1)) (A245092 (2 * n + 1))

end

end A324644.P16277978252139442778

namespace A324644

/-- `gcd(A276086(n+1)+A245092(2*n+1), A245092(2*n+1))` -/
def P16277978252139442778.Spec : Prop :=
  ∀ n, (P16277978252139442778.a n : ℤ) = A324644 (n + 1)

end A324644

/-!
# A324645: a(n) = gcd(d(n), A276086(n)), where d(n) gives the number of divisors (A000005).

The programs for A324645, the canonical program `A324645.P12026082441661544444` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A324645 has offset 1).

The definition of A324645 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A324645.P12026082441661544444

`gcd(A000005(n+1), A276086(n+1))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A324645

/-- `gcd(A000005(n+1), A276086(n+1))` -/
def P12026082441661544444.Spec : Prop :=
  ∀ n, (P12026082441661544444.a n : ℤ) = A324645 (n + 1)

theorem P12026082441661544444.correct : P12026082441661544444.Spec := by
  intro n
  simp only [A324645, Nat.add_sub_cancel]

end A324645

/-! ## A324645.P4264621780674664900

`gcd(Δ[A054519(n)], A346101(n+1))`
-/

namespace A324645.P4264621780674664900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A346101 (n + 1))

end

end A324645.P4264621780674664900

namespace A324645

/-- `gcd(Δ[A054519(n)], A346101(n+1))` -/
def P4264621780674664900.Spec : Prop :=
  ∀ n, (P4264621780674664900.a n : ℤ) = A324645 (n + 1)

end A324645

/-! ## A324645.P14559339697536907108

`gcd(∑{d}[n+1, gcd(n, #)], A276086(n+1))`
-/

namespace A324645.P14559339697536907108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ d ∈ Nat.divisors (f1 n), Nat.gcd n d : ℕ) : ℤ) (A276086 (n + 1))

end

end A324645.P14559339697536907108

namespace A324645

/-- `gcd(∑{d}[n+1, gcd(n, #)], A276086(n+1))` -/
def P14559339697536907108.Spec : Prop :=
  ∀ n, (P14559339697536907108.a n : ℤ) = A324645 (n + 1)

end A324645

/-! ## A324645.P12496412728155808591

`gcd(Δ[A006218(n)], A276086(n+1))`
-/

namespace A324645.P12496412728155808591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A276086 (n + 1))

end

end A324645.P12496412728155808591

namespace A324645

/-- `gcd(Δ[A006218(n)], A276086(n+1))` -/
def P12496412728155808591.Spec : Prop :=
  ∀ n, (P12496412728155808591.a n : ℤ) = A324645 (n + 1)

end A324645

/-! ## A324645.P12193279503516039415

`gcd(∏{e}[n+1, #+1], A276086(A004526(2*(n+1))))`
-/

namespace A324645.P12193279503516039415
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ) (A276086 (A004526 (2 * (n + 1))).toNat)

end

end A324645.P12193279503516039415

namespace A324645

/-- `gcd(∏{e}[n+1, #+1], A276086(A004526(2*(n+1))))` -/
def P12193279503516039415.Spec : Prop :=
  ∀ n, (P12193279503516039415.a n : ℤ) = A324645 (n + 1)

end A324645

/-! ## A324645.P7597416283689489343

`gcd(A183063(2*(n+1)), A346101(A289234(n+1)))`
-/

namespace A324645.P7597416283689489343
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A183063 (2 * (n + 1))) (A346101 (A289234 (n + 1)).toNat)

end

end A324645.P7597416283689489343

namespace A324645

/-- `gcd(A183063(2*(n+1)), A346101(A289234(n+1)))` -/
def P7597416283689489343.Spec : Prop :=
  ∀ n, (P7597416283689489343.a n : ℤ) = A324645 (n + 1)

end A324645

/-! ## A324645.P9093837285497799383

`gcd(A179942(n+1), A328571(A032929(n+1)))`
-/

namespace A324645.P9093837285497799383
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A179942 (n + 1)) (A328571 (A032929 (n + 1)).toNat)

end

end A324645.P9093837285497799383

namespace A324645

/-- `gcd(A179942(n+1), A328571(A032929(n+1)))` -/
def P9093837285497799383.Spec : Prop :=
  ∀ n, (P9093837285497799383.a n : ℤ) = A324645 (n + 1)

end A324645

/-! ## A324645.P16574147898294325140

`gcd(A000005(n+1), A328571(A033577(n)))`
-/

namespace A324645.P16574147898294325140
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000005 (n + 1)) (A328571 (A033577 n).toNat)

end

end A324645.P16574147898294325140

namespace A324645

/-- `gcd(A000005(n+1), A328571(A033577(n)))` -/
def P16574147898294325140.Spec : Prop :=
  ∀ n, (P16574147898294325140.a n : ℤ) = A324645 (n + 1)

end A324645

/-!
# A324646: a(n) = gcd(n, A276086(n-1)).

The programs for A324646, the canonical program `A324646.P12832863063281471246` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A324646 has offset 1).

The definition of A324646 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(n+1, A276086(n))` (program `A324646.P12832863063281471246`, by `A324646.P12832863063281471246.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A324646.P12832863063281471246

`gcd(n+1, A276086(n))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A324646

/-- `gcd(n+1, A276086(n))` -/
def P12832863063281471246.Spec : Prop :=
  ∀ n, (P12832863063281471246.a n : ℤ) = A324646 (n + 1)

theorem P12832863063281471246.correct : P12832863063281471246.Spec := by
  intro n
  simp only [A324646, Nat.add_sub_cancel]

end A324646

/-! ## A324646.P13050019805461594510

`gcd(1+n, A324580(n))`
-/

namespace A324646.P13050019805461594510
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 + n : ℤ) (A324580 n)

end

end A324646.P13050019805461594510

namespace A324646

/-- `gcd(1+n, A324580(n))` -/
def P13050019805461594510.Spec : Prop :=
  ∀ n, (P13050019805461594510.a n : ℤ) = A324646 (n + 1)

end A324646

/-! ## A324646.P2691674172284972465

`gcd(xor(n, -1), A351251(n))`
-/

namespace A324646.P2691674172284972465
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Int.xor (n : ℤ) (-1)) (A351251 n)

end

end A324646.P2691674172284972465

namespace A324646

/-- `gcd(xor(n, -1), A351251(n))` -/
def P2691674172284972465.Spec : Prop :=
  ∀ n, (P2691674172284972465.a n : ℤ) = A324646 (n + 1)

end A324646

/-! ## A324646.P5777410789830321213

`gcd(A351225(n)+n, 2*(n+1))`
-/

namespace A324646.P5777410789830321213
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A351225 n + (n : ℤ)) (2 * (n + 1) : ℤ)

end

end A324646.P5777410789830321213

namespace A324646

/-- `gcd(A351225(n)+n, 2*(n+1))` -/
def P5777410789830321213.Spec : Prop :=
  ∀ n, (P5777410789830321213.a n : ℤ) = A324646 (n + 1)

end A324646

/-! ## A324646.P9891965411892813581

`gcd(A276086(n), A103517(n))`
-/

namespace A324646.P9891965411892813581
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A276086 n) (A103517 n)

end

end A324646.P9891965411892813581

namespace A324646

/-- `gcd(A276086(n), A103517(n))` -/
def P9891965411892813581.Spec : Prop :=
  ∀ n, (P9891965411892813581.a n : ℤ) = A324646 (n + 1)

end A324646

/-! ## A324646.P13764227135961648544

`gcd(A131738(n), A351251(n))`
-/

namespace A324646.P13764227135961648544
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A131738 n) (A351251 n)

end

end A324646.P13764227135961648544

namespace A324646

/-- `gcd(A131738(n), A351251(n))` -/
def P13764227135961648544.Spec : Prop :=
  ∀ n, (P13764227135961648544.a n : ℤ) = A324646 (n + 1)

end A324646

/-! ## A324646.P1725212168699663516

`gcd(A000027(n+1), A328584(n))`
-/

namespace A324646.P1725212168699663516
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000027 (n + 1)) (A328584 n)

end

end A324646.P1725212168699663516

namespace A324646

/-- `gcd(A000027(n+1), A328584(n))` -/
def P1725212168699663516.Spec : Prop :=
  ∀ n, (P1725212168699663516.a n : ℤ) = A324646 (n + 1)

end A324646

/-! ## A324646.P6755037647089175437

`gcd(2*A328584(n), A327937(n+1))`
-/

namespace A324646.P6755037647089175437
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * A328584 n) (A327937 (n + 1))

end

end A324646.P6755037647089175437

namespace A324646

/-- `gcd(2*A328584(n), A327937(n+1))` -/
def P6755037647089175437.Spec : Prop :=
  ∀ n, (P6755037647089175437.a n : ℤ) = A324646 (n + 1)

end A324646

/-! ## A324646.P7134382678471724042

`gcd(A085731(A064549(n+1)), A346101(n))`
-/

namespace A324646.P7134382678471724042
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A085731 (A064549 (n + 1)).toNat) (A346101 n)

end

end A324646.P7134382678471724042

namespace A324646

/-- `gcd(A085731(A064549(n+1)), A346101(n))` -/
def P7134382678471724042.Spec : Prop :=
  ∀ n, (P7134382678471724042.a n : ℤ) = A324646 (n + 1)

end A324646

/-!
# A324648: a(n) = n - A318458(n), where A318458(n) is bitwise-AND of n and the sum of proper divisors of n (sigma(n)-n).

The programs for A324648, the canonical program `A324648.P5203091077092456117` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A324648 has offset 1).

The definition of A324648 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A324648.P5203091077092456117

`n+1-A318458(n+1)`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A324648

/-- `n+1-A318458(n+1)` -/
def P5203091077092456117.Spec : Prop :=
  ∀ n, P5203091077092456117.a n = A324648 (n + 1)

theorem P5203091077092456117.correct : P5203091077092456117.Spec := by
  intro n
  simp only [A324648, Nat.add_sub_cancel]

end A324648

/-! ## A324648.P16456191202366086987

`and(n-∑{d}[1+n, #], n+1)`
-/

namespace A324648.P16456191202366086987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((n : ℤ) - ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ)) (n + 1 : ℤ)

end

end A324648.P16456191202366086987

namespace A324648

/-- `and(n-∑{d}[1+n, #], n+1)` -/
def P16456191202366086987.Spec : Prop :=
  ∀ n, P16456191202366086987.a n = A324648 (n + 1)

end A324648

/-! ## A324648.P8815644691782040852

`or(1+n, ∑{d}[n+1, #]-(1+n))-(∑{d}[n+1, #]-(1+n))`
-/

namespace A324648.P8815644691782040852
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (1 + n : ℤ) (((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - (1 + n : ℤ)) - (((∑ d ∈ Nat.divisors (f2 n), d : ℕ) : ℤ) - (1 + n : ℤ))

end

end A324648.P8815644691782040852

namespace A324648

/-- `or(1+n, ∑{d}[n+1, #]-(1+n))-(∑{d}[n+1, #]-(1+n))` -/
def P8815644691782040852.Spec : Prop :=
  ∀ n, P8815644691782040852.a n = A324648 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8815644691782040852.correct : P8815644691782040852.Spec := by
  sequence_tactic Tactics.unfold_references [A324648] [A324648.P8815644691782040852.f1, A324648.P8815644691782040852.f2, A324648.P8815644691782040852.a, A324648.P5203091077092456117.a] [A318458, A318458.P13171011643438111848.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A318456, A318456.P892181734394606159.a] {features := []}

end A324648

/-! ## A324648.P6956054046417121449

`1-A318458(1+n)+n`
-/

namespace A324648.P6956054046417121449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A318458 (1 + n) + (n : ℤ)

end

end A324648.P6956054046417121449

namespace A324648

/-- `1-A318458(1+n)+n` -/
def P6956054046417121449.Spec : Prop :=
  ∀ n, P6956054046417121449.a n = A324648 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P6956054046417121449.correct : P6956054046417121449.Spec := by
  sequence_tactic Tactics.unfold_ring [A324648] [A324648.P6956054046417121449.a, A324648.P5203091077092456117.a] []

end A324648

/-! ## A324648.P16968401245687835372

`and(n+1, A318457(n+1))`
-/

namespace A324648.P16968401245687835372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (A318457 (n + 1))

end

end A324648.P16968401245687835372

namespace A324648

/-- `and(n+1, A318457(n+1))` -/
def P16968401245687835372.Spec : Prop :=
  ∀ n, P16968401245687835372.a n = A324648 (n + 1)

end A324648

/-! ## A324648.P16926853036214875322

`and(n+1, n-Δ[A160664(n)])`
-/

namespace A324648.P16926853036214875322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) ((n : ℤ) - (f1 (n + 1) - f1 n))

end

end A324648.P16926853036214875322

namespace A324648

/-- `and(n+1, n-Δ[A160664(n)])` -/
def P16926853036214875322.Spec : Prop :=
  ∀ n, P16926853036214875322.a n = A324648 (n + 1)

end A324648

/-! ## A324648.P2274821223172148854

`and(n+1, n-A000203(n+1))`
-/

namespace A324648.P2274821223172148854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) ((n : ℤ) - A000203 (n + 1))

end

end A324648.P2274821223172148854

namespace A324648

/-- `and(n+1, n-A000203(n+1))` -/
def P2274821223172148854.Spec : Prop :=
  ∀ n, P2274821223172148854.a n = A324648 (n + 1)

end A324648

/-! ## A324648.P15190110709012232023

`and(n+1, -(A001065(n+1)+1))`
-/

namespace A324648.P15190110709012232023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (-(A001065 (n + 1) + 1))

end

end A324648.P15190110709012232023

namespace A324648

/-- `and(n+1, -(A001065(n+1)+1))` -/
def P15190110709012232023.Spec : Prop :=
  ∀ n, P15190110709012232023.a n = A324648 (n + 1)

end A324648

/-! ## A324648.P15080259055294999730

`and(n+1, n-(A088580(n+1)-1))`
-/

namespace A324648.P15080259055294999730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) ((n : ℤ) - (A088580 (n + 1) - 1))

end

end A324648.P15080259055294999730

namespace A324648

/-- `and(n+1, n-(A088580(n+1)-1))` -/
def P15080259055294999730.Spec : Prop :=
  ∀ n, P15080259055294999730.a n = A324648 (n + 1)

end A324648

/-! ## A324648.P8882559989723628721

`and(n+1, n-A245092(2*n+1))`
-/

namespace A324648.P8882559989723628721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) ((n : ℤ) - A245092 (2 * n + 1))

end

end A324648.P8882559989723628721

namespace A324648

/-- `and(n+1, n-A245092(2*n+1))` -/
def P8882559989723628721.Spec : Prop :=
  ∀ n, P8882559989723628721.a n = A324648 (n + 1)

end A324648

/-! ## A324648.P4260116865226405562

`A318456(n+1)-A001065(n+1)`
-/

namespace A324648.P4260116865226405562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318456 (n + 1) - A001065 (n + 1)

end

end A324648.P4260116865226405562

namespace A324648

/-- `A318456(n+1)-A001065(n+1)` -/
def P4260116865226405562.Spec : Prop :=
  ∀ n, P4260116865226405562.a n = A324648 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4260116865226405562.correct : P4260116865226405562.Spec := by
  sequence_tactic Tactics.unfold_references [A324648] [A324648.P4260116865226405562.a, A324648.P5203091077092456117.a] [A001065, A001065.P4097147489331274860.a, A318456, A318456.P892181734394606159.a, A318458, A318458.P13171011643438111848.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a] {features := []}

end A324648

/-! ## A324648.P6991943686850241739

`xor(n+1, A318458(A000027(n+1)))`
-/

namespace A324648.P6991943686850241739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A318458 (A000027 (n + 1)).toNat)

end

end A324648.P6991943686850241739

namespace A324648

/-- `xor(n+1, A318458(A000027(n+1)))` -/
def P6991943686850241739.Spec : Prop :=
  ∀ n, P6991943686850241739.a n = A324648 (n + 1)

end A324648

/-! ## A324648.P10587528318450466018

`1-A324398(A005940(n+2))+n`
-/

namespace A324648.P10587528318450466018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A324398 (A005940 (n + 2)).toNat + (n : ℤ)

end

end A324648.P10587528318450466018

namespace A324648

/-- `1-A324398(A005940(n+2))+n` -/
def P10587528318450466018.Spec : Prop :=
  ∀ n, P10587528318450466018.a n = A324648 (n + 1)

end A324648

/-! ## A324648.P6695838879022195134

`and(n+1, n-A245093(∑[n+1]))`
-/

namespace A324648.P6695838879022195134
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) ((n : ℤ) - A245093 (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A324648.P6695838879022195134

namespace A324648

/-- `and(n+1, n-A245093(∑[n+1]))` -/
def P6695838879022195134.Spec : Prop :=
  ∀ n, P6695838879022195134.a n = A324648 (n + 1)

end A324648

/-!
# A324649: Numbers k such that A318458(k) (bitwise-AND of k and sigma(k)-k) is equal to k.

The programs for A324649, the canonical program `A324649.P3122999716778518876` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A324649 has offset 1).

The definition of A324649 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 622 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A324649.P3122999716778518876

`eq[n+1, A318458(n+1)]+1`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A324649

/-- `eq[n+1, A318458(n+1)]+1` -/
def P3122999716778518876.Spec : Prop :=
  ∀ n, (P3122999716778518876.a n : ℤ) = A324649 (n + 1)

theorem P3122999716778518876.correct : P3122999716778518876.Spec := by
  intro n
  simp only [A324649, Nat.add_sub_cancel]

end A324649

/-! ## A324649.P4515414540318489070

`lt[A324648(n+1), 1]+1`
-/

namespace A324649.P4515414540318489070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324648 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A324649.P4515414540318489070

namespace A324649

/-- `lt[A324648(n+1), 1]+1` -/
def P4515414540318489070.Spec : Prop :=
  ∀ n, (P4515414540318489070.a n : ℤ) = A324649 (n + 1)

end A324649

/-! ## A324649.P7882023914586031394

`eq[0, A324648(A028310(n))]`
-/

namespace A324649.P7882023914586031394
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324648 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A324649.P7882023914586031394

namespace A324649

/-- `eq[0, A324648(A028310(n))]` -/
def P7882023914586031394.Spec : Prop :=
  ∀ n, (P7882023914586031394.a n : ℤ) = A324649 (n + 1)

end A324649

/-! ## A324649.P2735885830497065779

`eq[0, A324648(A060000(n+1))]`
-/

namespace A324649.P2735885830497065779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324648 (A060000 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A324649.P2735885830497065779

namespace A324649

/-- `eq[0, A324648(A060000(n+1))]` -/
def P2735885830497065779.Spec : Prop :=
  ∀ n, (P2735885830497065779.a n : ℤ) = A324649 (n + 1)

end A324649

/-! ## A324649.P12514372142625541293

`A020725(lt[A324648(n+1), 1])`
-/

namespace A324649.P12514372142625541293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324648 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A324649.P12514372142625541293

namespace A324649

/-- `A020725(lt[A324648(n+1), 1])` -/
def P12514372142625541293.Spec : Prop :=
  ∀ n, P12514372142625541293.a n = A324649 (n + 1)

end A324649

/-!
# A324650: a(n) = A000010(A276086(n)).

The programs for A324650, the canonical program `A324650.P148434739113334248` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A324650 has offset 0).

The definition of A324650 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000010(A276086(n))` (program `A324650.P148434739113334248`, by `A324650.P148434739113334248.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A324650.P148434739113334248

`A000010(A276086(n))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A324650

/-- `A000010(A276086(n))` -/
def P148434739113334248.Spec : Prop :=
  ∀ n, P148434739113334248.a n = A324650 n

theorem P148434739113334248.correct : P148434739113334248.Spec := by
  intro n
  simp only [A324650]

end A324650

/-! ## A324650.P15263436755604319513

`A324651(floor(n/2))`
-/

namespace A324650.P15263436755604319513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324651 ⌊(n : ℚ) / 2⌋.toNat

end

end A324650.P15263436755604319513

namespace A324650

/-- `A324651(floor(n/2))` -/
def P15263436755604319513.Spec : Prop :=
  ∀ n, P15263436755604319513.a n = A324650 n

end A324650

/-! ## A324650.P12623643777391888419

`abs(A328572(n)*A328583(n))`
-/

namespace A324650.P12623643777391888419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A328572 n * A328583 n|

end

end A324650.P12623643777391888419

namespace A324650

/-- `abs(A328572(n)*A328583(n))` -/
def P12623643777391888419.Spec : Prop :=
  ∀ n, P12623643777391888419.a n = A324650 n

end A324650

/-! ## A324650.P14206059333550180967

`A000010(A328571(n))*A328572(n)`
-/

namespace A324650.P14206059333550180967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A328571 n).toNat * A328572 n

end

end A324650.P14206059333550180967

namespace A324650

/-- `A000010(A328571(n))*A328572(n)` -/
def P14206059333550180967.Spec : Prop :=
  ∀ n, P14206059333550180967.a n = A324650 n

end A324650

/-! ## A324650.P17058029697434317612

`A290077(A277022(n))`
-/

namespace A324650.P17058029697434317612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290077 (A277022 n).toNat

end

end A324650.P17058029697434317612

namespace A324650

/-- `A290077(A277022(n))` -/
def P17058029697434317612.Spec : Prop :=
  ∀ n, P17058029697434317612.a n = A324650 n

end A324650

/-!
# A324651: Bisection of A324650: a(n) = A000010(A276086(2*n)).

The programs for A324651, the canonical program `A324651.P975001287384796814` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A324651 has offset 0).

The definition of A324651 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000010(A276086(2*n))` (program `A324651.P975001287384796814`, by `A324651.P975001287384796814.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A324651.P8792981511538914281

`A324650(2*n)`
-/

namespace A324651.P8792981511538914281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324650 (2 * n)

end

end A324651.P8792981511538914281

namespace A324651

/-- `A324650(2*n)` -/
def P8792981511538914281.Spec : Prop :=
  ∀ n, P8792981511538914281.a n = A324651 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P8792981511538914281.correct : P8792981511538914281.Spec := by
  sequence_tactic Tactics.offset_window_closers [A324651] [A324651.P8792981511538914281.a, A324651.P975001287384796814.a] []

end A324651

/-! ## A324651.P975001287384796814

`A000010(A276086(2*n))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A324651

/-- `A000010(A276086(2*n))` -/
def P975001287384796814.Spec : Prop :=
  ∀ n, P975001287384796814.a n = A324651 n

theorem P975001287384796814.correct : P975001287384796814.Spec := by
  intro n
  simp only [A324651]

end A324651

/-! ## A324651.P5111331348281493914

`abs(A328572(2*n)*A328583(2*n))`
-/

namespace A324651.P5111331348281493914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A328572 (2 * n) * A328583 (2 * n)|

end

end A324651.P5111331348281493914

namespace A324651

/-- `abs(A328572(2*n)*A328583(2*n))` -/
def P5111331348281493914.Spec : Prop :=
  ∀ n, P5111331348281493914.a n = A324651 n

end A324651

/-! ## A324651.P2101734755471490830

`A000010(A328571(2*n))*A328572(2*n)`
-/

namespace A324651.P2101734755471490830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A328571 (2 * n)).toNat * A328572 (2 * n)

end

end A324651.P2101734755471490830

namespace A324651

/-- `A000010(A328571(2*n))*A328572(2*n)` -/
def P2101734755471490830.Spec : Prop :=
  ∀ n, P2101734755471490830.a n = A324651 n

end A324651

/-! ## A324651.P1282981653117260886

`A290077(A277022(2*n))`
-/

namespace A324651.P1282981653117260886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290077 (A277022 (2 * n)).toNat

end

end A324651.P1282981653117260886

namespace A324651

/-- `A290077(A277022(2*n))` -/
def P1282981653117260886.Spec : Prop :=
  ∀ n, P1282981653117260886.a n = A324651 n

end A324651

/-!
# A324652: Numbers k such that A318468(k) (bitwise-AND of 2*k and sigma(k)) is equal to 2*k.

The programs for A324652, the canonical program `A324652.P15448140147024622737` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A324652 has offset 1).

The definition of A324652 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 319 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A324652.P11808102717706436132

`eq[n+1, A318468(n+1)-(n+1)]+1`
-/

namespace A324652.P11808102717706436132
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318468 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A324652.P11808102717706436132

namespace A324652

/-- `eq[n+1, A318468(n+1)-(n+1)]+1` -/
def P11808102717706436132.Spec : Prop :=
  ∀ n, (P11808102717706436132.a n : ℤ) = A324652 (n + 1)

end A324652

/-! ## A324652.P10574374054215051569

`eq[A000203(n+1), A318466(n+1)]+1`
-/

namespace A324652.P10574374054215051569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318466 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A324652.P10574374054215051569

namespace A324652

/-- `eq[A000203(n+1), A318466(n+1)]+1` -/
def P10574374054215051569.Spec : Prop :=
  ∀ n, (P10574374054215051569.a n : ℤ) = A324652 (n + 1)

end A324652

/-! ## A324652.P15448140147024622737

`eq[1, A324658(n+1)+1]+1`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A324652

/-- `eq[1, A324658(n+1)+1]+1` -/
def P15448140147024622737.Spec : Prop :=
  ∀ n, (P15448140147024622737.a n : ℤ) = A324652 (n + 1)

theorem P15448140147024622737.correct : P15448140147024622737.Spec := by
  intro n
  simp only [A324652, Nat.add_sub_cancel]

end A324652

/-! ## A324652.P3114919845966422348

`A324659(eq[n+1, A324659(n+1)]+1)`
-/

namespace A324652.P3114919845966422348
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324659 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324659 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A324652.P3114919845966422348

namespace A324652

/-- `A324659(eq[n+1, A324659(n+1)]+1)` -/
def P3114919845966422348.Spec : Prop :=
  ∀ n, P3114919845966422348.a n = A324652 (n + 1)

end A324652

/-! ## A324652.P5453535653768286269

`eq[1, A031125(A324658(n+1))]+1`
-/

namespace A324652.P5453535653768286269
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031125 (A324658 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A324652.P5453535653768286269

namespace A324652

/-- `eq[1, A031125(A324658(n+1))]+1` -/
def P5453535653768286269.Spec : Prop :=
  ∀ n, (P5453535653768286269.a n : ℤ) = A324652 (n + 1)

end A324652

/-!
# A324653: a(n) = A000203(A276086(n)).

The programs for A324653, the canonical program `A324653.P8023573940300185720` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A324653 has offset 0).

The definition of A324653 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000203(A276086(n))` (program `A324653.P8023573940300185720`, by `A324653.P8023573940300185720.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A324653.P8023573940300185720

`A000203(A276086(n))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A324653

/-- `A000203(A276086(n))` -/
def P8023573940300185720.Spec : Prop :=
  ∀ n, P8023573940300185720.a n = A324653 n

theorem P8023573940300185720.correct : P8023573940300185720.Spec := by
  intro n
  simp only [A324653]

end A324653

/-! ## A324653.P1083138489950600038

`2*A276086(n)-A324654(n)`
-/

namespace A324653.P1083138489950600038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A276086 n - A324654 n

end

end A324653.P1083138489950600038

namespace A324653

/-- `2*A276086(n)-A324654(n)` -/
def P1083138489950600038.Spec : Prop :=
  ∀ n, P1083138489950600038.a n = A324653 n

end A324653

/-! ## A324653.P18021830270882672302

`A324054(A277022(n))`
-/

namespace A324653.P18021830270882672302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324054 (A277022 n).toNat

end

end A324653.P18021830270882672302

namespace A324653

/-- `A324054(A277022(n))` -/
def P18021830270882672302.Spec : Prop :=
  ∀ n, P18021830270882672302.a n = A324653 n

end A324653

/-! ## A324653.P3949077221250446473

`∑{d}[A276086(n), #]`
-/

namespace A324653.P3949077221250446473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A324653.P3949077221250446473

namespace A324653

/-- `∑{d}[A276086(n), #]` -/
def P3949077221250446473.Spec : Prop :=
  ∀ n, (P3949077221250446473.a n : ℤ) = A324653 n

end A324653

/-! ## A324653.P5438901358958772354

`∑{d}[A351225(n)+n, #]`
-/

namespace A324653.P5438901358958772354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351225 n + (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A324653.P5438901358958772354

namespace A324653

/-- `∑{d}[A351225(n)+n, #]` -/
def P5438901358958772354.Spec : Prop :=
  ∀ n, (P5438901358958772354.a n : ℤ) = A324653 n

end A324653

/-! ## A324653.P9082465723642262825

`∑{d}[A054842(A049345(n)), #]`
-/

namespace A324653.P9082465723642262825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054842 (A049345 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A324653.P9082465723642262825

namespace A324653

/-- `∑{d}[A054842(A049345(n)), #]` -/
def P9082465723642262825.Spec : Prop :=
  ∀ n, (P9082465723642262825.a n : ℤ) = A324653 n

end A324653

/-! ## A324653.P14648040481155469066

`∑{d}[A346101(A289234(n)), #]`
-/

namespace A324653.P14648040481155469066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346101 (A289234 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A324653.P14648040481155469066

namespace A324653

/-- `∑{d}[A346101(A289234(n)), #]` -/
def P14648040481155469066.Spec : Prop :=
  ∀ n, (P14648040481155469066.a n : ℤ) = A324653 n

end A324653

/-! ## A324653.P8824282392679504578

`∑{d}[A328624(A328626(n)), #]`
-/

namespace A324653.P8824282392679504578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328624 (A328626 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A324653.P8824282392679504578

namespace A324653

/-- `∑{d}[A328624(A328626(n)), #]` -/
def P8824282392679504578.Spec : Prop :=
  ∀ n, (P8824282392679504578.a n : ℤ) = A324653 n

end A324653

/-! ## A324653.P8633427960872005599

`∑{d}[A328627(A328625(n)), #]`
-/

namespace A324653.P8633427960872005599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328627 (A328625 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A324653.P8633427960872005599

namespace A324653

/-- `∑{d}[A328627(A328625(n)), #]` -/
def P8633427960872005599.Spec : Prop :=
  ∀ n, (P8633427960872005599.a n : ℤ) = A324653 n

end A324653

/-! ## A324653.P13953669816967530011

`∑{d}[A328844(n)+A328843(n), #]`
-/

namespace A324653.P13953669816967530011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328844 n + A328843 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A324653.P13953669816967530011

namespace A324653

/-- `∑{d}[A328844(n)+A328843(n), #]` -/
def P13953669816967530011.Spec : Prop :=
  ∀ n, (P13953669816967530011.a n : ℤ) = A324653 n

end A324653

/-! ## A324653.P7458931145606938447

`∑{d}[A348949(n)-A348950(n), #]`
-/

namespace A324653.P7458931145606938447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348949 n - A348950 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A324653.P7458931145606938447

namespace A324653

/-- `∑{d}[A348949(n)-A348950(n), #]` -/
def P7458931145606938447.Spec : Prop :=
  ∀ n, (P7458931145606938447.a n : ℤ) = A324653 n

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7458931145606938447.correct : P7458931145606938447.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A324653] [A324653.P7458931145606938447.f1, A324653.P7458931145606938447.a, A324653.P8023573940300185720.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A276086, A276086.P2628529171982043184.a, A348949, A348949.P12293856470781191875.a, A348950, A348950.P17893735188543256066.a, A002110, A002110.P13704446489392701398.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A348507, A348507.P8468116905144779811.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A014963, A014963.P5975177236000282614.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a]

end A324653

/-!
# A324654: a(n) = A033879(A276086(n)).

The programs for A324654, the canonical program `A324654.P12193147547843784956` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A324654 has offset 0).

The definition of A324654 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A033879(A276086(n))` (program `A324654.P12193147547843784956`, by `A324654.P12193147547843784956.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A324654.P4306938580251669294

`2*A276086(n)-A324653(n)`
-/

namespace A324654.P4306938580251669294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A276086 n - A324653 n

end

end A324654.P4306938580251669294

namespace A324654

/-- `2*A276086(n)-A324653(n)` -/
def P4306938580251669294.Spec : Prop :=
  ∀ n, P4306938580251669294.a n = A324654 n

end A324654

/-! ## A324654.P12193147547843784956

`A033879(A276086(n))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A324654

/-- `A033879(A276086(n))` -/
def P12193147547843784956.Spec : Prop :=
  ∀ n, P12193147547843784956.a n = A324654 n

theorem P12193147547843784956.correct : P12193147547843784956.Spec := by
  intro n
  simp only [A324654]

end A324654

/-! ## A324654.P6200401456212515484

`A324055(A277022(n))`
-/

namespace A324654.P6200401456212515484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324055 (A277022 n).toNat

end

end A324654.P6200401456212515484

namespace A324654

/-- `A324055(A277022(n))` -/
def P6200401456212515484.Spec : Prop :=
  ∀ n, P6200401456212515484.a n = A324654 n

end A324654

/-!
# A324655: a(n) = A000005(A276086(n)).

The programs for A324655, the canonical program `A324655.P58210980064189702` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A324655 has offset 0).

The definition of A324655 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000005(A276086(n))` (program `A324655.P58210980064189702`, by `A324655.P58210980064189702.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A324655.P58210980064189702

`A000005(A276086(n))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A324655

/-- `A000005(A276086(n))` -/
def P58210980064189702.Spec : Prop :=
  ∀ n, P58210980064189702.a n = A324655 n

theorem P58210980064189702.correct : P58210980064189702.Spec := by
  intro n
  simp only [A324655]

end A324655

/-! ## A324655.P10399187797377934106

`∏{digits}[A049345(n), #+1]`
-/

namespace A324655.P10399187797377934106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049345 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x + 1).prod

end

end A324655.P10399187797377934106

namespace A324655

/-- `∏{digits}[A049345(n), #+1]` -/
def P10399187797377934106.Spec : Prop :=
  ∀ n, (P10399187797377934106.a n : ℤ) = A324655 n

end A324655

/-! ## A324655.P6369569628287428463

`A064553(A328835(n))`
-/

namespace A324655.P6369569628287428463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064553 (A328835 n).toNat

end

end A324655.P6369569628287428463

namespace A324655

/-- `A064553(A328835(n))` -/
def P6369569628287428463.Spec : Prop :=
  ∀ n, P6369569628287428463.a n = A324655 n

end A324655

/-! ## A324655.P3523484670448026640

`∏{e}[A278226(n), #+1]`
-/

namespace A324655.P3523484670448026640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278226 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A324655.P3523484670448026640

namespace A324655

/-- `∏{e}[A278226(n), #+1]` -/
def P3523484670448026640.Spec : Prop :=
  ∀ n, (P3523484670448026640.a n : ℤ) = A324655 n

end A324655

/-! ## A324655.P10228924442054416156

`∑{d}[A278226(n), gcd(#, A000040(n+1))]`
-/

namespace A324655.P10228924442054416156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278226 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, Int.gcd (d : ℤ) (A000040 (n + 1))

end

end A324655.P10228924442054416156

namespace A324655

/-- `∑{d}[A278226(n), gcd(#, A000040(n+1))]` -/
def P10228924442054416156.Spec : Prop :=
  ∀ n, (P10228924442054416156.a n : ℤ) = A324655 n

end A324655

/-! ## A324655.P3723706209494079011

`∑{d}[A278226(n), A090192(A278226(n)%#)]`
-/

namespace A324655.P3723706209494079011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278226 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A090192 (Int.tmod (A278226 n) (d : ℤ)).toNat

end

end A324655.P3723706209494079011

namespace A324655

/-- `∑{d}[A278226(n), A090192(A278226(n)%#)]` -/
def P3723706209494079011.Spec : Prop :=
  ∀ n, P3723706209494079011.a n = A324655 n

end A324655

/-! ## A324655.P3456868765952042707

`A089898(A049345(n))`
-/

namespace A324655.P3456868765952042707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089898 (A049345 n).toNat

end

end A324655.P3456868765952042707

namespace A324655

/-- `A089898(A049345(n))` -/
def P3456868765952042707.Spec : Prop :=
  ∀ n, P3456868765952042707.a n = A324655 n

end A324655

/-! ## A324655.P6278652628638944065

`A106737(A277022(n))`
-/

namespace A324655.P6278652628638944065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106737 (A277022 n).toNat

end

end A324655.P6278652628638944065

namespace A324655

/-- `A106737(A277022(n))` -/
def P6278652628638944065.Spec : Prop :=
  ∀ n, P6278652628638944065.a n = A324655 n

end A324655

/-! ## A324655.P5665284546944878616

`∏{e}[A351225(n)+n, #+1]`
-/

namespace A324655.P5665284546944878616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351225 n + (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A324655.P5665284546944878616

namespace A324655

/-- `∏{e}[A351225(n)+n, #+1]` -/
def P5665284546944878616.Spec : Prop :=
  ∀ n, (P5665284546944878616.a n : ℤ) = A324655 n

end A324655

/-! ## A324655.P15912331650974192122

`∏{e}[A348949(n)-A348950(n), #+1]`
-/

namespace A324655.P15912331650974192122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348949 n - A348950 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A324655.P15912331650974192122

namespace A324655

/-- `∏{e}[A348949(n)-A348950(n), #+1]` -/
def P15912331650974192122.Spec : Prop :=
  ∀ n, (P15912331650974192122.a n : ℤ) = A324655 n

end A324655

/-!
# A324656: a(n) is the number of successive primorials A002110(i) larger than n that need to be tried before sum n + A002110(i) is found to be composite.

The programs for A324656, there is no canonical definition to state claims against.
-/

/-! ## A324656.P16736254138079578769

`A056239(gcd(A007305(n), A196271(3*(n+1))))`
-/

namespace A324656.P16736254138079578769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (Int.gcd (A007305 n) (A196271 (3 * (n + 1))))

end

end A324656.P16736254138079578769

/-! ## A324656.P12460755989293964615

`val(A158367(A158365(n+1)), A158327(2*(n+1)))`
-/

namespace A324656.P12460755989293964615
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A158367 (A158365 (n + 1)).toNat).toNat (A158327 (2 * (n + 1))).toNat

end

end A324656.P12460755989293964615

/-! ## A324656.P17381118255477370611

`round(A106120(n+1)/43^A001221(A037019(n+1)))`
-/

namespace A324656.P17381118255477370611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A106120 (n + 1) : ℚ) / (43 : ℚ) ^ (A001221 (A037019 (n + 1)).toNat : ℤ))

end

end A324656.P17381118255477370611

/-! ## A324656.P7646910540716340348

`A063377(A164164(n)+n²+1)`
-/

namespace A324656.P7646910540716340348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063377 (A164164 n + (n ^ 2 + 1 : ℤ)).toNat

end

end A324656.P7646910540716340348

/-!
# A324657: a(n) is the number of successive primorials A002110(i) larger than prime(n) that need to be tried before sum prime(n)+A002110(i) is found to be composite.

The programs for A324657, there is no canonical definition to state claims against.
-/

/-! ## A324657.P726195833331670765

`A324656(A000040(n+1))`
-/

namespace A324657.P726195833331670765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324656 (A000040 (n + 1)).toNat

end

end A324657.P726195833331670765

/-!
# A324658: a(n) = n - A324659(n), where A324659(n) is half of bitwise-AND of 2*n and sigma(n).

The programs for A324658, the canonical program `A324658.P12557822130857951693` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A324658 has offset 1).

The definition of A324658 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A324658.P12557822130857951693

`n+1-A324659(n+1)`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A324658

/-- `n+1-A324659(n+1)` -/
def P12557822130857951693.Spec : Prop :=
  ∀ n, P12557822130857951693.a n = A324658 (n + 1)

theorem P12557822130857951693.correct : P12557822130857951693.Spec := by
  intro n
  simp only [A324658, Nat.add_sub_cancel]

end A324658

/-! ## A324658.P14207255463225684989

`n+1-A318468(n+1)/2`
-/

namespace A324658.P14207255463225684989
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) - (A318468 (n + 1) : ℚ) / 2

end

end A324658.P14207255463225684989

namespace A324658

/-- `n+1-A318468(n+1)/2` -/
def P14207255463225684989.Spec : Prop :=
  ∀ n, P14207255463225684989.a n = (A324658 (n + 1) : ℚ)

end A324658

/-! ## A324658.P5859589325416281400

`1-and(n+1, floor(∑{d}[n+1, #/2]))+n`
-/

namespace A324658.P5859589325416281400
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.land (n + 1 : ℤ) ⌊∑ d ∈ Nat.divisors (f1 n), (d : ℚ) / 2⌋ + (n : ℤ)

end

end A324658.P5859589325416281400

namespace A324658

/-- `1-and(n+1, floor(∑{d}[n+1, #/2]))+n` -/
def P5859589325416281400.Spec : Prop :=
  ∀ n, P5859589325416281400.a n = A324658 (n + 1)

end A324658

/-! ## A324658.P4158835941545779214

`1-A318468(n+1)/2+n`
-/

namespace A324658.P4158835941545779214
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 - (A318468 (n + 1) : ℚ) / 2 + (n : ℚ)

end

end A324658.P4158835941545779214

namespace A324658

/-- `1-A318468(n+1)/2+n` -/
def P4158835941545779214.Spec : Prop :=
  ∀ n, P4158835941545779214.a n = (A324658 (n + 1) : ℚ)

end A324658

/-! ## A324658.P667832982146508435

`1-and(n+1, floor(A000203(n+1)/2))+n`
-/

namespace A324658.P667832982146508435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.land (n + 1 : ℤ) ⌊(A000203 (n + 1) : ℚ) / 2⌋ + (n : ℤ)

end

end A324658.P667832982146508435

namespace A324658

/-- `1-and(n+1, floor(A000203(n+1)/2))+n` -/
def P667832982146508435.Spec : Prop :=
  ∀ n, P667832982146508435.a n = A324658 (n + 1)

end A324658

/-! ## A324658.P10067486230074265406

`and(2*(n+1), -(A245092(2*n+1)+1))/2`
-/

namespace A324658.P10067486230074265406
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (2 * (n + 1) : ℤ) (-(A245092 (2 * n + 1) + 1)) : ℚ) / 2

end

end A324658.P10067486230074265406

namespace A324658

/-- `and(2*(n+1), -(A245092(2*n+1)+1))/2` -/
def P10067486230074265406.Spec : Prop :=
  ∀ n, P10067486230074265406.a n = (A324658 (n + 1) : ℚ)

end A324658

/-! ## A324658.P14618276525290185519

`xor(n+1, A324659(A000027(n+1)))`
-/

namespace A324658.P14618276525290185519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A324659 (A000027 (n + 1)).toNat)

end

end A324658.P14618276525290185519

namespace A324658

/-- `xor(n+1, A324659(A000027(n+1)))` -/
def P14618276525290185519.Spec : Prop :=
  ∀ n, P14618276525290185519.a n = A324658 (n + 1)

end A324658

/-! ## A324658.P6908838272626272663

`(A318466(n+1)-A000203(n+1))/2`
-/

namespace A324658.P6908838272626272663
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A318466 (n + 1) - A000203 (n + 1) : ℚ) / 2

end

end A324658.P6908838272626272663

namespace A324658

/-- `(A318466(n+1)-A000203(n+1))/2` -/
def P6908838272626272663.Spec : Prop :=
  ∀ n, P6908838272626272663.a n = (A324658 (n + 1) : ℚ)

end A324658

/-! ## A324658.P11134114821299974665

`1-A001281(A318468(n+1))+n`
-/

namespace A324658.P11134114821299974665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A001281 (A318468 (n + 1)).toNat + (n : ℤ)

end

end A324658.P11134114821299974665

namespace A324658

/-- `1-A001281(A318468(n+1))+n` -/
def P11134114821299974665.Spec : Prop :=
  ∀ n, P11134114821299974665.a n = A324658 (n + 1)

end A324658

/-! ## A324658.P10338207174733788136

`A324716(A005940(n+2))/2`
-/

namespace A324658.P10338207174733788136
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324716 (A005940 (n + 2)).toNat : ℚ) / 2

end

end A324658.P10338207174733788136

namespace A324658

/-- `A324716(A005940(n+2))/2` -/
def P10338207174733788136.Spec : Prop :=
  ∀ n, P10338207174733788136.a n = (A324658 (n + 1) : ℚ)

end A324658

/-!
# A324659: a(n) = (1/2)*A318468(n), where A318468(n) is bitwise-AND of 2*n and sigma(n).

The programs for A324659, the canonical program `A324659.P451335093830536093` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A324659 has offset 1).

The definition of A324659 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A324659.P451335093830536093

`A318468(n+1)/2`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A324659

/-- `A318468(n+1)/2` -/
def P451335093830536093.Spec : Prop :=
  ∀ n, P451335093830536093.a n = (A324659 (n + 1) : ℚ)

end A324659

/-! ## A324659.P18405994699073364599

`1/2*A318468(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A324659.P18405994699073364599
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A318468 (n + 1) : ℚ)

end

end A324659.P18405994699073364599

namespace A324659

/-- `1/2*A318468(n+1)` -/
def P18405994699073364599.Spec : Prop :=
  ∀ n, P18405994699073364599.a n = (A324659 (n + 1) : ℚ)

end A324659

/-! ## A324659.P8431790158155507645

`n+1-A324658(n+1)`
-/

namespace A324659.P8431790158155507645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A324658 (n + 1)

end

end A324659.P8431790158155507645

namespace A324659

/-- `n+1-A324658(n+1)` -/
def P8431790158155507645.Spec : Prop :=
  ∀ n, P8431790158155507645.a n = A324659 (n + 1)

end A324659

/-! ## A324659.P4655576893486640308

`and(2*(n+1), A000203(n+1))/2`
-/

namespace A324659.P4655576893486640308
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (2 * (n + 1) : ℤ) (A000203 (n + 1)) : ℚ) / 2

end

end A324659.P4655576893486640308

namespace A324659

/-- `and(2*(n+1), A000203(n+1))/2` -/
def P4655576893486640308.Spec : Prop :=
  ∀ n, P4655576893486640308.a n = (A324659 (n + 1) : ℚ)

end A324659

/-! ## A324659.P9264799948969263624

`and(n+1, floor(∑{d}[1+n, #]/2))`
-/

namespace A324659.P9264799948969263624
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) ⌊((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℚ) / 2⌋

end

end A324659.P9264799948969263624

namespace A324659

/-- `and(n+1, floor(∑{d}[1+n, #]/2))` -/
def P9264799948969263624.Spec : Prop :=
  ∀ n, P9264799948969263624.a n = A324659 (n + 1)

end A324659

/-! ## A324659.P3483963989328900609

`and(2*(n+1), ∑{d}[n+1, #])/2`
-/

namespace A324659.P3483963989328900609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.land (2 * (n + 1)) (∑ d ∈ Nat.divisors (f1 n), d) : ℚ) / 2

end

end A324659.P3483963989328900609

namespace A324659

/-- `and(2*(n+1), ∑{d}[n+1, #])/2` -/
def P3483963989328900609.Spec : Prop :=
  ∀ n, P3483963989328900609.a n = (A324659 (n + 1) : ℚ)

end A324659

/-! ## A324659.P12067210564380207143

`and(n+1, floor(A000203(n+1)/2))`
-/

namespace A324659.P12067210564380207143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) ⌊(A000203 (n + 1) : ℚ) / 2⌋

end

end A324659.P12067210564380207143

namespace A324659

/-- `and(n+1, floor(A000203(n+1)/2))` -/
def P12067210564380207143.Spec : Prop :=
  ∀ n, P12067210564380207143.a n = A324659 (n + 1)

end A324659

/-! ## A324659.P15510523281990520539

`xor(n+1, A324658(A000027(n+1)))`
-/

namespace A324659.P15510523281990520539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (A324658 (A000027 (n + 1)).toNat)

end

end A324659.P15510523281990520539

namespace A324659

/-- `xor(n+1, A324658(A000027(n+1)))` -/
def P15510523281990520539.Spec : Prop :=
  ∀ n, P15510523281990520539.a n = A324659 (n + 1)

end A324659

/-! ## A324659.P6147809799598061226

`(A224880(n+1)-A318466(n+1))/2`
-/

namespace A324659.P6147809799598061226
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A224880 (n + 1) - A318466 (n + 1) : ℚ) / 2

end

end A324659.P6147809799598061226

namespace A324659

/-- `(A224880(n+1)-A318466(n+1))/2` -/
def P6147809799598061226.Spec : Prop :=
  ∀ n, P6147809799598061226.a n = (A324659 (n + 1) : ℚ)

end A324659

/-! ## A324659.P1741979944332508821

`(A318466(n+1)-A318467(n+1))/2`
-/

namespace A324659.P1741979944332508821
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A318466 (n + 1) - A318467 (n + 1) : ℚ) / 2

end

end A324659.P1741979944332508821

namespace A324659

/-- `(A318466(n+1)-A318467(n+1))/2` -/
def P1741979944332508821.Spec : Prop :=
  ∀ n, P1741979944332508821.a n = (A324659 (n + 1) : ℚ)

end A324659

/-! ## A324659.P14674339667618220383

`and(A000203(n+1), A163300(n+1))/2`
-/

namespace A324659.P14674339667618220383
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (A000203 (n + 1)) (A163300 (n + 1)) : ℚ) / 2

end

end A324659.P14674339667618220383

namespace A324659

/-- `and(A000203(n+1), A163300(n+1))/2` -/
def P14674339667618220383.Spec : Prop :=
  ∀ n, P14674339667618220383.a n = (A324659 (n + 1) : ℚ)

end A324659

/-! ## A324659.P9136969230589988174

`and(A000203(n+1), A317440(n+1))/2`
-/

namespace A324659.P9136969230589988174
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (A000203 (n + 1)) (A317440 (n + 1)) : ℚ) / 2

end

end A324659.P9136969230589988174

namespace A324659

/-- `and(A000203(n+1), A317440(n+1))/2` -/
def P9136969230589988174.Spec : Prop :=
  ∀ n, P9136969230589988174.a n = (A324659 (n + 1) : ℚ)

end A324659

/-! ## A324659.P12164050108638589146

`and(A004277(n+1), A245092(2*n+1))/2`
-/

namespace A324659.P12164050108638589146
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (A004277 (n + 1)) (A245092 (2 * n + 1)) : ℚ) / 2

end

end A324659.P12164050108638589146

namespace A324659

/-- `and(A004277(n+1), A245092(2*n+1))/2` -/
def P12164050108638589146.Spec : Prop :=
  ∀ n, P12164050108638589146.a n = (A324659 (n + 1) : ℚ)

end A324659

/-! ## A324659.P12625552611701770067

`A078898(and(∑{d}[n+1, #], 2*(n+1)))`
-/

namespace A324659.P12625552611701770067
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (Nat.land (∑ d ∈ Nat.divisors (f1 n), d) (2 * (n + 1)))

end

end A324659.P12625552611701770067

namespace A324659

/-- `A078898(and(∑{d}[n+1, #], 2*(n+1)))` -/
def P12625552611701770067.Spec : Prop :=
  ∀ n, P12625552611701770067.a n = A324659 (n + 1)

end A324659

/-! ## A324659.P3945944460201272035

`A001281(A318468(n+1))`
-/

namespace A324659.P3945944460201272035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A318468 (n + 1)).toNat

end

end A324659.P3945944460201272035

namespace A324659

/-- `A001281(A318468(n+1))` -/
def P3945944460201272035.Spec : Prop :=
  ∀ n, P3945944460201272035.a n = A324659 (n + 1)

end A324659

/-! ## A324659.P1405975694004372799

`and(n+1, A004526(∑{d}[n+1, #]))`
-/

namespace A324659.P1405975694004372799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (A004526 (∑ d ∈ Nat.divisors (f1 n), d))

end

end A324659.P1405975694004372799

namespace A324659

/-- `and(n+1, A004526(∑{d}[n+1, #]))` -/
def P1405975694004372799.Spec : Prop :=
  ∀ n, P1405975694004372799.a n = A324659 (n + 1)

end A324659

/-! ## A324659.P9309768554684480898

`and(n+1, A004526(A000203(n+1)))`
-/

namespace A324659.P9309768554684480898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (A004526 (A000203 (n + 1)).toNat)

end

end A324659.P9309768554684480898

namespace A324659

/-- `and(n+1, A004526(A000203(n+1)))` -/
def P9309768554684480898.Spec : Prop :=
  ∀ n, P9309768554684480898.a n = A324659 (n + 1)

end A324659

/-! ## A324659.P11316676922298415388

`and(n+1, A002265(A074400(n+1)))`
-/

namespace A324659.P11316676922298415388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (A002265 (A074400 (n + 1)).toNat)

end

end A324659.P11316676922298415388

namespace A324659

/-- `and(n+1, A002265(A074400(n+1)))` -/
def P11316676922298415388.Spec : Prop :=
  ∀ n, P11316676922298415388.a n = A324659 (n + 1)

end A324659

/-! ## A324659.P16064664271516680436

`A324815(A005940(n+2))/2`
-/

namespace A324659.P16064664271516680436
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324815 (A005940 (n + 2)).toNat : ℚ) / 2

end

end A324659.P16064664271516680436

namespace A324659

/-- `A324815(A005940(n+2))/2` -/
def P16064664271516680436.Spec : Prop :=
  ∀ n, P16064664271516680436.a n = (A324659 (n + 1) : ℚ)

end A324659

/-!
# A324660: Starting at n, a(n) is the total number of moves made to the right according to the following rules. On the k-th step (k=1,2,3,...) move a distance of k in the direction of zero. If the number landed on has been landed on before, move a distance of k away from zero instead.

The programs for A324660, there is no canonical definition to state claims against.
-/

/-! ## A324660.P18325559444959891513

`A324688(n)+A324665(n)`
-/

namespace A324660.P18325559444959891513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324688 n + A324665 n

end

end A324660.P18325559444959891513

/-! ## A324660.P15292284276304080350

`A228474(n)-A324661(n)`
-/

namespace A324660.P15292284276304080350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228474 n - A324661 n

end

end A324660.P15292284276304080350

/-! ## A324660.P17353524454793639734

`A324661(n)-A324662(n)`
-/

namespace A324660.P17353524454793639734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324661 n - A324662 n

end

end A324660.P17353524454793639734

/-! ## A324660.P8726439373105554625

`(A228474(n)-A324662(n))/2`
-/

namespace A324660.P8726439373105554625
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A228474 n - A324662 n : ℚ) / 2

end

end A324660.P8726439373105554625

/-! ## A324660.P5648399450443573419

`A228474(n)%A324661(A028310(n))`
-/

namespace A324660.P5648399450443573419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A228474 n) (A324661 (A028310 n).toNat)

end

end A324660.P5648399450443573419

/-! ## A324660.P2664868738577894059

`A228474(n)+A324688(n)-A324666(n)`
-/

namespace A324660.P2664868738577894059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228474 n + (A324688 n - A324666 n)

end

end A324660.P2664868738577894059

/-! ## A324660.P3048271211317292296

`A324665(n)+A324687(n)-A324686(n)`
-/

namespace A324660.P3048271211317292296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324665 n + (A324687 n - A324686 n)

end

end A324660.P3048271211317292296

/-! ## A324660.P835645543010935747

`A324665(n)-A057428(n)*A324688(n)`
-/

namespace A324660.P835645543010935747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324665 n - A057428 n * A324688 n

end

end A324660.P835645543010935747

/-! ## A324660.P11633543264560311276

`A324665(n)-A134824(n)*A324688(n)`
-/

namespace A324660.P11633543264560311276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324665 n - A134824 n * A324688 n

end

end A324660.P11633543264560311276

/-!
# A324661: Starting at n, a(n) is the total number of moves made to the left according to the following rules. On the k-th step (k=1,2,3,...) move a distance of k in the direction of zero. If the number landed on has been landed on before, move a distance of k away from zero instead.

The programs for A324661, there is no canonical definition to state claims against.
-/

/-! ## A324661.P15508285292655165570

`A324662(n)+A324660(n)`
-/

namespace A324661.P15508285292655165570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324662 n + A324660 n

end

end A324661.P15508285292655165570

/-! ## A324661.P1640444496656374630

`A228474(n)-A324660(n)`
-/

namespace A324661.P1640444496656374630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228474 n - A324660 n

end

end A324661.P1640444496656374630

/-! ## A324661.P3604583443309916826

`A324666(n)-A324688(n)`
-/

namespace A324661.P3604583443309916826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324666 n - A324688 n

end

end A324661.P3604583443309916826

/-! ## A324661.P8292837130558625719

`(A324662(n)+A228474(n))/2`
-/

namespace A324661.P8292837130558625719
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324662 n + A228474 n : ℚ) / 2

end

end A324661.P8292837130558625719

/-! ## A324661.P4076704287143834454

`A324662(n)+A324688(n)+A324665(n)`
-/

namespace A324661.P4076704287143834454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324662 n + (A324688 n + A324665 n)

end

end A324661.P4076704287143834454

/-! ## A324661.P9345016148713339099

`A228474(n)-(A324688(n)+A324665(n))`
-/

namespace A324661.P9345016148713339099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228474 n - (A324688 n + A324665 n)

end

end A324661.P9345016148713339099

/-! ## A324661.P3595956323141746161

`A324665(n)+A324666(n)-A324660(n)`
-/

namespace A324661.P3595956323141746161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324665 n + (A324666 n - A324660 n)

end

end A324661.P3595956323141746161

/-! ## A324661.P8429189480995166254

`A324666(n)+A324686(n)-A324687(n)`
-/

namespace A324661.P8429189480995166254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324666 n + (A324686 n - A324687 n)

end

end A324661.P8429189480995166254

/-! ## A324661.P4636213532827446652

`A228474(n)+A057428(n)*A324660(n)`
-/

namespace A324661.P4636213532827446652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228474 n + A057428 n * A324660 n

end

end A324661.P4636213532827446652

/-!
# A324662: Starting at n, a(n) is the difference of the number of left moves and the number of right moves according to the following rules. On the k-th step (k=1,2,3,...) move a distance of k in the direction of zero. If the number landed on has been landed on before, move a distance of k away from zero instead.

The programs for A324662, there is no canonical definition to state claims against.
-/

/-! ## A324662.P7345170916519314361

`A324661(n)-A324660(n)`
-/

namespace A324662.P7345170916519314361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324661 n - A324660 n

end

end A324662.P7345170916519314361

/-! ## A324662.P15924732242003659804

`A228474(n)-2*A324660(n)`
-/

namespace A324662.P15924732242003659804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228474 n - 2 * A324660 n

end

end A324662.P15924732242003659804

/-! ## A324662.P8899633248101062618

`2*A324661(n)-A228474(n)`
-/

namespace A324662.P8899633248101062618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A324661 n - A228474 n

end

end A324662.P8899633248101062618

/-! ## A324662.P11417173793334179983

`A324661(n)-(A324688(n)+A324665(n))`
-/

namespace A324662.P11417173793334179983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324661 n - (A324688 n + A324665 n)

end

end A324662.P11417173793334179983

/-! ## A324662.P8550936438081141140

`A324666(n)-(A324688(n)+A324660(n))`
-/

namespace A324662.P8550936438081141140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324666 n - (A324688 n + A324660 n)

end

end A324662.P8550936438081141140

/-! ## A324662.P7796419242066351741

`A324661(n)+A057428(n)*A324660(n)`
-/

namespace A324662.P7796419242066351741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324661 n + A057428 n * A324660 n

end

end A324662.P7796419242066351741

/-! ## A324662.P16178497570577108931

`A228474(n)-2*(A324688(n)+A324665(n))`
-/

namespace A324662.P16178497570577108931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228474 n - 2 * (A324688 n + A324665 n)

end

end A324662.P16178497570577108931

/-! ## A324662.P8180399328635526843

`A228474(n)-A324660(n)-A324660(A028310(n))`
-/

namespace A324662.P8180399328635526843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228474 n - A324660 n - A324660 (A028310 n).toNat

end

end A324662.P8180399328635526843

/-! ## A324662.P17210339217998956776

`A228474(n)-(A324660(n)+A324688(n)+A324665(n))`
-/

namespace A324662.P17210339217998956776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228474 n - (A324660 n + (A324688 n + A324665 n))

end

end A324662.P17210339217998956776

/-! ## A324662.P16827863384664877087

`A228474(n)-2*(A324665(n)+A324687(n)-A324686(n))`
-/

namespace A324662.P16827863384664877087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228474 n - 2 * (A324665 n + (A324687 n - A324686 n))

end

end A324662.P16827863384664877087

/-!
# A324663: Starting at n, a(n) is the number of moves made away from zero according to the following rules. On the k-th step (k=1,2,3,...) move a distance of k in the direction of zero. If the number landed on has been landed on before, move a distance of k away from zero instead.

The programs for A324663, there is no canonical definition to state claims against.
-/

/-! ## A324663.P14564344156876446355

`A324687(n)+A324686(n)`
-/

namespace A324663.P14564344156876446355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n + A324686 n

end

end A324663.P14564344156876446355

/-! ## A324663.P5204311376247567658

`A324688(n)+2*A324686(n)`
-/

namespace A324663.P5204311376247567658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324688 n + 2 * A324686 n

end

end A324663.P5204311376247567658

/-! ## A324663.P10283599681845141762

`2*A324687(n)-A324688(n)`
-/

namespace A324663.P10283599681845141762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A324687 n - A324688 n

end

end A324663.P10283599681845141762

/-! ## A324663.P2281521988879590315

`A324686(n)-A057428(n)*A324687(n)`
-/

namespace A324663.P2281521988879590315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324686 n - A057428 n * A324687 n

end

end A324663.P2281521988879590315

/-! ## A324663.P15110836781119750397

`A324686(n)-A134824(n)*A324687(n)`
-/

namespace A324663.P15110836781119750397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324686 n - A134824 n * A324687 n

end

end A324663.P15110836781119750397

/-!
# A324664: Starting at n, a(n) is the smallest distance from zero for which the next move is a step away from zero, or zero if no such move is ever made, according to the following rules. On the k-th step (k=1,2,3,...) move a distance of k in the direction of zero. If the number landed on has been landed on before, move a distance of k away from zero instead.

The programs for A324664, there is no canonical definition to state claims against.
-/

/-! ## A324664.P17641793314688242382

`gcd(A180020(A322128(n+1)), A326296(n+1))`
-/

namespace A324664.P17641793314688242382
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A180020 (A322128 (n + 1)).toNat) (A326296 (n + 1))

end

end A324664.P17641793314688242382

/-! ## A324664.P10050761315559020122

`A005940(A260239(n))%A142977(n)`
-/

namespace A324664.P10050761315559020122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005940 (A260239 n).toNat) (A142977 n)

end

end A324664.P10050761315559020122

/-! ## A324664.P9554773153169848846

`A081577(n)-A046051(2^A294046(n))`
-/

namespace A324664.P9554773153169848846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081577 n - A046051 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A294046 n : ℤ))).toNat

end

end A324664.P9554773153169848846

/-! ## A324664.P17909456334762945158

`A048991(A093190(n+1))-A300302(A294609(n))`
-/

namespace A324664.P17909456334762945158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048991 (A093190 (n + 1)).toNat - A300302 (A294609 n).toNat

end

end A324664.P17909456334762945158

/-! ## A324664.P1827822585123806539

`A324190(A322730(n))`
-/

namespace A324664.P1827822585123806539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324190 (A322730 n).toNat

end

end A324664.P1827822585123806539

/-!
# A324665: Starting at n, a(n) is the total number of negative positions visited according to the following rules. On the k-th step (k=1,2,3,...) move a distance of k in the direction of zero. If the number landed on has been landed on before, move a distance of k away from zero instead.

The programs for A324665, there is no canonical definition to state claims against.
-/

/-! ## A324665.P9353599592150005129

`A228474(n)-A324666(n)`
-/

namespace A324665.P9353599592150005129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228474 n - A324666 n

end

end A324665.P9353599592150005129

/-! ## A324665.P12332028750823466149

`A324660(n)-A324688(n)`
-/

namespace A324665.P12332028750823466149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324660 n - A324688 n

end

end A324665.P12332028750823466149

/-! ## A324665.P6317877864794395207

`A228474(n)-(A324688(n)+A324661(n))`
-/

namespace A324665.P6317877864794395207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228474 n - (A324688 n + A324661 n)

end

end A324665.P6317877864794395207

/-! ## A324665.P4538803059511477229

`A324660(n)+A324661(n)-A324666(n)`
-/

namespace A324665.P4538803059511477229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324660 n + (A324661 n - A324666 n)

end

end A324665.P4538803059511477229

/-! ## A324665.P14886900968564339874

`A324660(n)+A324686(n)-A324687(n)`
-/

namespace A324665.P14886900968564339874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324660 n + (A324686 n - A324687 n)

end

end A324665.P14886900968564339874

/-! ## A324665.P18067427853401317864

`A324660(n)+A057428(n)*A324688(n)`
-/

namespace A324665.P18067427853401317864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324660 n + A057428 n * A324688 n

end

end A324665.P18067427853401317864

/-! ## A324665.P16436496045768445079

`A324660(n)+A134824(n)*A324688(n)`
-/

namespace A324665.P16436496045768445079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324660 n + A134824 n * A324688 n

end

end A324665.P16436496045768445079

/-! ## A324665.P6374609407972407065

`A324660(n)-(A324663(n)-2*A324686(n))`
-/

namespace A324665.P6374609407972407065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324660 n - (A324663 n - 2 * A324686 n)

end

end A324665.P6374609407972407065

/-! ## A324665.P14533160615237853783

`A324660(n)-(2*A324687(n)-A324663(n))`
-/

namespace A324665.P14533160615237853783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324660 n - (2 * A324687 n - A324663 n)

end

end A324665.P14533160615237853783

/-! ## A324665.P12005867288258539626

`(A228474(n)-A324662(n))/2-A324688(n)`
-/

namespace A324665.P12005867288258539626
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A228474 n - A324662 n : ℚ) / 2 - (A324688 n : ℚ)

end

end A324665.P12005867288258539626

/-!
# A324666: Starting at n, a(n) is the total number of positive positions visited according to the following rules. On the k-th step (k=1,2,3,...) move a distance of k in the direction of zero. If the number landed on has been landed on before, move a distance of k away from zero instead.

The programs for A324666, there is no canonical definition to state claims against.
-/

/-! ## A324666.P3778278117626791812

`A324688(n)+A324661(n)`
-/

namespace A324666.P3778278117626791812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324688 n + A324661 n

end

end A324666.P3778278117626791812

/-! ## A324666.P14332446630771680869

`A228474(n)-A324665(n)`
-/

namespace A324666.P14332446630771680869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228474 n - A324665 n

end

end A324666.P14332446630771680869

/-! ## A324666.P5299695875685760432

`A324660(n)+A324688(n)+A324662(n)`
-/

namespace A324666.P5299695875685760432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324660 n + (A324688 n + A324662 n)

end

end A324666.P5299695875685760432

/-! ## A324666.P13271586972868184191

`A228474(n)+A324688(n)-A324660(n)`
-/

namespace A324666.P13271586972868184191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228474 n + (A324688 n - A324660 n)

end

end A324666.P13271586972868184191

/-! ## A324666.P3855340367000577537

`A324660(n)+A324661(n)-A324665(n)`
-/

namespace A324666.P3855340367000577537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324660 n + (A324661 n - A324665 n)

end

end A324666.P3855340367000577537

/-! ## A324666.P12244261532658271842

`A324661(n)+A324687(n)-A324686(n)`
-/

namespace A324666.P12244261532658271842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324661 n + (A324687 n - A324686 n)

end

end A324666.P12244261532658271842

/-! ## A324666.P11047306663681806546

`A228474(n)+A057428(n)*A324665(n)`
-/

namespace A324666.P11047306663681806546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228474 n + A057428 n * A324665 n

end

end A324666.P11047306663681806546

/-! ## A324666.P10773510739434002246

`A228474(n)+A134824(n)*A324665(n)`
-/

namespace A324666.P10773510739434002246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228474 n + A134824 n * A324665 n

end

end A324666.P10773510739434002246

/-! ## A324666.P4851921235681550290

`A324661(n)-A057428(n)*A324688(n)`
-/

namespace A324666.P4851921235681550290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324661 n - A057428 n * A324688 n

end

end A324666.P4851921235681550290

/-!
# A324667: Starting at n, a(n) is the maximum negative point visited, or zero if no negative points are visited, according to the following rules. On the k-th step (k=1,2,3,...) move a distance of k in the direction of zero. If the number landed on has been landed on before, move a distance of k away from zero instead.

The programs for A324667, there is no canonical definition to state claims against.
-/

/-! ## A324667.P17847757648700251146

`-A001221(A228894(A065826(n+1)))`
-/

namespace A324667.P17847757648700251146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A001221 (A228894 (A065826 (n + 1)).toNat).toNat

end

end A324667.P17847757648700251146

/-! ## A324667.P7548979159224149160

`A128431(n+1)-A115362(A000217(A337472(n)))`
-/

namespace A324667.P7548979159224149160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128431 (n + 1) - A115362 (A000217 (A337472 n).toNat).toNat

end

end A324667.P7548979159224149160

/-! ## A324667.P6031095022327696118

`A010060(A187829(n+1))-A106254(n+1)`
-/

namespace A324667.P6031095022327696118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A187829 (n + 1)).toNat - A106254 (n + 1)

end

end A324667.P6031095022327696118

/-! ## A324667.P2289517282882651567

`A000035(A328282(n+1))-A106254(n+1)`
-/

namespace A324667.P2289517282882651567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A328282 (n + 1)).toNat - A106254 (n + 1)

end

end A324667.P2289517282882651567

/-!
# A324668: Starting at n, a(n) is the minimum positive point visited, or zero if no positive points are visited, according to the following rules. On the k-th step (k=1,2,3,...) move a distance of k in the direction of zero. If the number landed on has been landed on before, move a distance of k away from zero instead.

The programs for A324668, there is no canonical definition to state claims against.
-/

/-! ## A324668.P15326204974718823903

`A052409(A038229(n)-char[4*n+1])`
-/

namespace A324668.P15326204974718823903
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052409 (A038229 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)).toNat

end

end A324668.P15326204974718823903

/-! ## A324668.P5204721942027354094

`gcd(A052409(A038229(n)), A324666(n))`
-/

namespace A324668.P5204721942027354094
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A052409 (A038229 n).toNat) (A324666 n)

end

end A324668.P5204721942027354094

/-! ## A324668.P12417323323760292125

`A166639(A010049(n))%A131818(n+1)`
-/

namespace A324668.P12417323323760292125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A166639 (A010049 n).toNat) (A131818 (n + 1))

end

end A324668.P12417323323760292125

/-! ## A324668.P13643488824053759262

`gcd(A003984(A271075(n+1)), A003984(n))`
-/

namespace A324668.P13643488824053759262
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003984 (A271075 (n + 1)).toNat) (A003984 n)

end

end A324668.P13643488824053759262

/-! ## A324668.P371077294904528658

`gcd(A085207(n), A240575(A208913(n+1)))`
-/

namespace A324668.P371077294904528658
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A085207 n) (A240575 (A208913 (n + 1)).toNat)

end

end A324668.P371077294904528658

/-!
# A324670: Number of simple graphs on n unlabeled nodes with minimum degree exactly 2.

The programs for A324670, there is no canonical definition to state claims against.
-/

/-! ## A324670.P11278769852043749781

`A261919(n+1)-A007111(n+1)`
-/

namespace A324670.P11278769852043749781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261919 (n + 1) - A007111 (n + 1)

end

end A324670.P11278769852043749781

/-! ## A324670.P300401524038484078

`Δ[A004110(n)-∑[A007111(n)]]`
-/

namespace A324670.P300401524038484078
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007111 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004110 n - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A324670.P300401524038484078

/-! ## A324670.P2543072198147230577

`Δ[A004110(n)]-A007111(n+1)`
-/

namespace A324670.P2543072198147230577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004110 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A007111 (n + 1)

end

end A324670.P2543072198147230577

/-! ## A324670.P2534638653488691858

`A294217(A152950(n+1))%(2^C(n, 2))`
-/

namespace A324670.P2534638653488691858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A294217 (A152950 (n + 1)).toNat) (2 ^ Nat.choose n 2 : ℤ)

end

end A324670.P2534638653488691858

/-! ## A324670.P18124256820652435547

`and(A134824(n), A294217(A152950(n+1)))`
-/

namespace A324670.P18124256820652435547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A134824 n) (A294217 (A152950 (n + 1)).toNat)

end

end A324670.P18124256820652435547

/-!
# A324672: Starting at n, a(n) is the sign of the farthest point from zero visited according to the following rules. On the k-th step (k=1,2,3,...) move a distance of k in the direction of zero. If the number landed on has been landed on before, move a distance of k away. In case of a tie, a(n)=0.

The programs for A324672, there is no canonical definition to state claims against.
-/

/-! ## A324672.P3750685570078817789

`Δ[A324692(n)]`
-/

namespace A324672.P3750685570078817789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324692 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A324672.P3750685570078817789

/-! ## A324672.P13678414929111930283

`A324692(1+n)-A324692(n)`
-/

namespace A324672.P13678414929111930283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324692 (1 + n) - A324692 n

end

end A324672.P13678414929111930283

/-! ## A324672.P1077081890529615938

`A057428(n)^A274089(A271062(n))`
-/

namespace A324672.P1077081890529615938
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A057428 n : ℚ) ^ (A274089 (A271062 n).toNat : ℤ)

end

end A324672.P1077081890529615938

/-! ## A324672.P11154405330688647755

`A057428(n)^A035214(A212026(n+1))`
-/

namespace A324672.P11154405330688647755
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A057428 n : ℚ) ^ (A035214 (A212026 (n + 1)).toNat : ℤ)

end

end A324672.P11154405330688647755

/-! ## A324672.P6963893282262891376

`A134824(n)^A035214(A212026(n+1))`
-/

namespace A324672.P6963893282262891376
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134824 n : ℚ) ^ (A035214 (A212026 (n + 1)).toNat : ℤ)

end

end A324672.P6963893282262891376

/-!
# A324673: Starting at n, a(n) is the length of the smallest interval containing all points visited according to the following rules. On the k-th step (k=1,2,3,...) move a distance of k in the direction of zero. If the number landed on has been landed on before, move a distance of k away.

The programs for A324673, there is no canonical definition to state claims against.
-/

/-! ## A324673.P6449033098758890046

`A248953(n)-A248952(n)`
-/

namespace A324673.P6449033098758890046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248953 n - A248952 n

end

end A324673.P6449033098758890046

/-! ## A324673.P10813150458214021533

`A248953(n)+A057428(n)*A248952(n)`
-/

namespace A324673.P10813150458214021533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248953 n + A057428 n * A248952 n

end

end A324673.P10813150458214021533

/-! ## A324673.P17417185231697747958

`A248953(n)+A134824(n)*A248952(n)`
-/

namespace A324673.P17417185231697747958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248953 n + A134824 n * A248952 n

end

end A324673.P17417185231697747958

/-!
# A324674: Starting at n, a(n) is the number of times we travel to a position already visited according to the following rules. On the k-th step (k=1,2,3,...) move a distance of k in the direction of zero. If the number landed on has been landed on before, move a distance of k away.

The programs for A324674, there is no canonical definition to state claims against.
-/

/-! ## A324674.P6176309589647558252

`A324684(n)+A324683(n)`
-/

namespace A324674.P6176309589647558252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324684 n + A324683 n

end

end A324674.P6176309589647558252

/-! ## A324674.P14194269949383507677

`A324685(n)+2*A324683(n)`
-/

namespace A324674.P14194269949383507677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324685 n + 2 * A324683 n

end

end A324674.P14194269949383507677

/-! ## A324674.P8585423551135978683

`2*A324684(n)-A324685(n)`
-/

namespace A324674.P8585423551135978683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A324684 n - A324685 n

end

end A324674.P8585423551135978683

/-! ## A324674.P2226305218434279532

`A324683(n)-A134824(n)*A324684(n)`
-/

namespace A324674.P2226305218434279532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324683 n - A134824 n * A324684 n

end

end A324674.P2226305218434279532

/-! ## A324674.P6394853538702211739

`A324685(n)-2*A324683(n)*A057428(n)`
-/

namespace A324674.P6394853538702211739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324685 n - 2 * A324683 n * A057428 n

end

end A324674.P6394853538702211739

/-! ## A324674.P12916100581313118175

`A324683(A028310(n))+A324685(n)+A324683(n)`
-/

namespace A324674.P12916100581313118175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324683 (A028310 n).toNat + (A324685 n + A324683 n)

end

end A324674.P12916100581313118175

/-!
# A324680: Starting at n, a(n) is the largest distance from zero among all positions from which a spot must be revisited on the next move, or zero if no such positions exist, according to the following rules. On the k-th step (k=1,2,3,...) move a distance of k in the direction of zero. If the number landed on has been landed on before, move a distance of k away.

The programs for A324680, there is no canonical definition to state claims against.
-/

/-! ## A324680.P1026674653100480869

`A324679(n)*A324725(A285839(n))`
-/

namespace A324680.P1026674653100480869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324679 n * A324725 (A285839 n).toNat

end

end A324680.P1026674653100480869

/-! ## A324680.P4978065992557913953

`A058094(A324684(n+4))*A324679(n)`
-/

namespace A324680.P4978065992557913953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058094 (A324684 (n + 4)).toNat * A324679 n

end

end A324680.P4978065992557913953

/-! ## A324680.P5181082368838540900

`A324679(n)*A324725(A324713(3*n+4))`
-/

namespace A324680.P5181082368838540900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324679 n * A324725 (A324713 (3 * n + 4)).toNat

end

end A324680.P5181082368838540900

/-!
# A324681: Starting at n, a(n) is the sign of the closest nonzero position to zero visited according to the following rules. On the k-th step (k=1,2,3,...) move a distance of k in the direction of zero. If the number landed on has been landed on before, move a distance of k away. In the cases of a tie or n=0, we set a(n)=0.

The programs for A324681, there is no canonical definition to state claims against.
-/

/-! ## A324681.P2649814511821249914

`A016371(A339942(n+1)%A181573(3*(n+1)))`
-/

namespace A324681.P2649814511821249914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016371 (Int.tmod (A339942 (n + 1)) (A181573 (3 * (n + 1)))).toNat

end

end A324681.P2649814511821249914

/-! ## A324681.P17754172242043359908

`A023532(n)-A286044(A208355(n))`
-/

namespace A324681.P17754172242043359908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023532 n - A286044 (A208355 n).toNat

end

end A324681.P17754172242043359908

/-! ## A324681.P9850612434821998049

`A145706(A156663(n))-A286044(A208355(n))`
-/

namespace A324681.P9850612434821998049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145706 (A156663 n).toNat - A286044 (A208355 n).toNat

end

end A324681.P9850612434821998049

/-! ## A324681.P822244507502093987

`A168046(A095667(n))-char[∑[n-1]]`
-/

namespace A324681.P822244507502093987
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168046 (A095667 n).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A324681.P822244507502093987

/-! ## A324681.P6160413194697838867

`A016371(A339942(n+1))`
-/

namespace A324681.P6160413194697838867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016371 (A339942 (n + 1)).toNat

end

end A324681.P6160413194697838867

/-!
# A324682: Starting at n, a(n) is the sign of the closest nonzero point to zero visited for which the next move is a step away from zero, according to the following rules. On the k-th step (k=1,2,3,...) move a distance of k in the direction of zero. If the number landed on has been landed on before, move a distance of k away. In the case of a tie, or if the set of points is empty, we set a(n)=0.

The programs for A324682, there is no canonical definition to state claims against.
-/

/-! ## A324682.P13126890662203635779

`(A010054(n)-1)^A332930(n)`
-/

namespace A324682.P13126890662203635779
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010054 n - 1 : ℚ) ^ (A332930 n : ℤ)

end

end A324682.P13126890662203635779

/-! ## A324682.P11182531223892335554

`A011582(col(n)*A334101(2*(n+1)))`
-/

namespace A324682.P11182531223892335554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011582 ((SequenceMachineLib.triCol n : ℤ) * A334101 (2 * (n + 1))).toNat

end

end A324682.P11182531223892335554

/-! ## A324682.P7886001257445097808

`A011587(A008591(n*A090683(n)))`
-/

namespace A324682.P7886001257445097808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011587 (A008591 ((n : ℤ) * A090683 n).toNat).toNat

end

end A324682.P7886001257445097808

/-! ## A324682.P5364978611621415627

`A011596(A005132(n)*A094665(n))`
-/

namespace A324682.P5364978611621415627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011596 (A005132 n * A094665 n).toNat

end

end A324682.P5364978611621415627

/-! ## A324682.P8989074770536470252

`A011617(n)*A165481(A324665(n))`
-/

namespace A324682.P8989074770536470252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011617 n * A165481 (A324665 n).toNat

end

end A324682.P8989074770536470252

/-!
# A324683: Starting at n, a(n) is the number of times we move from a negative position to a spot we have already visited according to the following rules. On the k-th step (k=1,2,3,...) move a distance of k in the direction of zero. If the number landed on has been landed on before, move a distance of k away.

The programs for A324683, there is no canonical definition to state claims against.
-/

/-! ## A324683.P4251257320833222609

`A324674(n)-A324684(n)`
-/

namespace A324683.P4251257320833222609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324674 n - A324684 n

end

end A324683.P4251257320833222609

/-! ## A324683.P4387890924308267165

`A324684(n)-A324685(n)`
-/

namespace A324683.P4387890924308267165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324684 n - A324685 n

end

end A324683.P4387890924308267165

/-! ## A324683.P11333548796060357223

`(A324674(n)-A324685(n))/2`
-/

namespace A324683.P11333548796060357223
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324674 n - A324685 n : ℚ) / 2

end

end A324683.P11333548796060357223

/-! ## A324683.P4538920454159376741

`A324674(n)+A134824(n)*A324684(n)`
-/

namespace A324683.P4538920454159376741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324674 n + A134824 n * A324684 n

end

end A324683.P4538920454159376741

/-! ## A324683.P8838224769195138150

`A324684(n)+A134824(n)*A324685(n)`
-/

namespace A324683.P8838224769195138150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324684 n + A134824 n * A324685 n

end

end A324683.P8838224769195138150

/-!
# A324684: Starting at n, a(n) is the number of times we move from a positive spot to a spot we have already visited according to the following rules. On the k-th step (k=1,2,3,...) move a distance of k in the direction of zero. If the number landed on has been landed on before, move a distance of k away.

The programs for A324684, there is no canonical definition to state claims against.
-/

/-! ## A324684.P18208880442438415117

`A324685(n)+A324683(n)`
-/

namespace A324684.P18208880442438415117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324685 n + A324683 n

end

end A324684.P18208880442438415117

/-! ## A324684.P8420414502478478352

`A324674(n)-A324683(n)`
-/

namespace A324684.P8420414502478478352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324674 n - A324683 n

end

end A324684.P8420414502478478352

/-! ## A324684.P3376116786017415073

`(A324685(n)+A324674(n))/2`
-/

namespace A324684.P3376116786017415073
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324685 n + A324674 n : ℚ) / 2

end

end A324684.P3376116786017415073

/-! ## A324684.P14084276867185669655

`A324674(n)+A057428(n)*A324683(n)`
-/

namespace A324684.P14084276867185669655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324674 n + A057428 n * A324683 n

end

end A324684.P14084276867185669655

/-! ## A324684.P11604708367533623731

`A324674(n)+A134824(n)*A324683(n)`
-/

namespace A324684.P11604708367533623731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324674 n + A134824 n * A324683 n

end

end A324684.P11604708367533623731

/-! ## A324684.P4322190131377492427

`A324683(n)-A057428(n)*A324685(n)`
-/

namespace A324684.P4322190131377492427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324683 n - A057428 n * A324685 n

end

end A324684.P4322190131377492427

/-! ## A324684.P3883464840526274382

`A324683(n)-A134824(n)*A324685(n)`
-/

namespace A324684.P3883464840526274382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324683 n - A134824 n * A324685 n

end

end A324684.P3883464840526274382

/-!
# A324685: Starting at n, a(n) is the difference of the number of times we revisit spots coming from positive spots and the number of times we revisit spots coming from negative spots according to the following rules. On the k-th step (k=1,2,3,...) move a distance of k in the direction of zero. If the number landed on has been landed on before, move a distance of k away.

The programs for A324685, there is no canonical definition to state claims against.
-/

/-! ## A324685.P10350530365402473357

`A324684(n)-A324683(n)`
-/

namespace A324685.P10350530365402473357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324684 n - A324683 n

end

end A324685.P10350530365402473357

/-! ## A324685.P15775639515525247434

`A324674(n)-2*A324683(n)`
-/

namespace A324685.P15775639515525247434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324674 n - 2 * A324683 n

end

end A324685.P15775639515525247434

/-! ## A324685.P7267582570694154537

`2*A324684(n)-A324674(n)`
-/

namespace A324685.P7267582570694154537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A324684 n - A324674 n

end

end A324685.P7267582570694154537

/-! ## A324685.P12998399791575538695

`A324684(n)+A134824(n)*A324683(n)`
-/

namespace A324685.P12998399791575538695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324684 n + A134824 n * A324683 n

end

end A324685.P12998399791575538695

/-! ## A324685.P13068997110902187971

`A324674(n)+2*A324683(n)*A057428(n)`
-/

namespace A324685.P13068997110902187971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324674 n + 2 * A324683 n * A057428 n

end

end A324685.P13068997110902187971

/-! ## A324685.P11569972471538939893

`A324684(A028310(n))-(A324674(n)-A324684(n))`
-/

namespace A324685.P11569972471538939893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324684 (A028310 n).toNat - (A324674 n - A324684 n)

end

end A324685.P11569972471538939893

/-!
# A324686: Starting at n, a(n) is the number of times we move away from zero from a negative position according to the following rules. On the k-th step (k=1,2,3,...) move a distance of k in the direction of zero. If the number landed on has been landed on before, move a distance of k away.

The programs for A324686, there is no canonical definition to state claims against.
-/

/-! ## A324686.P16182264483546140261

`A324663(n)-A324687(n)`
-/

namespace A324686.P16182264483546140261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324663 n - A324687 n

end

end A324686.P16182264483546140261

/-! ## A324686.P16665868901557499985

`A324687(n)-A324688(n)`
-/

namespace A324686.P16665868901557499985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n - A324688 n

end

end A324686.P16665868901557499985

/-! ## A324686.P18162812506761328139

`(A324663(n)-A324688(n))/2`
-/

namespace A324686.P18162812506761328139
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324663 n - A324688 n : ℚ) / 2

end

end A324686.P18162812506761328139

/-! ## A324686.P13173910063648512564

`A324665(n)+A324687(n)-A324660(n)`
-/

namespace A324686.P13173910063648512564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324665 n + (A324687 n - A324660 n)

end

end A324686.P13173910063648512564

/-! ## A324686.P8328046181763980417

`A324661(n)+A324687(n)-A324666(n)`
-/

namespace A324686.P8328046181763980417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324661 n + (A324687 n - A324666 n)

end

end A324686.P8328046181763980417

/-! ## A324686.P2419050243154696898

`A324687(n)+A057428(n)*A324688(n)`
-/

namespace A324686.P2419050243154696898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n + A057428 n * A324688 n

end

end A324686.P2419050243154696898

/-! ## A324686.P10916686301436401419

`A324687(n)+A134824(n)*A324688(n)`
-/

namespace A324686.P10916686301436401419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n + A134824 n * A324688 n

end

end A324686.P10916686301436401419

/-!
# A324687: Starting at n, a(n) is the number of times we move away from zero from a positive position according to the following rules. On the k-th step (k=1,2,3,...) move a distance of k in the direction of zero. If the number landed on has been landed on before, move a distance of k away.

The programs for A324687, there is no canonical definition to state claims against.
-/

/-! ## A324687.P16742834262519349523

`A324688(n)+A324686(n)`
-/

namespace A324687.P16742834262519349523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324688 n + A324686 n

end

end A324687.P16742834262519349523

/-! ## A324687.P9523448804733556686

`A324663(n)-A324686(n)`
-/

namespace A324687.P9523448804733556686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324663 n - A324686 n

end

end A324687.P9523448804733556686

/-! ## A324687.P9880333849795537765

`(A324688(n)+A324663(n))/2`
-/

namespace A324687.P9880333849795537765
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324688 n + A324663 n : ℚ) / 2

end

end A324687.P9880333849795537765

/-! ## A324687.P1235285690883771258

`A324660(n)+A324686(n)-A324665(n)`
-/

namespace A324687.P1235285690883771258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324660 n + (A324686 n - A324665 n)

end

end A324687.P1235285690883771258

/-! ## A324687.P12252556620540608074

`A324666(n)+A324686(n)-A324661(n)`
-/

namespace A324687.P12252556620540608074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324666 n + (A324686 n - A324661 n)

end

end A324687.P12252556620540608074

/-! ## A324687.P12662122196606361535

`A324663(n)+A134824(n)*A324686(n)`
-/

namespace A324687.P12662122196606361535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324663 n + A134824 n * A324686 n

end

end A324687.P12662122196606361535

/-! ## A324687.P17582275018070007377

`A324686(n)-A057428(n)*A324688(n)`
-/

namespace A324687.P17582275018070007377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324686 n - A057428 n * A324688 n

end

end A324687.P17582275018070007377

/-! ## A324687.P1404917051695476562

`A324686(n)-A134824(n)*A324688(n)`
-/

namespace A324687.P1404917051695476562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324686 n - A134824 n * A324688 n

end

end A324687.P1404917051695476562

/-!
# A324688: Starting at n, a(n) is the difference of the number of times we move away from zero from positive spots and the number of times we move away from zero from negative spots according to the following rules. On the k-th step (k=1,2,3,...) move a distance of k in the direction of zero. If the number landed on has been landed on before, move a distance of k away.

The programs for A324688, there is no canonical definition to state claims against.
-/

/-! ## A324688.P15538041381600413324

`A324660(n)-A324665(n)`
-/

namespace A324688.P15538041381600413324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324660 n - A324665 n

end

end A324688.P15538041381600413324

/-! ## A324688.P14132416802009203197

`A324666(n)-A324661(n)`
-/

namespace A324688.P14132416802009203197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324666 n - A324661 n

end

end A324688.P14132416802009203197

/-! ## A324688.P17022044454254739443

`A324687(n)-A324686(n)`
-/

namespace A324688.P17022044454254739443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n - A324686 n

end

end A324688.P17022044454254739443

/-! ## A324688.P920580759686451533

`A324663(n)-2*A324686(n)`
-/

namespace A324688.P920580759686451533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324663 n - 2 * A324686 n

end

end A324688.P920580759686451533

/-! ## A324688.P17233867710660612047

`2*A324687(n)-A324663(n)`
-/

namespace A324688.P17233867710660612047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A324687 n - A324663 n

end

end A324688.P17233867710660612047

/-! ## A324688.P4147934389638932319

`A228474(n)-(A324665(n)+A324661(n))`
-/

namespace A324688.P4147934389638932319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228474 n - (A324665 n + A324661 n)

end

end A324688.P4147934389638932319

/-! ## A324688.P7236708898464072848

`A324660(n)+A324666(n)-A228474(n)`
-/

namespace A324688.P7236708898464072848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324660 n + (A324666 n - A228474 n)

end

end A324688.P7236708898464072848

/-! ## A324688.P2709136215018531457

`A324661(n)-(A324665(n)+A324662(n))`
-/

namespace A324688.P2709136215018531457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324661 n - (A324665 n + A324662 n)

end

end A324688.P2709136215018531457

/-! ## A324688.P4584266681017127189

`A324660(n)+A057428(n)*A324665(n)`
-/

namespace A324688.P4584266681017127189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324660 n + A057428 n * A324665 n

end

end A324688.P4584266681017127189

/-! ## A324688.P9555950497355306537

`A324687(n)+A057428(n)*A324686(n)`
-/

namespace A324688.P9555950497355306537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n + A057428 n * A324686 n

end

end A324688.P9555950497355306537

/-! ## A324688.P12111340985777225311

`A324687(n)+A134824(n)*A324686(n)`
-/

namespace A324688.P12111340985777225311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n + A134824 n * A324686 n

end

end A324688.P12111340985777225311

/-!
# A324689: List of all starting positions for which no position is revisited according to the following rules. On the k-th step (k=1,2,3,...) move a distance of k in the direction of zero. If the number landed on has been landed on before, move a distance of k away.

The programs for A324689, there is no canonical definition to state claims against.
-/

/-! ## A324689.P3638273187258778045

`eq[0, A324674(n)]`
-/

namespace A324689.P3638273187258778045
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324674 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A324689.P3638273187258778045

/-! ## A324689.P12160122014763760874

`eq[0, A324677(n)]`
-/

namespace A324689.P12160122014763760874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324677 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A324689.P12160122014763760874

/-! ## A324689.P16450233029950133246

`eq[0, A324680(n)]`
-/

namespace A324689.P16450233029950133246
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324680 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A324689.P16450233029950133246

/-! ## A324689.P15010088006944906611

`lt[A324677(A028310(n)), 1]`
-/

namespace A324689.P15010088006944906611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324677 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A324689.P15010088006944906611

/-! ## A324689.P9697621260115815121

`lt[A001221(A324677(n)+1), 1]`
-/

namespace A324689.P9697621260115815121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A324677 n + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A324689.P9697621260115815121

/-! ## A324689.P15669613350671253072

`lt[A000005(A324677(n)+1), 2]`
-/

namespace A324689.P15669613350671253072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A324677 n + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A324689.P15669613350671253072

/-!
# A324690: List of all starting positions for which all moves away from zero, if any, occur at negative positions, according to the following rules. On the k-th step (k=1,2,3,...) move a distance of k in the direction of zero. If the number landed on has been landed on before, move a distance of k away.

The programs for A324690, there is no canonical definition to state claims against.
-/

/-! ## A324690.P3943286283767990747

`∪[∑[n], A324691(n)]`
-/

namespace A324690.P3943286283767990747
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324691 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A324690.P3943286283767990747

/-! ## A324690.P15823883171497444029

`eq[0, A324687(n)]`
-/

namespace A324690.P15823883171497444029
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A324690.P15823883171497444029

/-! ## A324690.P16823289380918724961

`eq[A324663(n), A324686(n)]`
-/

namespace A324690.P16823289380918724961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324663 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324686 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A324690.P16823289380918724961

/-!
# A324691: List of all starting positions for which all moves away from zero occur at negative positions, and at least one such move occurs, according to the following rules. On the k-th step (k=1,2,3,...) move a distance of k in the direction of zero. If the number landed on has been landed on before, move a distance of k away.

The programs for A324691, there is no canonical definition to state claims against.
-/

/-! ## A324691.P5034059142738119898

`filter[A324690(n+1), A123110(#)]`
-/

namespace A324691.P5034059142738119898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324690 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A123110 (f1 j).toNat = 1) n)

end

end A324691.P5034059142738119898

/-! ## A324691.P9211869336140803861

`∩[comp[∑[n]], A324690(n)]`
-/

namespace A324691.P9211869336140803861
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324690 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A324691.P9211869336140803861

/-! ## A324691.P11356415535312685166

`eq[A010054(n), A324687(n)]`
-/

namespace A324691.P11356415535312685166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A324691.P11356415535312685166

/-! ## A324691.P8907702946224430509

`eq[A010816(n), A324687(n)]`
-/

namespace A324691.P8907702946224430509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010816 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A324691.P8907702946224430509

/-! ## A324691.P8171264682049604042

`eq[A073423(n), A324687(n)]`
-/

namespace A324691.P8171264682049604042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073423 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A324691.P8171264682049604042

/-! ## A324691.P3579076062991711317

`eq[A089799(n), A324687(n)]`
-/

namespace A324691.P3579076062991711317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089799 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A324691.P3579076062991711317

/-! ## A324691.P18064333017685010731

`eq[A089812(n), A324687(n)]`
-/

namespace A324691.P18064333017685010731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089812 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A324691.P18064333017685010731

/-! ## A324691.P14264362351197152164

`eq[A106459(n), A324687(n)]`
-/

namespace A324691.P14264362351197152164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106459 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A324691.P14264362351197152164

/-! ## A324691.P15541192420002601529

`eq[A133089(n), A324687(n)]`
-/

namespace A324691.P15541192420002601529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133089 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A324691.P15541192420002601529

/-! ## A324691.P15116259563277948887

`eq[A133988(n), A324687(n)]`
-/

namespace A324691.P15116259563277948887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133988 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A324691.P15116259563277948887

/-! ## A324691.P17210387916657659880

`eq[A143433(n), A324687(n)]`
-/

namespace A324691.P17210387916657659880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143433 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A324691.P17210387916657659880

/-! ## A324691.P12044607272416405176

`eq[A143434(n), A324687(n)]`
-/

namespace A324691.P12044607272416405176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143434 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A324691.P12044607272416405176

/-! ## A324691.P7172205626892008403

`eq[A178737(n), A324687(n)]`
-/

namespace A324691.P7172205626892008403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178737 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A324691.P7172205626892008403

/-! ## A324691.P18203786915563661108

`eq[A197870(n), A324687(n)]`
-/

namespace A324691.P18203786915563661108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197870 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A324691.P18203786915563661108

/-! ## A324691.P17799719035674453175

`eq[A198954(n), A324687(n)]`
-/

namespace A324691.P17799719035674453175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198954 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A324691.P17799719035674453175

/-! ## A324691.P1039715023333678204

`eq[A176890(n+1), A324687(n)]`
-/

namespace A324691.P1039715023333678204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176890 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A324691.P1039715023333678204

/-! ## A324691.P4509657765374353276

`eq[A176891(n+1), A324687(n)]`
-/

namespace A324691.P4509657765374353276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176891 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A324691.P4509657765374353276

/-! ## A324691.P1276890597766676948

`eq[A324687(n), A354059(n+1)]`
-/

namespace A324691.P1276890597766676948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354059 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A324691.P1276890597766676948

/-! ## A324691.P497554940195381205

`eq[A111983(n), A324687(n)]`
-/

namespace A324691.P497554940195381205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111983 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324687 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A324691.P497554940195381205

/-!
# A324692: a(n) = partial sums of A324672.

The programs for A324692, there is no canonical definition to state claims against.
-/

/-! ## A324692.P5079346544999417265

`∑[A324672(n-ceil(sin(n)²))]`
-/

namespace A324692.P5079346544999417265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324672 ((n : ℤ) - ⌈Real.sin (n : ℝ) ^ 2⌉).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A324692.P5079346544999417265

/-! ## A324692.P5764815232790987129

`∑[A324672(floor(acot(n)+n)-1)]`
-/

namespace A324692.P5764815232790987129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324672 (⌊SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌋ - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A324692.P5764815232790987129

/-! ## A324692.P16538491738604117450

`A324672(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A324692.P16538491738604117450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A324672 (n - 1) + a (n - 1)

end

end A324692.P16538491738604117450

/-! ## A324692.P9543933995237720470

`∑[A324672(round(sqrt(n²+1))-1)]`
-/

namespace A324692.P9543933995237720470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324672 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ)) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A324692.P9543933995237720470

/-! ## A324692.P9880866336529450921

`∑[A324672(n)]-A324672(n)`
-/

namespace A324692.P9880866336529450921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324672 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A324672 n

end

end A324692.P9880866336529450921

/-!
# A324693: Number of simple graphs on n unlabeled nodes with minimum degree exactly 1.

The programs for A324693, there is no canonical definition to state claims against.
-/

/-! ## A324693.P17203997315911220316

`A002494(n+1)-A261919(n+1)`
-/

namespace A324693.P17203997315911220316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002494 (n + 1) - A261919 (n + 1)

end

end A324693.P17203997315911220316

/-! ## A324693.P9504901588837906210

`Δ[A141580(round(sqrt(n²+1)))]`
-/

namespace A324693.P9504901588837906210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141580 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A324693.P9504901588837906210

/-! ## A324693.P13449486040459051675

`Δ[A000088(n)-A004110(n)]`
-/

namespace A324693.P13449486040459051675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000088 n - A004110 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A324693.P13449486040459051675

/-! ## A324693.P14710839748028981455

`Δ[A000088(n)-∑[A261919(n)]]`
-/

namespace A324693.P14710839748028981455
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261919 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000088 n - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A324693.P14710839748028981455

/-! ## A324693.P3135011552969417225

`Δ[A000088(n)-A327371(∑[n])]`
-/

namespace A324693.P3135011552969417225
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000088 n - A327371 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A324693.P3135011552969417225

/-!
# A324694: Lexicographically earliest sequence of positive integers divisible by prime(m) for some m not already in the sequence.

The programs for A324694, there is no canonical definition to state claims against.
-/

/-! ## A324694.P3556756793529125899

`comp[A324695(1+n)-1]+1`
-/

namespace A324694.P3556756793529125899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324695 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A324694.P3556756793529125899

/-! ## A324694.P2906362319661234953

`eq[0, A184160(1+n)%2]+1`
-/

namespace A324694.P2906362319661234953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A184160 (1 + n)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A324694.P2906362319661234953

/-! ## A324694.P7513139928187729527

`eq[2, gcd(2, A184160(n+1))]+1`
-/

namespace A324694.P7513139928187729527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A184160 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A324694.P7513139928187729527

/-! ## A324694.P12407428802430469208

`lt[23, a(A184160(n)%2)²]` with `a(0)=5, a(1)=2`
-/

namespace A324694.P12407428802430469208
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  23

def f2 : ℕ → ℕ := SequenceMachineLib.rec [5, 2] fun n f2 =>
  f2 (Int.tmod (A184160 n) 2).toNat ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A324694.P12407428802430469208

/-! ## A324694.P1202795193471453102

`lt[A184160(round(sqrt(n²+1)))%2, 1]`
-/

namespace A324694.P1202795193471453102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A184160 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A324694.P1202795193471453102

/-! ## A324694.P10995677535587511693

`eq[0, A184160(n^ceil(sin(n)²))%2]`
-/

namespace A324694.P10995677535587511693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A184160 (SequenceMachineLib.roundAway ((n : ℚ) ^ (⌈Real.sin (n : ℝ) ^ 2⌉ : ℤ))).toNat) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A324694.P10995677535587511693

/-! ## A324694.P13284152366620482615

`eq[0, A184160(floor(2/acot(n))-n)%2]`
-/

namespace A324694.P13284152366620482615
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A184160 (⌊2 / SequenceMachineLib.acot (n : ℝ)⌋ - (n : ℤ)).toNat) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A324694.P13284152366620482615

/-! ## A324694.P15942930905833797981

`comp[A023443(A324695(n+1))]+1`
-/

namespace A324694.P15942930905833797981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A324695 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A324694.P15942930905833797981

/-! ## A324694.P18404717111549763966

`eq[0, A184160(2*n/a(and(1, n-1)))%2]` with `a(0)=2`
-/

namespace A324694.P18404717111549763966
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  Int.tmod (A184160 (SequenceMachineLib.roundAway ((2 * n : ℚ) / (f2 (Int.land 1 ((n : ℤ) - 1)).toNat : ℚ))).toNat) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A324694.P18404717111549763966

/-!
# A324695: Lexicographically earliest sequence of positive integers whose prime indices are not already in the sequence.

The programs for A324695, there is no canonical definition to state claims against.
-/

/-! ## A324695.P8097998070023665358

`comp[A324694(n+1)-1]+1`
-/

namespace A324695.P8097998070023665358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324694 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A324695.P8097998070023665358

/-! ## A324695.P14755835438197146574

`lt[0, A184160(n+1)%2]+1`
-/

namespace A324695.P14755835438197146574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A184160 (n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A324695.P14755835438197146574

/-! ## A324695.P15244864396095323765

`eq[1, A184160(1+n)%2]+1`
-/

namespace A324695.P15244864396095323765
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A184160 (1 + n)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A324695.P15244864396095323765

/-! ## A324695.P6199678257162354687

`eq[1, a(A184160(n)%2)²]` with `a(0)=0, a(1)=1`
-/

namespace A324695.P6199678257162354687
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  f2 (Int.tmod (A184160 n) 2).toNat ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A324695.P6199678257162354687

/-! ## A324695.P8270250553873727643

`filter[2*n+1, A184160(#)%2]`
-/

namespace A324695.P8270250553873727643
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (A184160 (f1 j)) 2 = 1) n)

end

end A324695.P8270250553873727643

/-! ## A324695.P11890076589799578957

`eq[1, A184160(abs(xor(n, -2)))%2]`
-/

namespace A324695.P11890076589799578957
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A184160 |Int.xor (n : ℤ) (-2)|.toNat) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A324695.P11890076589799578957

/-! ## A324695.P18079284987121033454

`eq[1, A184160(-xor(n, -2))%2]`
-/

namespace A324695.P18079284987121033454
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A184160 (-Int.xor (n : ℤ) (-2)).toNat) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A324695.P18079284987121033454

/-! ## A324695.P6230519995006747841

`comp[n+1-A184160(n+2)%2]+1`
-/

namespace A324695.P6230519995006747841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - Int.tmod (A184160 (n + 2)) 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A324695.P6230519995006747841

/-! ## A324695.P2038626370890677527

`eq[1, A040001(A184160(n+1))]+1`
-/

namespace A324695.P2038626370890677527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A184160 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A324695.P2038626370890677527

/-! ## A324695.P5115461494567969223

`eq[1, A000034(A184160(n+1)+1)]+1`
-/

namespace A324695.P5115461494567969223
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A184160 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A324695.P5115461494567969223

/-! ## A324695.P1762501106755472688

`eq[2, A020639(A184160(n+1)+1)]+1`
-/

namespace A324695.P1762501106755472688
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A184160 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A324695.P1762501106755472688

/-!
# A324696: Lexicographically earliest sequence containing 1 and all numbers divisible by prime(m) for some m not already in the sequence.

The programs for A324696, there is no canonical definition to state claims against.
-/

/-! ## A324696.P11767908560942315177

`comp[A304360(1+n)-1]+1`
-/

namespace A324696.P11767908560942315177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304360 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A324696.P11767908560942315177

/-! ## A324696.P16263102814329234189

`comp[A317963(n)+a(n-1)]+1` with `a(0)=1`
-/

namespace A324696.P16263102814329234189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A317963 n + f1 (n - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A324696.P16263102814329234189

/-! ## A324696.P3316721712990308718

`comp[∑[A317963(abs(1-n)+1)]]+1`
-/

namespace A324696.P3316721712990308718
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317963 (|1 - (n : ℤ)| + 1).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A324696.P3316721712990308718

/-! ## A324696.P15088310859255248811

`comp[∑[A317963(C(3, n²)+n)]-1]+1`
-/

namespace A324696.P15088310859255248811
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317963 (Nat.choose 3 (n ^ 2) + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A324696.P15088310859255248811

/-! ## A324696.P9295771589617849948

`A000720(A317964(n+1))`
-/

namespace A324696.P9295771589617849948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A317964 (n + 1)).toNat

end

end A324696.P9295771589617849948

/-! ## A324696.P3559364575636125254

`record[A003963(A304360(n+1))]`
-/

namespace A324696.P3559364575636125254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A304360 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A324696.P3559364575636125254

/-! ## A324696.P5244308636402772827

`A003963(p?[A304360(n+1)])`
-/

namespace A324696.P5244308636402772827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304360 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A324696.P5244308636402772827

/-! ## A324696.P15032705296232561227

`A026238(p?[A304360(n+1)])`
-/

namespace A324696.P15032705296232561227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304360 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026238 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A324696.P15032705296232561227

/-!
# A324697: Lexicographically earliest sequence of positive integers > 1 that are prime or whose prime indices already belong to the sequence.

The programs for A324697, there is no canonical definition to state claims against.
-/

/-! ## A324697.P5166421589694419870

`comp[A324705(1+n)-1]+1`
-/

namespace A324697.P5166421589694419870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324705 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A324697.P5166421589694419870

/-! ## A324697.P4697990580787496026

`eq[char[A324705(n+1)], A151909(n)]`
-/

namespace A324697.P4697990580787496026
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324705 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151909 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A324697.P4697990580787496026

/-! ## A324697.P10931616927902623587

`eq[char[A324705(n+1)], A151933(n)]`
-/

namespace A324697.P10931616927902623587
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324705 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A324697.P10931616927902623587

/-! ## A324697.P5518718474202121297

`A293754(eq[(-1)^val(n+1, 2), A293895(n+1)])`
-/

namespace A324697.P5518718474202121297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ SequenceMachineLib.valuation (n + 1) 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293895 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293754 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A324697.P5518718474202121297

/-! ## A324697.P1807051151444305514

`A227386(A140487(n+1))`
-/

namespace A324697.P1807051151444305514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227386 (A140487 (n + 1)).toNat

end

end A324697.P1807051151444305514

/-!
# A324698: Lexicographically earliest sequence containing 2 and all numbers > 1 whose prime indices already belong to the sequence.

The programs for A324698, there is no canonical definition to state claims against.
-/

/-! ## A324698.P11961837537031509308

`comp[A324704(n+1)-1]+1`
-/

namespace A324698.P11961837537031509308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324704 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A324698.P11961837537031509308

/-! ## A324698.P2145964312322299746

`comp[A023443(A324704(n+1))]+1`
-/

namespace A324698.P2145964312322299746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A324704 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A324698.P2145964312322299746

/-! ## A324698.P9771920859259536625

`eq[char[A324704(n+1)], A000038(n)]`
-/

namespace A324698.P9771920859259536625
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324704 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A324698.P9771920859259536625

/-! ## A324698.P12261526914442216051

`∩[comp[A324704(n+1)], A353866(n+1)]`
-/

namespace A324698.P12261526914442216051
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324704 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353866 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f3 j = (x : ℤ)) n

end

end A324698.P12261526914442216051

/-! ## A324698.P9482513254313167568

`comp[∪[A062850(n+1), A324704(n+1)]]`
-/

namespace A324698.P9482513254313167568
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062850 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324704 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A324698.P9482513254313167568

/-!
# A324699: Lexicographically earliest sequence of positive integers whose prime indices minus 1 already belong to the sequence.

The programs for A324699, there is no canonical definition to state claims against.
-/

/-! ## A324699.P1082162770789110969

`A306719(n+1)-1`
-/

namespace A324699.P1082162770789110969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306719 (n + 1) - 1

end

end A324699.P1082162770789110969

/-! ## A324699.P5379150707097371728

`abs(1-A306719(Δ[n²]-n))`
-/

namespace A324699.P5379150707097371728
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A306719 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat|

end

end A324699.P5379150707097371728

/-! ## A324699.P5956666337337718693

`A014681(A306719(n+1))`
-/

namespace A324699.P5956666337337718693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (A306719 (n + 1)).toNat

end

end A324699.P5956666337337718693

/-! ## A324699.P5807250179152932357

`record[A306719(A100727(n))-1]`
-/

namespace A324699.P5807250179152932357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306719 (A100727 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A324699.P5807250179152932357

/-! ## A324699.P12164533716603705296

`record[A306719(A126759(n))-1]`
-/

namespace A324699.P12164533716603705296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306719 (A126759 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A324699.P12164533716603705296

/-! ## A324699.P10341740318341026310

`record[A306719(A133310(n))-1]`
-/

namespace A324699.P10341740318341026310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306719 (A133310 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A324699.P10341740318341026310

/-! ## A324699.P17718048802383876611

`record[A306719(A290094(n))-1]`
-/

namespace A324699.P17718048802383876611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306719 (A290094 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A324699.P17718048802383876611

/-! ## A324699.P16183359253531704229

`A023444(A306719(n+1)+1)`
-/

namespace A324699.P16183359253531704229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A306719 (n + 1) + 1).toNat

end

end A324699.P16183359253531704229

