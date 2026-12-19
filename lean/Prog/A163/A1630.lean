import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C007
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C001
import Seq.B009.C000
import Seq.B010.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C007
import Seq.Opaque.C009
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C019
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A163000: Count of integers x in [0,n] satisfying A000120(x) + A000120(n-x) = A000120(n) + 1.

The programs for A163000, the canonical program `A163000.P3772778499121085452` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163000 has offset 0).

The definition of A163000 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A163000.P12277005147463920304

`A033264(n)*2^(A000120(n)-1)`
-/

namespace A163000.P12277005147463920304
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033264 n : ℚ) * (2 : ℚ) ^ (A000120 n - 1 : ℤ)

end

end A163000.P12277005147463920304

namespace A163000

/-- `A033264(n)*2^(A000120(n)-1)` -/
def P12277005147463920304.Spec : Prop :=
  ∀ n, P12277005147463920304.a n = (A163000 n : ℚ)

end A163000

/-! ## A163000.P12865109345844307615

`A382723(n)-A001316(n)`
-/

namespace A163000.P12865109345844307615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382723 n - A001316 n

end

end A163000.P12865109345844307615

namespace A163000

/-- `A382723(n)-A001316(n)` -/
def P12865109345844307615.Spec : Prop :=
  ∀ n, P12865109345844307615.a n = A163000 n

end A163000

/-! ## A163000.P12811262323093407376

`A382723(n)-sqrt(A102376(n))`
-/

namespace A163000.P12811262323093407376
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A382723 n : ℝ) - Real.sqrt (A102376 n : ℝ)

end

end A163000.P12811262323093407376

namespace A163000

/-- `A382723(n)-sqrt(A102376(n))` -/
def P12811262323093407376.Spec : Prop :=
  ∀ n, P12811262323093407376.a n = (A163000 n : ℝ)

end A163000

/-! ## A163000.P16412655690824701635

`A382723(n)-Δ[A006046(n)]`
-/

namespace A163000.P16412655690824701635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006046 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382723 n - (f1 (n + 1) - f1 n)

end

end A163000.P16412655690824701635

namespace A163000

/-- `A382723(n)-Δ[A006046(n)]` -/
def P16412655690824701635.Spec : Prop :=
  ∀ n, P16412655690824701635.a n = A163000 n

end A163000

/-! ## A163000.P17849608784616134306

`A382723(n)-(A038573(n)+1)`
-/

namespace A163000.P17849608784616134306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382723 n - (A038573 n + 1)

end

end A163000.P17849608784616134306

namespace A163000

/-- `A382723(n)-(A038573(n)+1)` -/
def P17849608784616134306.Spec : Prop :=
  ∀ n, P17849608784616134306.a n = A163000 n

end A163000

/-! ## A163000.P17737984870343291856

`A382723(n)-A060632(2*n)`
-/

namespace A163000.P17737984870343291856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382723 n - A060632 (2 * n)

end

end A163000.P17737984870343291856

namespace A163000

/-- `A382723(n)-A060632(2*n)` -/
def P17737984870343291856.Spec : Prop :=
  ∀ n, P17737984870343291856.a n = A163000 n

end A163000

/-! ## A163000.P15192109187235591797

`A382723(n)-A117973(n)/2`
-/

namespace A163000.P15192109187235591797
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A382723 n : ℚ) - (A117973 n : ℚ) / 2

end

end A163000.P15192109187235591797

namespace A163000

/-- `A382723(n)-A117973(n)/2` -/
def P15192109187235591797.Spec : Prop :=
  ∀ n, P15192109187235591797.a n = (A163000 n : ℚ)

end A163000

/-! ## A163000.P6621526114887340096

`A001316(n)*A033264(n)/2`
-/

namespace A163000.P6621526114887340096
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001316 n * A033264 n : ℚ) / 2

end

end A163000.P6621526114887340096

namespace A163000

/-- `A001316(n)*A033264(n)/2` -/
def P6621526114887340096.Spec : Prop :=
  ∀ n, P6621526114887340096.a n = (A163000 n : ℚ)

end A163000

/-! ## A163000.P3772778499121085452

`A004526(A001316(n)*A087116(n))`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A163000

/-- `A004526(A001316(n)*A087116(n))` -/
def P3772778499121085452.Spec : Prop :=
  ∀ n, P3772778499121085452.a n = A163000 n

theorem P3772778499121085452.correct : P3772778499121085452.Spec := by
  intro n
  simp only [A163000]

end A163000

/-! ## A163000.P564070773295597209

`A025480(A001316(n)*A087116(n))`
-/

namespace A163000.P564070773295597209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A001316 n * A087116 n).toNat

end

end A163000.P564070773295597209

namespace A163000

/-- `A025480(A001316(n)*A087116(n))` -/
def P564070773295597209.Spec : Prop :=
  ∀ n, P564070773295597209.a n = A163000 n

end A163000

/-! ## A163000.P6182804936837065231

`A087116(n)*A110654(A038573(n))`
-/

namespace A163000.P6182804936837065231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087116 n * A110654 (A038573 n).toNat

end

end A163000.P6182804936837065231

namespace A163000

/-- `A087116(n)*A110654(A038573(n))` -/
def P6182804936837065231.Spec : Prop :=
  ∀ n, P6182804936837065231.a n = A163000 n

end A163000

/-! ## A163000.P14095550277773379931

`A048967(n)-A249732(n)`
-/

namespace A163000.P14095550277773379931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048967 n - A249732 n

end

end A163000.P14095550277773379931

namespace A163000

/-- `A048967(n)-A249732(n)` -/
def P14095550277773379931.Spec : Prop :=
  ∀ n, P14095550277773379931.a n = A163000 n

/-- Found by the tactic `unfold_references`. -/
theorem P14095550277773379931.correct : P14095550277773379931.Spec := by
  intro n
  simp only [A163000, Nat.add_sub_cancel, A163000.P14095550277773379931.a, A163000.P3772778499121085452.a, A001316, A001316.P6434973587264609955.f1, A001316.P6434973587264609955.a, A004526, A004526.P10084182425416171735.a, A048967, A048967.P3595347913858362397.a, A087116, A087116.P11350810953562711327.f1, A087116.P11350810953562711327.a, A249732, A249732.P18279508953089269777.a, A000120, A000120.P2816527436160941581.a, A069010, A069010.P14932719103722593844.a, A219843, A219843.P18379057056590791838.a, A000225, A000225.P6535533121115206393.a, A001317, A001317.P8261653114070389448.a, A005187, A005187.P3874015513960485494.a, A005811, A005811.P8696411420205566785.a, A003188, A003188.P10544524695508875182.a, A048724, A048724.P638821554898421701.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A163000

/-! ## A163000.P13751262646552659956

`A087116(2*n+1)/2*A001316(n)`
-/

namespace A163000.P13751262646552659956
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087116 (2 * n + 1) : ℚ) / 2 * (A001316 n : ℚ)

end

end A163000.P13751262646552659956

namespace A163000

/-- `A087116(2*n+1)/2*A001316(n)` -/
def P13751262646552659956.Spec : Prop :=
  ∀ n, P13751262646552659956.a n = (A163000 n : ℚ)

end A163000

/-! ## A163000.P6536771050887647558

`A000010(A001316(n))*A037800(2*n+1)`
-/

namespace A163000.P6536771050887647558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A001316 n).toNat * A037800 (2 * n + 1)

end

end A163000.P6536771050887647558

namespace A163000

/-- `A000010(A001316(n))*A037800(2*n+1)` -/
def P6536771050887647558.Spec : Prop :=
  ∀ n, P6536771050887647558.a n = A163000 n

end A163000

/-!
# A163002: Number of n X n binary arrays with all 1s connected and a path of 1s from upper left corner to lower right corner.

The programs for A163002, there is no canonical definition to state claims against.
-/

/-! ## A163002.P14938662585500526762

`A359573(4*∑[n]+1)`
-/

namespace A163002.P14938662585500526762
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359573 (4 * (∑ j ∈ Finset.range (n + 1), f1 j) + 1)

end

end A163002.P14938662585500526762

/-! ## A163002.P10947889550252478600

`record[A359573(Δ[A235355(n)])]`
-/

namespace A163002.P10947889550252478600
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359573 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163002.P10947889550252478600

/-! ## A163002.P4419090970194728064

`record[A359573(A330613(n+1))]`
-/

namespace A163002.P4419090970194728064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359573 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163002.P4419090970194728064

/-! ## A163002.P14664255519534947092

`record[gcd(A003987(n), A359573(n+1))]`
-/

namespace A163002.P14664255519534947092
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A359573 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163002.P14664255519534947092

/-!
# A163003: Number of n X 3 binary arrays with all 1s connected and a path of 1s from upper left corner to lower right corner.

The programs for A163003, the canonical program `A163003.P1090502094534011196` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163003 has offset 1).

The definition of A163003 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 142 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A163003.P1090502094534011196

`ogf((1-2x^2-x^5)/(1-8x+17x^2-10x^3-6x^4+14x^5-7x^6-6x^7+x^8))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163003

/-- `ogf((1-2x^2-x^5)/(1-8x+17x^2-10x^3-6x^4+14x^5-7x^6-6x^7+x^8))` -/
def P1090502094534011196.Spec : Prop :=
  ∀ n, P1090502094534011196.a n = A163003 (n + 1)

theorem P1090502094534011196.correct : P1090502094534011196.Spec := by
  intro n
  simp only [A163003, Nat.add_sub_cancel]

end A163003

/-! ## A163003.P14128731156544248595

`A359573(∑[a(n-1)+1])` with `a(0)=6, a(1)=3`
-/

namespace A163003.P14128731156544248595
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [6, 3] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359573 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A163003.P14128731156544248595

namespace A163003

/-- `A359573(∑[a(n-1)+1])` -/
def P14128731156544248595.Spec : Prop :=
  ∀ n, P14128731156544248595.a n = A163003 (n + 1)

end A163003

/-!
# A163004: Number of n X 4 binary arrays with all 1s connected and a path of 1s from upper left corner to lower right corner.

The programs for A163004, there is no canonical definition to state claims against.
-/

/-! ## A163004.P2101407585964506533

`A359573(A141214(n+1))`
-/

namespace A163004.P2101407585964506533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359573 (A141214 (n + 1)).toNat

end

end A163004.P2101407585964506533

/-!
# A163005: Number of n X 5 binary arrays with all 1s connected and a path of 1s from upper left corner to lower right corner.

The programs for A163005, there is no canonical definition to state claims against.
-/

/-! ## A163005.P9185174410009113974

`A359573(A374005(n+1))`
-/

namespace A163005.P9185174410009113974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359573 (A374005 (n + 1)).toNat

end

end A163005.P9185174410009113974

/-!
# A163006: Number of n X 6 binary arrays with all 1's connected and a path of 1's from upper left corner to lower right corner.

The programs for A163006, there is no canonical definition to state claims against.
-/

/-! ## A163006.P5259930946760683157

`A359573(A374007(n+1))`
-/

namespace A163006.P5259930946760683157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359573 (A374007 (n + 1)).toNat

end

end A163006.P5259930946760683157

/-!
# A163007: Number of n X 7 binary arrays with all 1s connected and a path of 1s from upper left corner to lower right corner.

The programs for A163007, there is no canonical definition to state claims against.
-/

/-! ## A163007.P1614948536147698316

`A359573(A374008(n+1))`
-/

namespace A163007.P1614948536147698316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359573 (A374008 (n + 1)).toNat

end

end A163007.P1614948536147698316

/-!
# A163008: Number of n X 8 binary arrays with all 1s connected and a path of 1s from upper left corner to lower right corner.

The programs for A163008, there is no canonical definition to state claims against.
-/

/-! ## A163008.P8489250405028452419

`A359573(A374009(n+1))`
-/

namespace A163008.P8489250405028452419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359573 (A374009 (n + 1)).toNat

end

end A163008.P8489250405028452419

/-!
# A163009: Number of n X 9 binary arrays with all 1s connected and a path of 1s from upper left corner to lower right corner.

The programs for A163009, there is no canonical definition to state claims against.
-/

/-! ## A163009.P17639271312534692973

`A359573(A374010(n+1))`
-/

namespace A163009.P17639271312534692973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359573 (A374010 (n + 1)).toNat

end

end A163009.P17639271312534692973

/-!
# A163010: Number of n X 10 binary arrays with all 1s connected and a path of 1s from upper left corner to lower right corner.

The programs for A163010, there is no canonical definition to state claims against.
-/

/-! ## A163010.P16569237781946474926

`A359573(A374011(n+1))`
-/

namespace A163010.P16569237781946474926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359573 (A374011 (n + 1)).toNat

end

end A163010.P16569237781946474926

/-!
# A163011: Number of n X n binary arrays with all 1s connected and a path of 1s from top row to lower right corner.

The programs for A163011, there is no canonical definition to state claims against.
-/

/-! ## A163011.P12176579589187231364

`A391489(4*∑[n]+1)`
-/

namespace A163011.P12176579589187231364
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391489 (4 * (∑ j ∈ Finset.range (n + 1), f1 j) + 1)

end

end A163011.P12176579589187231364

/-! ## A163011.P13267487820873055944

`record[gcd(A391489(n+1), A141692(n))]`
-/

namespace A163011.P13267487820873055944
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A391489 (n + 1)) (A141692 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163011.P13267487820873055944

/-!
# A163012: Number of n X 3 binary arrays with all 1s connected and a path of 1s from top row to lower right corner.

The programs for A163012, the canonical program `A163012.P17353239689361348944` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163012 has offset 1).

The definition of A163012 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163012.P17353239689361348944

`ogf((3-5x+3x^2-6x^4+x^5)/(1-7x+11x^2-6x^3-x^4+7x^5-x^6))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163012

/-- `ogf((3-5x+3x^2-6x^4+x^5)/(1-7x+11x^2-6x^3-x^4+7x^5-x^6))` -/
def P17353239689361348944.Spec : Prop :=
  ∀ n, P17353239689361348944.a n = A163012 (n + 1)

theorem P17353239689361348944.correct : P17353239689361348944.Spec := by
  intro n
  simp only [A163012, Nat.add_sub_cancel]

end A163012

/-! ## A163012.P4268531119167831786

`A391489(∑[n+3]+1)`
-/

namespace A163012.P4268531119167831786
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391489 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A163012.P4268531119167831786

namespace A163012

/-- `A391489(∑[n+3]+1)` -/
def P4268531119167831786.Spec : Prop :=
  ∀ n, P4268531119167831786.a n = A163012 (n + 1)

end A163012

/-!
# A163013: Number of n X 4 binary arrays with all 1s connected and a path of 1s from top row to lower right corner.

The programs for A163013, the canonical program `A163013.P9772166403647188296` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163013 has offset 1).

The definition of A163013 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163013.P9772166403647188296

`ogf((4-16x+45x^2-51x^3-114x^4+157x^5-22x^6-116x^7-18x^8-59x^9+13x^10+x^11)/(1-15x+59x^2-97x^3+19x^4+210x^5-222x^6-22x^7+113x^8-7x^9+71x^10-13x^11-x^12))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163013

/-- `ogf((4-16x+45x^2-51x^3-114x^4+157x^5-22x^6-116x^7-18x^8-59x^9+13x^10+x^11)/(1-15x+59x^2-97x^3+19x^4+210x^5-222x^6-22x^7+113x^8-7x^9+71x^10-13x^11-x^12))` -/
def P9772166403647188296.Spec : Prop :=
  ∀ n, P9772166403647188296.a n = A163013 (n + 1)

theorem P9772166403647188296.correct : P9772166403647188296.Spec := by
  intro n
  simp only [A163013, Nat.add_sub_cancel]

end A163013

/-! ## A163013.P5292624917118846616

`A391489(A141214(n+1))`
-/

namespace A163013.P5292624917118846616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391489 (A141214 (n + 1)).toNat

end

end A163013.P5292624917118846616

namespace A163013

/-- `A391489(A141214(n+1))` -/
def P5292624917118846616.Spec : Prop :=
  ∀ n, P5292624917118846616.a n = A163013 (n + 1)

end A163013

/-!
# A163014: Number of n X 5 binary arrays with all 1s connected and a path of 1s from top row to lower right corner.

The programs for A163014, there is no canonical definition to state claims against.
-/

/-! ## A163014.P16187747115378477916

`A391489(C(n+5, 2)+n+1)`
-/

namespace A163014.P16187747115378477916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391489 (Nat.choose (n + 5) 2 + (n + 1))

end

end A163014.P16187747115378477916

/-!
# A163015: Number of n X 6 binary arrays with all 1s connected and a path of 1s from top row to lower right corner.

The programs for A163015, there is no canonical definition to state claims against.
-/

/-! ## A163015.P6705738578623032142

`A391489(A055999(n+3)+1)`
-/

namespace A163015.P6705738578623032142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391489 (A055999 (n + 3) + 1).toNat

end

end A163015.P6705738578623032142

/-!
# A163016: Number of n X 7 binary arrays with all 1's connected and a path of 1's from top row to lower right corner.

The programs for A163016, there is no canonical definition to state claims against.
-/

/-! ## A163016.P17851732740542836121

`A391489(A055999(n+4))`
-/

namespace A163016.P17851732740542836121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391489 (A055999 (n + 4)).toNat

end

end A163016.P17851732740542836121

/-!
# A163020: Number of nX3 binary arrays with all 1s connected and a path of 1s from left column to lower right corner.

The programs for A163020, the canonical program `A163020.P13601118547369732066` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163020 has offset 1).

The definition of A163020 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163020.P13601118547369732066

`ogf((1+2x-5x^2-x^4-x^6)/(1-10x+33x^2-45x^3+21x^4+15x^5-29x^6+9x^7+6x^8-x^9))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163020

/-- `ogf((1+2x-5x^2-x^4-x^6)/(1-10x+33x^2-45x^3+21x^4+15x^5-29x^6+9x^7+6x^8-x^9))` -/
def P13601118547369732066.Spec : Prop :=
  ∀ n, P13601118547369732066.a n = A163020 (n + 1)

theorem P13601118547369732066.correct : P13601118547369732066.Spec := by
  intro n
  simp only [A163020, Nat.add_sub_cancel]

end A163020

/-! ## A163020.P1751204104129152994

`A391489(A167614(n+1))`
-/

namespace A163020.P1751204104129152994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391489 (A167614 (n + 1)).toNat

end

end A163020.P1751204104129152994

namespace A163020

/-- `A391489(A167614(n+1))` -/
def P1751204104129152994.Spec : Prop :=
  ∀ n, P1751204104129152994.a n = A163020 (n + 1)

end A163020

/-!
# A163021: Number of n X 4 binary arrays with all 1's connected and a path of 1's from left column to lower right corner.

The programs for A163021, the canonical program `A163021.P6936551068419588458` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163021 has offset 1).

The definition of A163021 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A163021.P6936551068419588458

`∑[A163013(n+1)-A163012(n+1)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A163021

/-- `∑[A163013(n+1)-A163012(n+1)]` -/
def P6936551068419588458.Spec : Prop :=
  ∀ n, P6936551068419588458.a n = A163021 (n + 1)

theorem P6936551068419588458.correct : P6936551068419588458.Spec := by
  intro n
  simp only [A163021, Nat.add_sub_cancel]

end A163021

/-! ## A163021.P10928438585293278338

`A391489(C(n+5, 2)-n)`
-/

namespace A163021.P10928438585293278338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391489 (Nat.choose (n + 5) 2 - n)

end

end A163021.P10928438585293278338

namespace A163021

/-- `A391489(C(n+5, 2)-n)` -/
def P10928438585293278338.Spec : Prop :=
  ∀ n, P10928438585293278338.a n = A163021 (n + 1)

end A163021

/-!
# A163022: Number of n X 5 binary arrays with all 1's connected and a path of 1's from left column to lower right corner.

The programs for A163022, there is no canonical definition to state claims against.
-/

/-! ## A163022.P9239107797629308982

`A391489(A167499(n+3))`
-/

namespace A163022.P9239107797629308982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391489 (A167499 (n + 3)).toNat

end

end A163022.P9239107797629308982

/-! ## A163022.P9253994640732118879

`∑[A163014(n+1)-A163013(n+1)]`
-/

namespace A163022.P9253994640732118879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163014 (n + 1) - A163013 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163022.P9253994640732118879

/-! ## A163022.P18150867727613671937

`∑[A163014(n+1)-A391489(A141214(n+1))]`
-/

namespace A163022.P18150867727613671937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163014 (n + 1) - A391489 (A141214 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163022.P18150867727613671937

/-!
# A163023: Number of n X 6 binary arrays with all 1s connected and a path of 1s from left column to lower right corner.

The programs for A163023, there is no canonical definition to state claims against.
-/

/-! ## A163023.P3893634925881342413

`∑[A163015(1+n)-A163014(n+1)]`
-/

namespace A163023.P3893634925881342413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163015 (1 + n) - A163014 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163023.P3893634925881342413

/-! ## A163023.P4750511704350121541

`∑[A163015(n+1)-A391489(C(n+5, 2)+n+1)]`
-/

namespace A163023.P4750511704350121541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163015 (n + 1) - A391489 (Nat.choose (n + 5) 2 + (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163023.P4750511704350121541

/-! ## A163023.P9380563772310705197

`∑[A163015(n+1)-A391489(A046691(n+3))]`
-/

namespace A163023.P9380563772310705197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163015 (n + 1) - A391489 (A046691 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163023.P9380563772310705197

/-! ## A163023.P12541351079135153787

`∑[A163015(n+1)-A391489(A055998(n+3)-1)]`
-/

namespace A163023.P12541351079135153787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163015 (n + 1) - A391489 (A055998 (n + 3) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163023.P12541351079135153787

/-! ## A163023.P5038616224549389771

`∑[A391489(A055999(n+3)+1)-A163014(n+1)]`
-/

namespace A163023.P5038616224549389771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391489 (A055999 (n + 3) + 1).toNat - A163014 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163023.P5038616224549389771

/-!
# A163024: Number of n X 7 binary arrays with all 1s connected and a path of 1s from left column to lower right corner.

The programs for A163024, there is no canonical definition to state claims against.
-/

/-! ## A163024.P16664232704341722395

`∑[A163016(n+1)-A163015(n+1)]`
-/

namespace A163024.P16664232704341722395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163016 (n + 1) - A163015 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163024.P16664232704341722395

/-! ## A163024.P2261404821270718038

`A391489(A056119(n)+28)`
-/

namespace A163024.P2261404821270718038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391489 (A056119 n + 28).toNat

end

end A163024.P2261404821270718038

/-!
# A163025: Number of n X 8 binary arrays with all 1s connected and a path of 1s from left column to lower right corner.

The programs for A163025, there is no canonical definition to state claims against.
-/

/-! ## A163025.P17195343512310914908

`∑[A163017(n+1)-A163016(n+1)]`
-/

namespace A163025.P17195343512310914908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163017 (n + 1) - A163016 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163025.P17195343512310914908

/-!
# A163026: Number of n X 9 binary arrays with all 1's connected and a path of 1's from left column to lower right corner.

The programs for A163026, there is no canonical definition to state claims against.
-/

/-! ## A163026.P16468727238309482051

`∑[A163018(n+1)-A163017(n+1)]`
-/

namespace A163026.P16468727238309482051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163018 (n + 1) - A163017 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163026.P16468727238309482051

/-!
# A163027: Number of n X 10 binary arrays with all 1s connected and a path of 1s from left column to lower right corner.

The programs for A163027, there is no canonical definition to state claims against.
-/

/-! ## A163027.P2777527409316476081

`∑[A163019(n+1)-A163018(n+1)]`
-/

namespace A163027.P2777527409316476081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163019 (n + 1) - A163018 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163027.P2777527409316476081

/-!
# A163028: Number of n X n binary arrays with all 1s connected and a path of 1s from the top row to the bottom row.

The programs for A163028, there is no canonical definition to state claims against.
-/

/-! ## A163028.P3619493887439999115

`A359574(∑[4*n]+1)`
-/

namespace A163028.P3619493887439999115
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359574 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A163028.P3619493887439999115

/-!
# A163029: Number of n X 3 binary arrays with all 1's connected and a path of 1's from top row to bottom row.

The programs for A163029, the canonical program `A163029.P5892679853239582805` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163029 has offset 1).

The definition of A163029 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163029.P5892679853239582805

`ogf((6-14x+14x^2-6x^3-8x^4+2x^5)/(1-7x+11x^2-6x^3-x^4+7x^5-x^6))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163029

/-- `ogf((6-14x+14x^2-6x^3-8x^4+2x^5)/(1-7x+11x^2-6x^3-x^4+7x^5-x^6))` -/
def P5892679853239582805.Spec : Prop :=
  ∀ n, P5892679853239582805.a n = A163029 (n + 1)

theorem P5892679853239582805.correct : P5892679853239582805.Spec := by
  intro n
  simp only [A163029, Nat.add_sub_cancel]

end A163029

/-! ## A163029.P531316216310851508

`A100227(2+n)+A034184(n+1)`
-/

namespace A163029.P531316216310851508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100227 (2 + n) + A034184 (n + 1)

end

end A163029.P531316216310851508

namespace A163029

/-- `A100227(2+n)+A034184(n+1)` -/
def P531316216310851508.Spec : Prop :=
  ∀ n, P531316216310851508.a n = A163029 (n + 1)

end A163029

/-! ## A163029.P4276854081840900700

`Δ[Δ[A059021(A057428(n)+n)]]`
-/

namespace A163029.P4276854081840900700
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059021 (A057428 n + (n : ℤ)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A163029.P4276854081840900700

namespace A163029

/-- `Δ[Δ[A059021(A057428(n)+n)]]` -/
def P4276854081840900700.Spec : Prop :=
  ∀ n, P4276854081840900700.a n = A163029 (n + 1)

end A163029

/-! ## A163029.P5273812677049800231

`Δ[Δ[A059021(A140106(2*n+1))]]`
-/

namespace A163029.P5273812677049800231
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059021 (A140106 (2 * n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A163029.P5273812677049800231

namespace A163029

/-- `Δ[Δ[A059021(A140106(2*n+1))]]` -/
def P5273812677049800231.Spec : Prop :=
  ∀ n, P5273812677049800231.a n = A163029 (n + 1)

end A163029

/-! ## A163029.P4584450709402894590

`Δ[Δ[A059021(A000007(n)-1+n)]]`
-/

namespace A163029.P4584450709402894590
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059021 (A000007 n - 1 + (n : ℤ)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A163029.P4584450709402894590

namespace A163029

/-- `Δ[Δ[A059021(A000007(n)-1+n)]]` -/
def P4584450709402894590.Spec : Prop :=
  ∀ n, P4584450709402894590.a n = A163029 (n + 1)

end A163029

/-!
# A163030: Number of n X 4 binary arrays with all 1s connected and a path of 1s from top row to bottom row.

The programs for A163030, the canonical program `A163030.P874622235114771703` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163030 has offset 1).

The definition of A163030 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163030.P874622235114771703

`ogf((10-62x+190x^2-216x^3-216x^4+450x^5-126x^6-192x^7-24x^8-110x^9+38x^10+2x^11)/(1-15x+59x^2-97x^3+19x^4+210x^5-222x^6-22x^7+113x^8-7x^9+71x^10-13x^11-x^12))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163030

/-- `ogf((10-62x+190x^2-216x^3-216x^4+450x^5-126x^6-192x^7-24x^8-110x^9+38x^10+2x^11)/(1-15x+59x^2-97x^3+19x^4+210x^5-222x^6-22x^7+113x^8-7x^9+71x^10-13x^11-x^12))` -/
def P874622235114771703.Spec : Prop :=
  ∀ n, P874622235114771703.a n = A163030 (n + 1)

theorem P874622235114771703.correct : P874622235114771703.Spec := by
  intro n
  simp only [A163030, Nat.add_sub_cancel]

end A163030

/-! ## A163030.P7655932195764119690

`A359574(A141214(n+1))`
-/

namespace A163030.P7655932195764119690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359574 (A141214 (n + 1)).toNat

end

end A163030.P7655932195764119690

namespace A163030

/-- `A359574(A141214(n+1))` -/
def P7655932195764119690.Spec : Prop :=
  ∀ n, P7655932195764119690.a n = A163030 (n + 1)

end A163030

/-!
# A163031: Number of n X 5 binary arrays with all 1s connected and a path of 1s from top row to bottom row.

The programs for A163031, there is no canonical definition to state claims against.
-/

/-! ## A163031.P13223585466247848417

`A359574(Δ[A023545(n+1)])`
-/

namespace A163031.P13223585466247848417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023545 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359574 (f1 (n + 1) - f1 n).toNat

end

end A163031.P13223585466247848417

/-!
# A163032: Number of n X 6 binary arrays with all 1s connected and a path of 1s from top row to bottom row.

The programs for A163032, there is no canonical definition to state claims against.
-/

/-! ## A163032.P1936830424107956442

`A359574(A055999(n+3)+1)`
-/

namespace A163032.P1936830424107956442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359574 (A055999 (n + 3) + 1).toNat

end

end A163032.P1936830424107956442

/-!
# A163033: Number of n X 7 binary arrays with all 1s connected and a path of 1s from top row to bottom row.

The programs for A163033, there is no canonical definition to state claims against.
-/

/-! ## A163033.P9201247017576694844

`A359574(A055999(n+4))`
-/

namespace A163033.P9201247017576694844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359574 (A055999 (n + 4)).toNat

end

end A163033.P9201247017576694844

/-!
# A163034: Number of n X 8 binary arrays with all 1s connected and a path of 1s from top row to bottom row.

The programs for A163034, there is no canonical definition to state claims against.
-/

/-! ## A163034.P1702135559043792609

`A359574(eq[5, A219347(n)])`
-/

namespace A163034.P1702135559043792609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219347 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359574 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A163034.P1702135559043792609

/-!
# A163035: Number of n X 9 binary arrays with all 1s connected and a path of 1s from top row to bottom row.

The programs for A163035, there is no canonical definition to state claims against.
-/

/-! ## A163035.P1342463852330759947

`A359574(A155212(n+5))`
-/

namespace A163035.P1342463852330759947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359574 (A155212 (n + 5)).toNat

end

end A163035.P1342463852330759947

/-!
# A163036: Number of n X 10 binary arrays with all 1s connected and a path of 1s from top row to bottom row.

The programs for A163036, there is no canonical definition to state claims against.
-/

/-! ## A163036.P1460274561639372155

`A359574(eq[8, A219347(n)])`
-/

namespace A163036.P1460274561639372155
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219347 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359574 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A163036.P1460274561639372155

/-!
# A163037: Number of n X 2 binary arrays with all 1s connected and a path of 1s from left column to right column.

The programs for A163037, the canonical program `A163037.P3510604340959540776` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163037 has offset 1).

The definition of A163037 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 259 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A163037.P496585661903544715

`ogf((1+2x+x^2)/(1-5x+8x^2-4x^3-x^4+x^5))`
-/

namespace A163037.P496585661903544715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 1] [1, -5, 8, -4, -1, 1] n

end

end A163037.P496585661903544715

namespace A163037

/-- `ogf((1+2x+x^2)/(1-5x+8x^2-4x^3-x^4+x^5))` -/
def P496585661903544715.Spec : Prop :=
  ∀ n, P496585661903544715.a n = A163037 (n + 1)

end A163037

/-! ## A163037.P6875876770134315524

`5*a(n-1)-8*a(n-2)+4*a(n-3)+a(n-4)-a(n-5)` with `a(0)=1, a(1)=7, a(2)=28, a(3)=88, a(4)=245`
-/

namespace A163037.P6875876770134315524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7, 28, 88, 245] fun n a =>
  5 * a (n - 1) - 8 * a (n - 2) + 4 * a (n - 3) + a (n - 4) - a (n - 5)

end

end A163037.P6875876770134315524

namespace A163037

/-- `5*a(n-1)-8*a(n-2)+4*a(n-3)+a(n-4)-a(n-5)` -/
def P6875876770134315524.Spec : Prop :=
  ∀ n, P6875876770134315524.a n = A163037 (n + 1)

end A163037

/-! ## A163037.P13582756355400474745

`∑[∑[ogf((1+2x+x^2)/(1-3x+x^2+x^3))]]`
-/

namespace A163037.P13582756355400474745
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 1] [1, -3, 1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163037.P13582756355400474745

namespace A163037

/-- `∑[∑[ogf((1+2x+x^2)/(1-3x+x^2+x^3))]]` -/
def P13582756355400474745.Spec : Prop :=
  ∀ n, P13582756355400474745.a n = A163037 (n + 1)

end A163037

/-! ## A163037.P3510604340959540776

`∑[∑[a(n-2)+2*(a(n-1)+2)]]` with `a(0)=1, a(1)=5`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163037

/-- `∑[∑[a(n-2)+2*(a(n-1)+2)]]` -/
def P3510604340959540776.Spec : Prop :=
  ∀ n, (P3510604340959540776.a n : ℤ) = A163037 (n + 1)

theorem P3510604340959540776.correct : P3510604340959540776.Spec := by
  intro n
  simp only [A163037, Nat.add_sub_cancel]

end A163037

/-! ## A163037.P12944061250131950509

`∑[∑[A034182(1+n)]]`
-/

namespace A163037.P12944061250131950509
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034182 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163037.P12944061250131950509

namespace A163037

/-- `∑[∑[A034182(1+n)]]` -/
def P12944061250131950509.Spec : Prop :=
  ∀ n, P12944061250131950509.a n = A163037 (n + 1)

end A163037

/-! ## A163037.P13172857729422137415

`∑[∑[A098894(Δ[n²])]]`
-/

namespace A163037.P13172857729422137415
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098894 ((f3 (n + 1) : ℤ) - (f3 n : ℤ)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163037.P13172857729422137415

namespace A163037

/-- `∑[∑[A098894(Δ[n²])]]` -/
def P13172857729422137415.Spec : Prop :=
  ∀ n, P13172857729422137415.a n = A163037 (n + 1)

end A163037

/-! ## A163037.P17348723592402300073

`∑[∑[A078057(n+1)-2]]`
-/

namespace A163037.P17348723592402300073
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078057 (n + 1) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163037.P17348723592402300073

namespace A163037

/-- `∑[∑[A078057(n+1)-2]]` -/
def P17348723592402300073.Spec : Prop :=
  ∀ n, P17348723592402300073.a n = A163037 (n + 1)

end A163037

/-! ## A163037.P15043414579505483560

`∑[∑[A001333(n+2)-2]]`
-/

namespace A163037.P15043414579505483560
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (n + 2) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163037.P15043414579505483560

namespace A163037

/-- `∑[∑[A001333(n+2)-2]]` -/
def P15043414579505483560.Spec : Prop :=
  ∀ n, P15043414579505483560.a n = A163037 (n + 1)

end A163037

/-! ## A163037.P9217811543553516992

`∑[∑[A213667(n+1)]-n]`
-/

namespace A163037.P9217811543553516992
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213667 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163037.P9217811543553516992

namespace A163037

/-- `∑[∑[A213667(n+1)]-n]` -/
def P9217811543553516992.Spec : Prop :=
  ∀ n, P9217811543553516992.a n = A163037 (n + 1)

end A163037

/-! ## A163037.P9842827729812222726

`A048777(n+1)-(n+2)²`
-/

namespace A163037.P9842827729812222726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048777 (n + 1) - ((n + 2) ^ 2 : ℤ)

end

end A163037.P9842827729812222726

namespace A163037

/-- `A048777(n+1)-(n+2)²` -/
def P9842827729812222726.Spec : Prop :=
  ∀ n, P9842827729812222726.a n = A163037 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9842827729812222726.correct : P9842827729812222726.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163037] [A163037.P9842827729812222726.a, A163037.P3510604340959540776.f2, A163037.P3510604340959540776.f1, A163037.P3510604340959540776.a] [A048777, A048777.P2806146522248096402.a]

end A163037

/-! ## A163037.P7788631562786399611

`∑[A129589(n+2)-(n+2)]`
-/

namespace A163037.P7788631562786399611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129589 (n + 2) - (n + 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163037.P7788631562786399611

namespace A163037

/-- `∑[A129589(n+2)-(n+2)]` -/
def P7788631562786399611.Spec : Prop :=
  ∀ n, P7788631562786399611.a n = A163037 (n + 1)

end A163037

/-! ## A163037.P17198038053136615745

`∑[∑[∑[A052542(n+1)]-1]]`
-/

namespace A163037.P17198038053136615745
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052542 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163037.P17198038053136615745

namespace A163037

/-- `∑[∑[∑[A052542(n+1)]-1]]` -/
def P17198038053136615745.Spec : Prop :=
  ∀ n, P17198038053136615745.a n = A163037 (n + 1)

end A163037

/-! ## A163037.P8579917380972648618

`∑[∑[∑[A143607(2*n+1)]]]`
-/

namespace A163037.P8579917380972648618
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143607 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163037.P8579917380972648618

namespace A163037

/-- `∑[∑[∑[A143607(2*n+1)]]]` -/
def P8579917380972648618.Spec : Prop :=
  ∀ n, P8579917380972648618.a n = A163037 (n + 1)

end A163037

/-! ## A163037.P5147167296203921441

`∑[∑[2*(A048739(n)-1)+1]]`
-/

namespace A163037.P5147167296203921441
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A048739 n - 1) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163037.P5147167296203921441

namespace A163037

/-- `∑[∑[2*(A048739(n)-1)+1]]` -/
def P5147167296203921441.Spec : Prop :=
  ∀ n, P5147167296203921441.a n = A163037 (n + 1)

end A163037

/-! ## A163037.P6271055010282652518

`∑[∑[A238375(2*n+1)-1]]`
-/

namespace A163037.P6271055010282652518
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238375 (2 * n + 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163037.P6271055010282652518

namespace A163037

/-- `∑[∑[A238375(2*n+1)-1]]` -/
def P6271055010282652518.Spec : Prop :=
  ∀ n, P6271055010282652518.a n = A163037 (n + 1)

end A163037

/-! ## A163037.P10687201977495506253

`∑[∑[A135246(2*n+1)-2]]`
-/

namespace A163037.P10687201977495506253
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135246 (2 * n + 1) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163037.P10687201977495506253

namespace A163037

/-- `∑[∑[A135246(2*n+1)-2]]` -/
def P10687201977495506253.Spec : Prop :=
  ∀ n, P10687201977495506253.a n = A163037 (n + 1)

end A163037

/-! ## A163037.P16559263663091705859

`∑[∑[A189050(2*n+1)-2]]`
-/

namespace A163037.P16559263663091705859
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189050 (2 * n + 1) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163037.P16559263663091705859

namespace A163037

/-- `∑[∑[A189050(2*n+1)-2]]` -/
def P16559263663091705859.Spec : Prop :=
  ∀ n, P16559263663091705859.a n = A163037 (n + 1)

end A163037

/-! ## A163037.P3237552260528547376

`Δ[A271389(n+1)]-(n+2)²`
-/

namespace A163037.P3237552260528547376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271389 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - ((n + 2) ^ 2 : ℤ)

end

end A163037.P3237552260528547376

namespace A163037

/-- `Δ[A271389(n+1)]-(n+2)²` -/
def P3237552260528547376.Spec : Prop :=
  ∀ n, P3237552260528547376.a n = A163037 (n + 1)

end A163037

/-! ## A163037.P14254424545243380158

`∑[record[A000129(n+1)-2*n]]`
-/

namespace A163037.P14254424545243380158
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (n + 1) - (2 * n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163037.P14254424545243380158

namespace A163037

/-- `∑[record[A000129(n+1)-2*n]]` -/
def P14254424545243380158.Spec : Prop :=
  ∀ n, P14254424545243380158.a n = A163037 (n + 1)

end A163037

/-! ## A163037.P6576101327752012652

`A059020(n+1)-(n+1)*(n+2)`
-/

namespace A163037.P6576101327752012652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059020 (n + 1) - ((n + 1) * (n + 2) : ℤ)

end

end A163037.P6576101327752012652

namespace A163037

/-- `A059020(n+1)-(n+1)*(n+2)` -/
def P6576101327752012652.Spec : Prop :=
  ∀ n, P6576101327752012652.a n = A163037 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6576101327752012652.correct : P6576101327752012652.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163037] [A163037.P6576101327752012652.a, A163037.P3510604340959540776.f2, A163037.P3510604340959540776.f1, A163037.P3510604340959540776.a] [A059020, A059020.P3737895964616894655.a]

end A163037

/-!
# A163038: Number of n X 3 binary arrays with all 1s connected and a path of 1s from left column to right column.

The programs for A163038, the canonical program `A163038.P4513619635862294232` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163038 has offset 1).

The definition of A163038 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 141 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A163038.P5292052759950945528

`ogf((1+5x-6x^2-11x^3+14x^4-9x^5-2x^6-x^7+x^8)/(1-12x+54x^2-121x^3+144x^4-72x^5-38x^6+82x^7-41x^8-4x^9+8x^10-x^11))`
-/

namespace A163038.P5292052759950945528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, -6, -11, 14, -9, -2, -1, 1] [1, -12, 54, -121, 144, -72, -38, 82, -41, -4, 8, -1] n

end

end A163038.P5292052759950945528

namespace A163038

/-- `ogf((1+5x-6x^2-11x^3+14x^4-9x^5-2x^6-x^7+x^8)/(1-12x+54x^2-121x^3+144x^4-72x^5-38x^6+82x^7-41x^8-4x^9+8x^10-x^11))` -/
def P5292052759950945528.Spec : Prop :=
  ∀ n, P5292052759950945528.a n = A163038 (n + 1)

end A163038

/-! ## A163038.P4513619635862294232

`∑[∑[A034184(n+1)]]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A163038

/-- `∑[∑[A034184(n+1)]]` -/
def P4513619635862294232.Spec : Prop :=
  ∀ n, P4513619635862294232.a n = A163038 (n + 1)

theorem P4513619635862294232.correct : P4513619635862294232.Spec := by
  intro n
  simp only [A163038, Nat.add_sub_cancel]

end A163038

/-! ## A163038.P1507520861110147544

`A359574(∑[n+2]+4)`
-/

namespace A163038.P1507520861110147544
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359574 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A163038.P1507520861110147544

namespace A163038

/-- `A359574(∑[n+2]+4)` -/
def P1507520861110147544.Spec : Prop :=
  ∀ n, P1507520861110147544.a n = A163038 (n + 1)

end A163038

/-! ## A163038.P6583544924221719387

`∑[∑[A292357(∑[n+2]+4)]]`
-/

namespace A163038.P6583544924221719387
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292357 (∑ j ∈ Finset.range (n + 1), f3 j + 4)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163038.P6583544924221719387

namespace A163038

/-- `∑[∑[A292357(∑[n+2]+4)]]` -/
def P6583544924221719387.Spec : Prop :=
  ∀ n, P6583544924221719387.a n = A163038 (n + 1)

end A163038

/-!
# A163039: Number of nX4 binary arrays with all 1s connected and a path of 1s from left column to right column.

The programs for A163039, there is no canonical definition to state claims against.
-/

/-! ## A163039.P8494614104562534692

`∑[∑[A034187(n+1)]]`
-/

namespace A163039.P8494614104562534692
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034187 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163039.P8494614104562534692

/-! ## A163039.P337332876441017499

`A359574(A167614(n+2)+1)`
-/

namespace A163039.P337332876441017499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359574 (A167614 (n + 2) + 1).toNat

end

end A163039.P337332876441017499

/-! ## A163039.P6573895441449653596

`∑[∑[A292357(A141214(n+1))]]`
-/

namespace A163039.P6573895441449653596
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292357 (A141214 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163039.P6573895441449653596

/-! ## A163039.P7509899976689641683

`∑[∑[A292357(A155212(n)+5)]]`
-/

namespace A163039.P7509899976689641683
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292357 (A155212 n + 5).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163039.P7509899976689641683

/-! ## A163039.P3071510048649005241

`∑[∑[A292357(A056000(n)+7)]]`
-/

namespace A163039.P3071510048649005241
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292357 (A056000 n + 7).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163039.P3071510048649005241

/-!
# A163040: Number of n X 5 binary arrays with all 1s connected and a path of 1s from left column to right column.

The programs for A163040, there is no canonical definition to state claims against.
-/

/-! ## A163040.P18254397337837599077

`A359574(A167499(n+3))`
-/

namespace A163040.P18254397337837599077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359574 (A167499 (n + 3)).toNat

end

end A163040.P18254397337837599077

/-!
# A163041: Number of n X 6 binary arrays with all 1s connected and a path of 1s from left column to right column.

The programs for A163041, there is no canonical definition to state claims against.
-/

/-! ## A163041.P17245427558292307930

`A359574(A056115(n)+21)`
-/

namespace A163041.P17245427558292307930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359574 (A056115 n + 21).toNat

end

end A163041.P17245427558292307930

/-!
# A163042: Number of n X 7 binary arrays with all 1s connected and a path of 1s from left column to right column.

The programs for A163042, there is no canonical definition to state claims against.
-/

/-! ## A163042.P17471075805074534390

`A359574(A056119(n)+28)`
-/

namespace A163042.P17471075805074534390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359574 (A056119 n + 28).toNat

end

end A163042.P17471075805074534390

/-! ## A163042.P14156570422692688508

`∑[∑[A292357(A374008(n+1))]]`
-/

namespace A163042.P14156570422692688508
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292357 (A374008 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163042.P14156570422692688508

/-!
# A163043: Number of n X 8 binary arrays with all 1s connected and a path of 1s from left column to right column.

The programs for A163043, there is no canonical definition to state claims against.
-/

/-! ## A163043.P7329965515902327834

`A359574(A000217(n+7)+8)`
-/

namespace A163043.P7329965515902327834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359574 (A000217 (n + 7) + 8).toNat

end

end A163043.P7329965515902327834

/-!
# A163044: Number of n X 9 binary arrays with all 1s connected and a path of 1s from left column to right column.

The programs for A163044, there is no canonical definition to state claims against.
-/

/-! ## A163044.P5934625778441822701

`A359574(A167499(n+7)+4)`
-/

namespace A163044.P5934625778441822701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359574 (A167499 (n + 7) + 4).toNat

end

end A163044.P5934625778441822701

/-!
# A163045: Number of n X 10 binary arrays with all 1s connected and a path of 1s from left column to right column.

The programs for A163045, there is no canonical definition to state claims against.
-/

/-! ## A163045.P6838010599999137627

`A359574(A000124(n+10)-(n+1))`
-/

namespace A163045.P6838010599999137627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359574 (A000124 (n + 10) - (n + 1 : ℤ)).toNat

end

end A163045.P6838010599999137627

/-!
# A163046: Number of n X n binary arrays with all 1s connected, and all corners 1.

The programs for A163046, there is no canonical definition to state claims against.
-/

/-! ## A163046.P606667737347280864

`A389687(4*∑[n]+1)`
-/

namespace A163046.P606667737347280864
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389687 (4 * (∑ j ∈ Finset.range (n + 1), f1 j) + 1)

end

end A163046.P606667737347280864

/-!
# A163047: Number of n X 3 binary arrays with all 1s connected, and all corners 1.

The programs for A163047, the canonical program `A163047.P10562325758870717494` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163047 has offset 1).

The definition of A163047 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163047.P10562325758870717494

`ogf((1-4x+2x^2+x^3)/(1-7x+11x^2-6x^3-x^4+7x^5-x^6))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163047

/-- `ogf((1-4x+2x^2+x^3)/(1-7x+11x^2-6x^3-x^4+7x^5-x^6))` -/
def P10562325758870717494.Spec : Prop :=
  ∀ n, P10562325758870717494.a n = A163047 (n + 1)

theorem P10562325758870717494.correct : P10562325758870717494.Spec := by
  intro n
  simp only [A163047, Nat.add_sub_cancel]

end A163047

/-! ## A163047.P11803877634658423456

`A389687(A167614(n+1))`
-/

namespace A163047.P11803877634658423456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389687 (A167614 (n + 1)).toNat

end

end A163047.P11803877634658423456

namespace A163047

/-- `A389687(A167614(n+1))` -/
def P11803877634658423456.Spec : Prop :=
  ∀ n, P11803877634658423456.a n = A163047 (n + 1)

end A163047

/-! ## A163047.P11709667666812255813

`record[A389687(n+1)/A389687(n+3)]`
-/

namespace A163047.P11709667666812255813
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A389687 (n + 1) : ℚ) / (A389687 (n + 3) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163047.P11709667666812255813

namespace A163047

/-- `record[A389687(n+1)/A389687(n+3)]` -/
def P11709667666812255813.Spec : Prop :=
  ∀ n, P11709667666812255813.a n = (A163047 (n + 1) : ℚ)

end A163047

/-!
# A163048: Number of n X 4 binary arrays with all 1s connected, and all corners 1.

The programs for A163048, the canonical program `A163048.P12302278870727431892` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163048 has offset 1).

The definition of A163048 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163048.P12302278870727431892

`ogf((1-8x+12x^2-14x^3-7x^4+43x^5-16x^6-10x^7+12x^8-x^9)/(1-15x+59x^2-97x^3+19x^4+210x^5-222x^6-22x^7+113x^8-7x^9+71x^10-13x^11-x^12))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163048

/-- `ogf((1-8x+12x^2-14x^3-7x^4+43x^5-16x^6-10x^7+12x^8-x^9)/(1-15x+59x^2-97x^3+19x^4+210x^5-222x^6-22x^7+113x^8-7x^9+71x^10-13x^11-x^12))` -/
def P12302278870727431892.Spec : Prop :=
  ∀ n, P12302278870727431892.a n = A163048 (n + 1)

theorem P12302278870727431892.correct : P12302278870727431892.Spec := by
  intro n
  simp only [A163048, Nat.add_sub_cancel]

end A163048

/-! ## A163048.P6190547418199552237

`A389687(∑[2*a(n-1)-a(n-2)])` with `a(0)=10, a(1)=4, a(2)=5`
-/

namespace A163048.P6190547418199552237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [10, 4, 5] fun n f1 =>
  2 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389687 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A163048.P6190547418199552237

namespace A163048

/-- `A389687(∑[2*a(n-1)-a(n-2)])` -/
def P6190547418199552237.Spec : Prop :=
  ∀ n, P6190547418199552237.a n = A163048 (n + 1)

end A163048

/-!
# A163049: Number of n X 5 binary arrays with all 1s connected, and all corners 1.

The programs for A163049, there is no canonical definition to state claims against.
-/

/-! ## A163049.P13023139130718864696

`A389687(A374005(n+1))`
-/

namespace A163049.P13023139130718864696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389687 (A374005 (n + 1)).toNat

end

end A163049.P13023139130718864696

/-!
# A163050: Number of n X 6 binary arrays with all 1s connected, and all corners 1.

The programs for A163050, there is no canonical definition to state claims against.
-/

/-! ## A163050.P9197674938270047479

`A389687(A374007(n+1))`
-/

namespace A163050.P9197674938270047479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389687 (A374007 (n + 1)).toNat

end

end A163050.P9197674938270047479

/-!
# A163051: Number of n X 7 binary arrays with all 1's connected, and all corners 1.

The programs for A163051, there is no canonical definition to state claims against.
-/

/-! ## A163051.P16142140454539009499

`A389687(A374008(n+1))`
-/

namespace A163051.P16142140454539009499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389687 (A374008 (n + 1)).toNat

end

end A163051.P16142140454539009499

/-!
# A163052: Number of n X 8 binary arrays with all 1s connected, and all corners 1.

The programs for A163052, there is no canonical definition to state claims against.
-/

/-! ## A163052.P1283015637249133062

`A389687(A374009(n+1))`
-/

namespace A163052.P1283015637249133062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389687 (A374009 (n + 1)).toNat

end

end A163052.P1283015637249133062

/-!
# A163053: Number of n X 9 binary arrays with all 1s connected, and all corners 1.

The programs for A163053, there is no canonical definition to state claims against.
-/

/-! ## A163053.P11830753250891066764

`A389687(A374010(n+1))`
-/

namespace A163053.P11830753250891066764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389687 (A374010 (n + 1)).toNat

end

end A163053.P11830753250891066764

/-!
# A163054: Number of n X 10 binary arrays with all 1s connected, and all corners 1.

The programs for A163054, there is no canonical definition to state claims against.
-/

/-! ## A163054.P6904365148426705432

`A389687(A374011(n+1))`
-/

namespace A163054.P6904365148426705432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389687 (A374011 (n + 1)).toNat

end

end A163054.P6904365148426705432

/-!
# A163055: Number of reduced words of length n in Coxeter group on 12 generators S_i with relations (S_i)^2 = (S_i S_j)^4 = I.

The programs for A163055, there is no canonical definition to state claims against.
-/

/-! ## A163055.P18071112798540194437

`A165266(n)-A165655(A068718(n))`
-/

namespace A163055.P18071112798540194437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165266 n - A165655 (A068718 n).toNat

end

end A163055.P18071112798540194437

/-!
# A163057: An alternating sum from the n-th odd number up to the n-th odd prime.

The programs for A163057, the canonical program `A163057.P717677212788905023` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163057 has offset 1).

The definition of A163057 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163057.P717677212788905023

`n-A130472(A065091(n+1))`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A163057

/-- `n-A130472(A065091(n+1))` -/
def P717677212788905023.Spec : Prop :=
  ∀ n, P717677212788905023.a n = A163057 (n + 1)

theorem P717677212788905023.correct : P717677212788905023.Spec := by
  intro n
  simp only [A163057, Nat.add_sub_cancel]

end A163057

/-! ## A163057.P42938903848721037

`ceil(p?[2*n+1]/2+n)`
-/

namespace A163057.P42938903848721037
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℚ) / 2 + (n : ℚ)⌉

end

end A163057.P42938903848721037

namespace A163057

/-- `ceil(p?[2*n+1]/2+n)` -/
def P42938903848721037.Spec : Prop :=
  ∀ n, P42938903848721037.a n = A163057 (n + 1)

end A163057

/-! ## A163057.P15711289240836326015

`round(p?[2*n+1]/2+n)`
-/

namespace A163057.P15711289240836326015
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℚ) / 2 + (n : ℚ))

end

end A163057.P15711289240836326015

namespace A163057

/-- `round(p?[2*n+1]/2+n)` -/
def P15711289240836326015.Spec : Prop :=
  ∀ n, P15711289240836326015.a n = A163057 (n + 1)

end A163057

/-! ## A163057.P15379654169949127064

`ceil(p?[n+1+n]/2)+n`
-/

namespace A163057.P15379654169949127064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℚ) / 2⌉ + (n : ℤ)

end

end A163057.P15379654169949127064

namespace A163057

/-- `ceil(p?[n+1+n]/2)+n` -/
def P15379654169949127064.Spec : Prop :=
  ∀ n, P15379654169949127064.a n = A163057 (n + 1)

end A163057

/-! ## A163057.P6328661952367481517

`ceil(cosh(log(p?[2*n+1])))+n`
-/

namespace A163057.P6328661952367481517
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cosh (Real.log (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℝ))⌉ + (n : ℤ)

end

end A163057.P6328661952367481517

namespace A163057

/-- `ceil(cosh(log(p?[2*n+1])))+n` -/
def P6328661952367481517.Spec : Prop :=
  ∀ n, P6328661952367481517.a n = A163057 (n + 1)

end A163057

/-! ## A163057.P15582839193710179363

`ceil(sinh(log(p?[2*n+1])))+n`
-/

namespace A163057.P15582839193710179363
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sinh (Real.log (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℝ))⌉ + (n : ℤ)

end

end A163057.P15582839193710179363

namespace A163057

/-- `ceil(sinh(log(p?[2*n+1])))+n` -/
def P15582839193710179363.Spec : Prop :=
  ∀ n, P15582839193710179363.a n = A163057 (n + 1)

end A163057

/-! ## A163057.P12226900150155789119

`(p?[2*n+1]+1)/2+n`
-/

namespace A163057.P12226900150155789119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) + 1 : ℚ) / 2 + (n : ℚ)

end

end A163057.P12226900150155789119

namespace A163057

/-- `(p?[2*n+1]+1)/2+n` -/
def P12226900150155789119.Spec : Prop :=
  ∀ n, P12226900150155789119.a n = (A163057 (n + 1) : ℚ)

end A163057

/-! ## A163057.P9741179762414056184

`floor(p?[n+1+n]/2)+n+1`
-/

namespace A163057.P9741179762414056184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℚ) / 2⌋ + (n + 1 : ℤ)

end

end A163057.P9741179762414056184

namespace A163057

/-- `floor(p?[n+1+n]/2)+n+1` -/
def P9741179762414056184.Spec : Prop :=
  ∀ n, P9741179762414056184.a n = A163057 (n + 1)

end A163057

/-! ## A163057.P11441298139649293687

`round(sinh(log(p?[2*n+1])))+1+n`
-/

namespace A163057.P11441298139649293687
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sinh (Real.log (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℝ))) + 1 + (n : ℤ)

end

end A163057.P11441298139649293687

namespace A163057

/-- `round(sinh(log(p?[2*n+1])))+1+n` -/
def P11441298139649293687.Spec : Prop :=
  ∀ n, P11441298139649293687.a n = A163057 (n + 1)

end A163057

/-! ## A163057.P8064924667942941155

`A175540(n+1)+1`
-/

namespace A163057.P8064924667942941155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175540 (n + 1) + 1

end

end A163057.P8064924667942941155

namespace A163057

/-- `A175540(n+1)+1` -/
def P8064924667942941155.Spec : Prop :=
  ∀ n, P8064924667942941155.a n = A163057 (n + 1)

end A163057

/-! ## A163057.P6469832750915059718

`A006254(n+1)+n`
-/

namespace A163057.P6469832750915059718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006254 (n + 1) + (n : ℤ)

end

end A163057.P6469832750915059718

namespace A163057

/-- `A006254(n+1)+n` -/
def P6469832750915059718.Spec : Prop :=
  ∀ n, P6469832750915059718.a n = A163057 (n + 1)

end A163057

/-! ## A163057.P10368486419841324904

`∑[runs[A330556(n)]+1]`
-/

namespace A163057.P10368486419841324904
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330556 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163057.P10368486419841324904

namespace A163057

/-- `∑[runs[A330556(n)]+1]` -/
def P10368486419841324904.Spec : Prop :=
  ∀ n, (P10368486419841324904.a n : ℤ) = A163057 (n + 1)

end A163057

/-! ## A163057.P12030673273596794776

`∑[A100820(n+1)+2]`
-/

namespace A163057.P12030673273596794776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100820 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163057.P12030673273596794776

namespace A163057

/-- `∑[A100820(n+1)+2]` -/
def P12030673273596794776.Spec : Prop :=
  ∀ n, P12030673273596794776.a n = A163057 (n + 1)

end A163057

/-! ## A163057.P8743165091428033242

`A005097(n+1)+1+n`
-/

namespace A163057.P8743165091428033242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005097 (n + 1) + 1 + (n : ℤ)

end

end A163057.P8743165091428033242

namespace A163057

/-- `A005097(n+1)+1+n` -/
def P8743165091428033242.Spec : Prop :=
  ∀ n, P8743165091428033242.a n = A163057 (n + 1)

end A163057

/-! ## A163057.P14455467870540658614

`A067076(n+1)+2+n`
-/

namespace A163057.P14455467870540658614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067076 (n + 1) + 2 + (n : ℤ)

end

end A163057.P14455467870540658614

namespace A163057

/-- `A067076(n+1)+2+n` -/
def P14455467870540658614.Spec : Prop :=
  ∀ n, P14455467870540658614.a n = A163057 (n + 1)

end A163057

/-! ## A163057.P13533663618557386183

`A098090(n+1)-1+n`
-/

namespace A163057.P13533663618557386183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098090 (n + 1) - 1 + (n : ℤ)

end

end A163057.P13533663618557386183

namespace A163057

/-- `A098090(n+1)-1+n` -/
def P13533663618557386183.Spec : Prop :=
  ∀ n, P13533663618557386183.a n = A163057 (n + 1)

end A163057

/-! ## A163057.P17628875959403732832

`A089253(n+1)-2+n`
-/

namespace A163057.P17628875959403732832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089253 (n + 1) - 2 + (n : ℤ)

end

end A163057.P17628875959403732832

namespace A163057

/-- `A089253(n+1)-2+n` -/
def P17628875959403732832.Spec : Prop :=
  ∀ n, P17628875959403732832.a n = A163057 (n + 1)

end A163057

/-! ## A163057.P16187202953382009514

`A089192(n+1)-3+n`
-/

namespace A163057.P16187202953382009514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089192 (n + 1) - 3 + (n : ℤ)

end

end A163057.P16187202953382009514

namespace A163057

/-- `A089192(n+1)-3+n` -/
def P16187202953382009514.Spec : Prop :=
  ∀ n, P16187202953382009514.a n = A163057 (n + 1)

end A163057

/-! ## A163057.P8305525223984132100

`(A014690(n+1)+n)/2`
-/

namespace A163057.P8305525223984132100
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014690 (n + 1) + (n : ℤ) : ℚ) / 2

end

end A163057.P8305525223984132100

namespace A163057

/-- `(A014690(n+1)+n)/2` -/
def P8305525223984132100.Spec : Prop :=
  ∀ n, P8305525223984132100.a n = (A163057 (n + 1) : ℚ)

end A163057

/-! ## A163057.P3553030811091532059

`A097069(n+1)-4+n`
-/

namespace A163057.P3553030811091532059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097069 (n + 1) - 4 + (n : ℤ)

end

end A163057.P3553030811091532059

namespace A163057

/-- `A097069(n+1)-4+n` -/
def P3553030811091532059.Spec : Prop :=
  ∀ n, P3553030811091532059.a n = A163057 (n + 1)

end A163057

/-!
# A163058: Primes in A163057.

The programs for A163058, the canonical program `A163058.P17793405762297747335` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163058 has offset 1).

The definition of A163058 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1004 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A163058.P17793405762297747335

`p?[A163057(n+1)]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A163058

/-- `p?[A163057(n+1)]` -/
def P17793405762297747335.Spec : Prop :=
  ∀ n, P17793405762297747335.a n = A163058 (n + 1)

theorem P17793405762297747335.correct : P17793405762297747335.Spec := by
  intro n
  simp only [A163058, Nat.add_sub_cancel]

end A163058

/-! ## A163058.P4921823700771458546

`p?[A175540(n+1)+1]`
-/

namespace A163058.P4921823700771458546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175540 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A163058.P4921823700771458546

namespace A163058

/-- `p?[A175540(n+1)+1]` -/
def P4921823700771458546.Spec : Prop :=
  ∀ n, P4921823700771458546.a n = A163058 (n + 1)

end A163058

/-! ## A163058.P16268159848814008284

`p?[A006254(n+1)+n]`
-/

namespace A163058.P16268159848814008284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006254 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A163058.P16268159848814008284

namespace A163058

/-- `p?[A006254(n+1)+n]` -/
def P16268159848814008284.Spec : Prop :=
  ∀ n, P16268159848814008284.a n = A163058 (n + 1)

end A163058

/-! ## A163058.P8199172636262654805

`p?[A102781(n+1)+n]`
-/

namespace A163058.P8199172636262654805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102781 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A163058.P8199172636262654805

namespace A163058

/-- `p?[A102781(n+1)+n]` -/
def P8199172636262654805.Spec : Prop :=
  ∀ n, P8199172636262654805.a n = A163058 (n + 1)

end A163058

/-! ## A163058.P12496429326799588567

`p?[A130290(n+1)+n]`
-/

namespace A163058.P12496429326799588567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130290 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A163058.P12496429326799588567

namespace A163058

/-- `p?[A130290(n+1)+n]` -/
def P12496429326799588567.Spec : Prop :=
  ∀ n, P12496429326799588567.a n = A163058 (n + 1)

end A163058

/-! ## A163058.P5818447915919160945

`p?[A111333(n+2)+n]`
-/

namespace A163058.P5818447915919160945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111333 (n + 2) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A163058.P5818447915919160945

namespace A163058

/-- `p?[A111333(n+2)+n]` -/
def P5818447915919160945.Spec : Prop :=
  ∀ n, P5818447915919160945.a n = A163058 (n + 1)

end A163058

/-! ## A163058.P2550831356631910043

`p?[A130291(n+2)+n]`
-/

namespace A163058.P2550831356631910043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130291 (n + 2) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A163058.P2550831356631910043

namespace A163058

/-- `p?[A130291(n+2)+n]` -/
def P2550831356631910043.Spec : Prop :=
  ∀ n, P2550831356631910043.a n = A163058 (n + 1)

end A163058

/-! ## A163058.P17882058951642335957

`p?[A005097(n+1)+1+n]`
-/

namespace A163058.P17882058951642335957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005097 (n + 1) + 1 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A163058.P17882058951642335957

namespace A163058

/-- `p?[A005097(n+1)+1+n]` -/
def P17882058951642335957.Spec : Prop :=
  ∀ n, P17882058951642335957.a n = A163058 (n + 1)

end A163058

/-! ## A163058.P15445946758408996568

`p?[A098090(n+1)-1+n]`
-/

namespace A163058.P15445946758408996568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098090 (n + 1) - 1 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A163058.P15445946758408996568

namespace A163058

/-- `p?[A098090(n+1)-1+n]` -/
def P15445946758408996568.Spec : Prop :=
  ∀ n, P15445946758408996568.a n = A163058 (n + 1)

end A163058

/-! ## A163058.P422552600706156805

`p?[A089192(n+1)-3+n]`
-/

namespace A163058.P422552600706156805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089192 (n + 1) - 3 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A163058.P422552600706156805

namespace A163058

/-- `p?[A089192(n+1)-3+n]` -/
def P422552600706156805.Spec : Prop :=
  ∀ n, P422552600706156805.a n = A163058 (n + 1)

end A163058

/-! ## A163058.P10817910567778422688

`filter[A163057(n+1), A010051(#)]`
-/

namespace A163058.P10817910567778422688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163057 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A163058.P10817910567778422688

namespace A163058

/-- `filter[A163057(n+1), A010051(#)]` -/
def P10817910567778422688.Spec : Prop :=
  ∀ n, P10817910567778422688.a n = A163058 (n + 1)

end A163058

/-! ## A163058.P2099531261714976451

`∩[A000040(n+1), A163057(n+1)]`
-/

namespace A163058.P2099531261714976451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163057 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163058.P2099531261714976451

namespace A163058

/-- `∩[A000040(n+1), A163057(n+1)]` -/
def P2099531261714976451.Spec : Prop :=
  ∀ n, (P2099531261714976451.a n : ℤ) = A163058 (n + 1)

end A163058

/-! ## A163058.P5095014604093628642

`∩[A008578(n+1), A163057(n+1)]`
-/

namespace A163058.P5095014604093628642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163057 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163058.P5095014604093628642

namespace A163058

/-- `∩[A008578(n+1), A163057(n+1)]` -/
def P5095014604093628642.Spec : Prop :=
  ∀ n, (P5095014604093628642.a n : ℤ) = A163058 (n + 1)

end A163058

/-! ## A163058.P2528548367695900645

`∩[A045319(n+1), A163057(n+1)]`
-/

namespace A163058.P2528548367695900645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163057 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163058.P2528548367695900645

namespace A163058

/-- `∩[A045319(n+1), A163057(n+1)]` -/
def P2528548367695900645.Spec : Prop :=
  ∀ n, (P2528548367695900645.a n : ℤ) = A163058 (n + 1)

end A163058

/-! ## A163058.P16136583693050118258

`∩[A045344(n+1), A163057(n+1)]`
-/

namespace A163058.P16136583693050118258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163057 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163058.P16136583693050118258

namespace A163058

/-- `∩[A045344(n+1), A163057(n+1)]` -/
def P16136583693050118258.Spec : Prop :=
  ∀ n, (P16136583693050118258.a n : ℤ) = A163058 (n + 1)

end A163058

/-! ## A163058.P7803293816057254734

`∩[A070957(n+1), A163057(n+1)]`
-/

namespace A163058.P7803293816057254734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070957 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163057 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163058.P7803293816057254734

namespace A163058

/-- `∩[A070957(n+1), A163057(n+1)]` -/
def P7803293816057254734.Spec : Prop :=
  ∀ n, (P7803293816057254734.a n : ℤ) = A163058 (n + 1)

end A163058

/-! ## A163058.P5923143001287683561

`∩[A138837(n+1), A163057(n+1)]`
-/

namespace A163058.P5923143001287683561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138837 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163057 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163058.P5923143001287683561

namespace A163058

/-- `∩[A138837(n+1), A163057(n+1)]` -/
def P5923143001287683561.Spec : Prop :=
  ∀ n, (P5923143001287683561.a n : ℤ) = A163058 (n + 1)

end A163058

/-! ## A163058.P12942749660341088059

`∩[A158611(n+1), A163057(n+1)]`
-/

namespace A163058.P12942749660341088059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163057 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163058.P12942749660341088059

namespace A163058

/-- `∩[A158611(n+1), A163057(n+1)]` -/
def P12942749660341088059.Spec : Prop :=
  ∀ n, (P12942749660341088059.a n : ℤ) = A163058 (n + 1)

end A163058

/-! ## A163058.P1379391522302486688

`∩[A163057(n+1), A182986(n+1)]`
-/

namespace A163058.P1379391522302486688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163057 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163058.P1379391522302486688

namespace A163058

/-- `∩[A163057(n+1), A182986(n+1)]` -/
def P1379391522302486688.Spec : Prop :=
  ∀ n, (P1379391522302486688.a n : ℤ) = A163058 (n + 1)

end A163058

/-!
# A163059: An alternating sum from 4*n-3 up to the smaller of the n-th twin primes.

The programs for A163059, the canonical program `A163059.P8481546915683529169` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163059 has offset 1).

The definition of A163059 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001359, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A163059.P841139502148761403

`(A001359(n+1)+A016813(n))/2`
-/

namespace A163059.P841139502148761403
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001359 (n + 1) + A016813 n : ℚ) / 2

end

end A163059.P841139502148761403

namespace A163059

/-- `(A001359(n+1)+A016813(n))/2` -/
def P841139502148761403.Spec : Prop :=
  ∀ n, P841139502148761403.a n = (A163059 (n + 1) : ℚ)

end A163059

/-! ## A163059.P8481546915683529169

`A001057(A001359(n+1))-A001057(4*n)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A163059

/-- `A001057(A001359(n+1))-A001057(4*n)` -/
def P8481546915683529169.Spec : Prop :=
  ∀ n, P8481546915683529169.a n = A163059 (n + 1)

theorem P8481546915683529169.correct : P8481546915683529169.Spec := by
  intro n
  simp only [A163059, Nat.add_sub_cancel]

end A163059

/-! ## A163059.P5816385380900591576

`A040040(1+n)+2*n`
-/

namespace A163059.P5816385380900591576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040040 (1 + n) + (2 * n : ℤ)

end

end A163059.P5816385380900591576

namespace A163059

/-- `A040040(1+n)+2*n` -/
def P5816385380900591576.Spec : Prop :=
  ∀ n, P5816385380900591576.a n = A163059 (n + 1)

end A163059

/-! ## A163059.P9346554572847859373

`A040040(n+1)+n+n`
-/

namespace A163059.P9346554572847859373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040040 (n + 1) + (n : ℤ) + (n : ℤ)

end

end A163059.P9346554572847859373

namespace A163059

/-- `A040040(n+1)+n+n` -/
def P9346554572847859373.Spec : Prop :=
  ∀ n, P9346554572847859373.a n = A163059 (n + 1)

end A163059

/-! ## A163059.P16407210514065333098

`A243811(n+1)+2*(n+1)`
-/

namespace A163059.P16407210514065333098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243811 (n + 1) + (2 * (n + 1) : ℤ)

end

end A163059.P16407210514065333098

namespace A163059

/-- `A243811(n+1)+2*(n+1)` -/
def P16407210514065333098.Spec : Prop :=
  ∀ n, P16407210514065333098.a n = A163059 (n + 1)

end A163059

/-! ## A163059.P5203820463386189885

`A014574(n+1)/2+2*n`
-/

namespace A163059.P5203820463386189885
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014574 (n + 1) : ℚ) / 2 + (2 * n : ℚ)

end

end A163059.P5203820463386189885

namespace A163059

/-- `A014574(n+1)/2+2*n` -/
def P5203820463386189885.Spec : Prop :=
  ∀ n, P5203820463386189885.a n = (A163059 (n + 1) : ℚ)

end A163059

/-! ## A163059.P14395774539757630350

`A054735(n+1)/4+2*n`
-/

namespace A163059.P14395774539757630350
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054735 (n + 1) : ℚ) / 4 + (2 * n : ℚ)

end

end A163059.P14395774539757630350

namespace A163059

/-- `A054735(n+1)/4+2*n` -/
def P14395774539757630350.Spec : Prop :=
  ∀ n, P14395774539757630350.a n = (A163059 (n + 1) : ℚ)

end A163059

/-! ## A163059.P14271107141632447978

`floor(A006512(n+1)/2+2*n)`
-/

namespace A163059.P14271107141632447978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A006512 (n + 1) : ℚ) / 2 + (2 * n : ℚ)⌋

end

end A163059.P14271107141632447978

namespace A163059

/-- `floor(A006512(n+1)/2+2*n)` -/
def P14271107141632447978.Spec : Prop :=
  ∀ n, P14271107141632447978.a n = A163059 (n + 1)

end A163059

/-! ## A163059.P6715861489965883584

`(A144834(n+1)+2)/2+2*n`
-/

namespace A163059.P6715861489965883584
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144834 (n + 1) + 2 : ℚ) / 2 + (2 * n : ℚ)

end

end A163059.P6715861489965883584

namespace A163059

/-- `(A144834(n+1)+2)/2+2*n` -/
def P6715861489965883584.Spec : Prop :=
  ∀ n, P6715861489965883584.a n = (A163059 (n + 1) : ℚ)

end A163059

/-! ## A163059.P7029513184933426580

`A317440(n+1)+A243811(n+1)`
-/

namespace A163059.P7029513184933426580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317440 (n + 1) + A243811 (n + 1)

end

end A163059.P7029513184933426580

namespace A163059

/-- `A317440(n+1)+A243811(n+1)` -/
def P7029513184933426580.Spec : Prop :=
  ∀ n, P7029513184933426580.a n = A163059 (n + 1)

end A163059

/-! ## A163059.P8294544464349013011

`A005843(n)+A014574(n+1)/2`
-/

namespace A163059.P8294544464349013011
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005843 n : ℚ) + (A014574 (n + 1) : ℚ) / 2

end

end A163059.P8294544464349013011

namespace A163059

/-- `A005843(n)+A014574(n+1)/2` -/
def P8294544464349013011.Spec : Prop :=
  ∀ n, P8294544464349013011.a n = (A163059 (n + 1) : ℚ)

end A163059

/-! ## A163059.P10999002244975783320

`A168497(n+2)+2*n`
-/

namespace A163059.P10999002244975783320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168497 (n + 2) + (2 * n : ℤ)

end

end A163059.P10999002244975783320

namespace A163059

/-- `A168497(n+2)+2*n` -/
def P10999002244975783320.Spec : Prop :=
  ∀ n, P10999002244975783320.a n = A163059 (n + 1)

end A163059

/-! ## A163059.P18260032386101482597

`(A077800(2*n+1)+A005408(2*n))/2`
-/

namespace A163059.P18260032386101482597
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077800 (2 * n + 1) + A005408 (2 * n) : ℚ) / 2

end

end A163059.P18260032386101482597

namespace A163059

/-- `(A077800(2*n+1)+A005408(2*n))/2` -/
def P18260032386101482597.Spec : Prop :=
  ∀ n, P18260032386101482597.a n = (A163059 (n + 1) : ℚ)

end A163059

/-! ## A163059.P9482660103469352532

`(A267872(2*n)+A077800(2*n+1))/2`
-/

namespace A163059.P9482660103469352532
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A267872 (2 * n) + A077800 (2 * n + 1) : ℚ) / 2

end

end A163059.P9482660103469352532

namespace A163059

/-- `(A267872(2*n)+A077800(2*n+1))/2` -/
def P9482660103469352532.Spec : Prop :=
  ∀ n, P9482660103469352532.a n = (A163059 (n + 1) : ℚ)

end A163059

/-! ## A163059.P14533182270899369211

`(A004274(2*n+1)+A001097(2*n+1))/2`
-/

namespace A163059.P14533182270899369211
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004274 (2 * n + 1) + A001097 (2 * n + 1) : ℚ) / 2

end

end A163059.P14533182270899369211

namespace A163059

/-- `(A004274(2*n+1)+A001097(2*n+1))/2` -/
def P14533182270899369211.Spec : Prop :=
  ∀ n, P14533182270899369211.a n = (A163059 (n + 1) : ℚ)

end A163059

/-! ## A163059.P9134763829394906981

`(A004280(2*n+1)+A001097(2*n+1))/2`
-/

namespace A163059.P9134763829394906981
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004280 (2 * n + 1) + A001097 (2 * n + 1) : ℚ) / 2

end

end A163059.P9134763829394906981

namespace A163059

/-- `(A004280(2*n+1)+A001097(2*n+1))/2` -/
def P9134763829394906981.Spec : Prop :=
  ∀ n, P9134763829394906981.a n = (A163059 (n + 1) : ℚ)

end A163059

/-! ## A163059.P11448834711620558276

`(p?[A000040(n+1)-2]+4*n+1)/2`
-/

namespace A163059.P11448834711620558276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + (4 * n + 1 : ℤ) : ℚ) / 2

end

end A163059.P11448834711620558276

namespace A163059

/-- `(p?[A000040(n+1)-2]+4*n+1)/2` -/
def P11448834711620558276.Spec : Prop :=
  ∀ n, P11448834711620558276.a n = (A163059 (n + 1) : ℚ)

end A163059

/-! ## A163059.P10445085451264106942

`A160830(A029707(n+1))+2*n+1`
-/

namespace A163059.P10445085451264106942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160830 (A029707 (n + 1)).toNat + (2 * n + 1 : ℤ)

end

end A163059.P10445085451264106942

namespace A163059

/-- `A160830(A029707(n+1))+2*n+1` -/
def P10445085451264106942.Spec : Prop :=
  ∀ n, P10445085451264106942.a n = A163059 (n + 1)

end A163059

/-! ## A163059.P16628305788716439277

`(record[A020639(A000040(n+2)+2)]-1)/2+n+n`
-/

namespace A163059.P16628305788716439277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A000040 (n + 2) + 2).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - 1 : ℚ) / 2 + (n : ℚ) + (n : ℚ)

end

end A163059.P16628305788716439277

namespace A163059

/-- `(record[A020639(A000040(n+2)+2)]-1)/2+n+n` -/
def P16628305788716439277.Spec : Prop :=
  ∀ n, P16628305788716439277.a n = (A163059 (n + 1) : ℚ)

end A163059

/-! ## A163059.P7434197724386477871

`eq[A000203(2*n+1), A000010(2*n+3)]+2*n+1`
-/

namespace A163059.P7434197724386477871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (2 * n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + (2 * n + 1)

end

end A163059.P7434197724386477871

namespace A163059

/-- `eq[A000203(2*n+1), A000010(2*n+3)]+2*n+1` -/
def P7434197724386477871.Spec : Prop :=
  ∀ n, (P7434197724386477871.a n : ℤ) = A163059 (n + 1)

end A163059

/-!
# A163061: Sum of the first n primes plus the first n nonprimes.

The programs for A163061, the canonical program `A163061.P15581848910612517848` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163061 has offset 1).

The definition of A163061 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051349, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A163061.P15581848910612517848

`A007504(n+1)+A051349(n)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A163061

/-- `A007504(n+1)+A051349(n)` -/
def P15581848910612517848.Spec : Prop :=
  ∀ n, P15581848910612517848.a n = A163061 (n + 1)

theorem P15581848910612517848.correct : P15581848910612517848.Spec := by
  intro n
  simp only [A163061, Nat.add_sub_cancel]

end A163061

/-! ## A163061.P14291798718491620534

`A051349(n)+∑[A000040(n+1)]`
-/

namespace A163061.P14291798718491620534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051349 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163061.P14291798718491620534

namespace A163061

/-- `A051349(n)+∑[A000040(n+1)]` -/
def P14291798718491620534.Spec : Prop :=
  ∀ n, P14291798718491620534.a n = A163061 (n + 1)

end A163061

/-! ## A163061.P15975628259003595239

`A237589(n+1)+A175967(n+1)`
-/

namespace A163061.P15975628259003595239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237589 (n + 1) + A175967 (n + 1)

end

end A163061.P15975628259003595239

namespace A163061

/-- `A237589(n+1)+A175967(n+1)` -/
def P15975628259003595239.Spec : Prop :=
  ∀ n, P15975628259003595239.a n = A163061 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15975628259003595239.correct : P15975628259003595239.Spec := by
  intro n
  simp only [A163061, Nat.add_sub_cancel, A163061.P15975628259003595239.a, A163061.P15581848910612517848.a, A007504, A007504.P14310834286015847203.a, A051349, A051349.P2414547720400107792.a, A175967, A175967.P2218915258877164434.a, A237589, A237589.P15064465826932885110.a, A014284, A014284.P18183547548072881472.a, A018252, A018252.P12209368398324920531.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A141468, A141468.P3389662916050695948.f1, A141468.P3389662916050695948.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163061

/-! ## A163061.P12697123793081784867

`A362419(n+1)-A163116(n+1)`
-/

namespace A163061.P12697123793081784867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362419 (n + 1) - A163116 (n + 1)

end

end A163061.P12697123793081784867

namespace A163061

/-- `A362419(n+1)-A163116(n+1)` -/
def P12697123793081784867.Spec : Prop :=
  ∀ n, P12697123793081784867.a n = A163061 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12697123793081784867.correct : P12697123793081784867.Spec := by
  intro n
  simp only [A163061, Nat.add_sub_cancel, A163061.P12697123793081784867.a, A163061.P15581848910612517848.a, A007504, A007504.P14310834286015847203.a, A051349, A051349.P2414547720400107792.a, A163116, A163116.P9298683324671648407.a, A362419, A362419.P12067227853908555658.a, A014284, A014284.P18183547548072881472.a, A018252, A018252.P12209368398324920531.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A141468, A141468.P3389662916050695948.f1, A141468.P3389662916050695948.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163061

/-! ## A163061.P6443560134112486939

`A163116(n+1)+2*A051349(n)`
-/

namespace A163061.P6443560134112486939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163116 (n + 1) + 2 * A051349 n

end

end A163061.P6443560134112486939

namespace A163061

/-- `A163116(n+1)+2*A051349(n)` -/
def P6443560134112486939.Spec : Prop :=
  ∀ n, P6443560134112486939.a n = A163061 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6443560134112486939.correct : P6443560134112486939.Spec := by
  intro n
  simp only [A163061, Nat.add_sub_cancel, A163061.P6443560134112486939.a, A163061.P15581848910612517848.a, A007504, A007504.P14310834286015847203.a, A051349, A051349.P2414547720400107792.a, A163116, A163116.P9298683324671648407.a, A014284, A014284.P18183547548072881472.a, A018252, A018252.P12209368398324920531.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A141468, A141468.P3389662916050695948.f1, A141468.P3389662916050695948.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163061

/-! ## A163061.P15094551594387764511

`∑[A141468(n+1)+Δ[A007504(n)]]`
-/

namespace A163061.P15094551594387764511
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1) + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163061.P15094551594387764511

namespace A163061

/-- `∑[A141468(n+1)+Δ[A007504(n)]]` -/
def P15094551594387764511.Spec : Prop :=
  ∀ n, P15094551594387764511.a n = A163061 (n + 1)

end A163061

/-! ## A163061.P17163389549331575687

`∑[A000040(n+1)+comp[A151800(n)]]`
-/

namespace A163061.P17163389549331575687
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163061.P17163389549331575687

namespace A163061

/-- `∑[A000040(n+1)+comp[A151800(n)]]` -/
def P17163389549331575687.Spec : Prop :=
  ∀ n, P17163389549331575687.a n = A163061 (n + 1)

end A163061

/-! ## A163061.P16050775001173673714

`∑[A141468(n+1)+A000040(n+1)]`
-/

namespace A163061.P16050775001173673714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1) + A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163061.P16050775001173673714

namespace A163061

/-- `∑[A141468(n+1)+A000040(n+1)]` -/
def P16050775001173673714.Spec : Prop :=
  ∀ n, P16050775001173673714.a n = A163061 (n + 1)

end A163061

/-! ## A163061.P9900826804221048539

`∑[A141468(n+1)+∑[A054541(n+1)]]`
-/

namespace A163061.P9900826804221048539
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1) + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163061.P9900826804221048539

namespace A163061

/-- `∑[A141468(n+1)+∑[A054541(n+1)]]` -/
def P9900826804221048539.Spec : Prop :=
  ∀ n, P9900826804221048539.a n = A163061 (n + 1)

end A163061

/-! ## A163061.P14670738874495765892

`A000040(n+1)+A018252(n)+a(n-1)` with `a(0)=2`
-/

namespace A163061.P14670738874495765892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A000040 (n + 1) + (A018252 n + a (n - 1))

end

end A163061.P14670738874495765892

namespace A163061

/-- `A000040(n+1)+A018252(n)+a(n-1)` -/
def P14670738874495765892.Spec : Prop :=
  ∀ n, P14670738874495765892.a n = A163061 (n + 1)

end A163061

/-! ## A163061.P16709467122670303627

`A051349(n+1)+A071411(n+1)+A051349(n)`
-/

namespace A163061.P16709467122670303627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051349 (n + 1) + (A071411 (n + 1) + A051349 n)

end

end A163061.P16709467122670303627

namespace A163061

/-- `A051349(n+1)+A071411(n+1)+A051349(n)` -/
def P16709467122670303627.Spec : Prop :=
  ∀ n, P16709467122670303627.a n = A163061 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16709467122670303627.correct : P16709467122670303627.Spec := by
  intro n
  simp only [A163061, Nat.add_sub_cancel, A163061.P16709467122670303627.a, A163061.P15581848910612517848.a, A007504, A007504.P14310834286015847203.a, A051349, A051349.P2414547720400107792.a, A071411, A071411.P1894007710603126055.a, A014284, A014284.P18183547548072881472.a, A018252, A018252.P12209368398324920531.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A141468, A141468.P3389662916050695948.f1, A141468.P3389662916050695948.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163061

/-! ## A163061.P14331606214188421550

`A007504(n+1)+A007504(n+1)-A163116(n+1)`
-/

namespace A163061.P14331606214188421550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (n + 1) + (A007504 (n + 1) - A163116 (n + 1))

end

end A163061.P14331606214188421550

namespace A163061

/-- `A007504(n+1)+A007504(n+1)-A163116(n+1)` -/
def P14331606214188421550.Spec : Prop :=
  ∀ n, P14331606214188421550.a n = A163061 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14331606214188421550.correct : P14331606214188421550.Spec := by
  intro n
  simp only [A163061, Nat.add_sub_cancel, A163061.P14331606214188421550.a, A163061.P15581848910612517848.a, A007504, A007504.P14310834286015847203.a, A051349, A051349.P2414547720400107792.a, A163116, A163116.P9298683324671648407.a, A014284, A014284.P18183547548072881472.a, A018252, A018252.P12209368398324920531.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A141468, A141468.P3389662916050695948.f1, A141468.P3389662916050695948.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A163061

/-! ## A163061.P7606283405524574055

`∑[A000040(n+1)+A018252(n+1)]-A018252(n+1)`
-/

namespace A163061.P7606283405524574055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A018252 (n + 1)

end

end A163061.P7606283405524574055

namespace A163061

/-- `∑[A000040(n+1)+A018252(n+1)]-A018252(n+1)` -/
def P7606283405524574055.Spec : Prop :=
  ∀ n, P7606283405524574055.a n = A163061 (n + 1)

end A163061

/-! ## A163061.P6213358393626876273

`A051349(n)+∑[A008578(n+2)]`
-/

namespace A163061.P6213358393626876273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051349 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163061.P6213358393626876273

namespace A163061

/-- `A051349(n)+∑[A008578(n+2)]` -/
def P6213358393626876273.Spec : Prop :=
  ∀ n, P6213358393626876273.a n = A163061 (n + 1)

end A163061

/-! ## A163061.P7523108274426573691

`∑[A141468(n+1)+record[A006530(n+2)]]`
-/

namespace A163061.P7523108274426573691
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1) + f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163061.P7523108274426573691

namespace A163061

/-- `∑[A141468(n+1)+record[A006530(n+2)]]` -/
def P7523108274426573691.Spec : Prop :=
  ∀ n, P7523108274426573691.a n = A163061 (n + 1)

end A163061

/-! ## A163061.P13775976653357667612

`∑[A141468(n+1)+record[A020639(n+2)]]`
-/

namespace A163061.P13775976653357667612
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1) + f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163061.P13775976653357667612

namespace A163061

/-- `∑[A141468(n+1)+record[A020639(n+2)]]` -/
def P13775976653357667612.Spec : Prop :=
  ∀ n, P13775976653357667612.a n = A163061 (n + 1)

end A163061

/-! ## A163061.P7912448651697547069

`∑[A141468(n+1)+record[A000010(n+1)+1]]`
-/

namespace A163061.P7912448651697547069
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1) + f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163061.P7912448651697547069

namespace A163061

/-- `∑[A141468(n+1)+record[A000010(n+1)+1]]` -/
def P7912448651697547069.Spec : Prop :=
  ∀ n, P7912448651697547069.a n = A163061 (n + 1)

end A163061

/-! ## A163061.P6326257430385638979

`∑[A141468(n+1)+eq[1, A001222(n+1)]+1]`
-/

namespace A163061.P6326257430385638979
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1) + (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163061.P6326257430385638979

namespace A163061

/-- `∑[A141468(n+1)+eq[1, A001222(n+1)]+1]` -/
def P6326257430385638979.Spec : Prop :=
  ∀ n, P6326257430385638979.a n = A163061 (n + 1)

end A163061

/-! ## A163061.P17440406959416636985

`∑[A141468(n+1)+eq[2, A000005(n+1)]+1]`
-/

namespace A163061.P17440406959416636985
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1) + (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163061.P17440406959416636985

namespace A163061

/-- `∑[A141468(n+1)+eq[2, A000005(n+1)]+1]` -/
def P17440406959416636985.Spec : Prop :=
  ∀ n, P17440406959416636985.a n = A163061 (n + 1)

end A163061

/-! ## A163061.P5355423237673797998

`A088636(2*(n+1))-A018252(n+1)`
-/

namespace A163061.P5355423237673797998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088636 (2 * (n + 1)) - A018252 (n + 1)

end

end A163061.P5355423237673797998

namespace A163061

/-- `A088636(2*(n+1))-A018252(n+1)` -/
def P5355423237673797998.Spec : Prop :=
  ∀ n, P5355423237673797998.a n = A163061 (n + 1)

end A163061

/-!
# A163062: a(n) = ((3+sqrt(5))*(1+sqrt(5))^n + (3-sqrt(5))*(1-sqrt(5))^n)/2.

The programs for A163062, the canonical program `A163062.P17978508461233644694` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163062 has offset 0).

The definition of A163062 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163062.P12024242945649847262

`ogf((3+2x)/(1-2x-4x^2))`
-/

namespace A163062.P12024242945649847262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 2] [1, -2, -4] n

end

end A163062.P12024242945649847262

namespace A163062

/-- `ogf((3+2x)/(1-2x-4x^2))` -/
def P12024242945649847262.Spec : Prop :=
  ∀ n, P12024242945649847262.a n = A163062 n

/-- Found by the tactic `generating_function`. -/
theorem P12024242945649847262.correct : P12024242945649847262.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163062, Nat.add_sub_cancel, A163062.P12024242945649847262.a, A163062.P17978508461233644694.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163062

/-! ## A163062.P17978508461233644694

`2*a(n-1)+4*a(n-2)` with `a(0)=3, a(1)=8`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163062

/-- `2*a(n-1)+4*a(n-2)` -/
def P17978508461233644694.Spec : Prop :=
  ∀ n, (P17978508461233644694.a n : ℤ) = A163062 n

theorem P17978508461233644694.correct : P17978508461233644694.Spec := by
  intro n
  simp only [A163062]

end A163062

/-! ## A163062.P9642410595231193857

`2^n*A000032(n+2)`
-/

namespace A163062.P9642410595231193857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A000032 (n + 2)

end

end A163062.P9642410595231193857

namespace A163062

/-- `2^n*A000032(n+2)` -/
def P9642410595231193857.Spec : Prop :=
  ∀ n, P9642410595231193857.a n = A163062 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9642410595231193857.correct : P9642410595231193857.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163062] [A163062.P9642410595231193857.a, A163062.P17978508461233644694.a] [A000032, A000032.P8352177345629330861.a]

end A163062

/-! ## A163062.P700014202198469862

`2^n*round(ϕ^(n+2))`
-/

namespace A163062.P700014202198469862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * SequenceMachineLib.roundAway (Real.goldenRatio ^ (n + 2))

end

end A163062.P700014202198469862

namespace A163062

/-- `2^n*round(ϕ^(n+2))` -/
def P700014202198469862.Spec : Prop :=
  ∀ n, P700014202198469862.a n = A163062 n

end A163062

/-! ## A163062.P9871852303790377508

`2*(a(n-1)+2*a(n-2))` with `a(0)=3, a(1)=8`
-/

namespace A163062.P9871852303790377508
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 8] fun n a =>
  2 * (a (n - 1) + 2 * a (n - 2))

end

end A163062.P9871852303790377508

namespace A163062

/-- `2*(a(n-1)+2*a(n-2))` -/
def P9871852303790377508.Spec : Prop :=
  ∀ n, (P9871852303790377508.a n : ℤ) = A163062 n

/-- Found by the tactic `unfold_ring`. -/
theorem P9871852303790377508.correct : P9871852303790377508.Spec := by
  intro n
  simp only [A163062, Nat.add_sub_cancel, A163062.P9871852303790377508.a, A163062.P17978508461233644694.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A163062

/-! ## A163062.P13382200052899979523

`abs(2*(3*a(n-2)-(a(n-2)-a(n-1))))` with `a(0)=3, a(1)=8`
-/

namespace A163062.P13382200052899979523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 8] fun n a =>
  |2 * (3 * a (n - 2) - (a (n - 2) - a (n - 1)))|

end

end A163062.P13382200052899979523

namespace A163062

/-- `abs(2*(3*a(n-2)-(a(n-2)-a(n-1))))` -/
def P13382200052899979523.Spec : Prop :=
  ∀ n, P13382200052899979523.a n = A163062 n

end A163062

/-! ## A163062.P10232863248640466743

`5*A081057(n)-2`
-/

namespace A163062.P10232863248640466743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A081057 n - 2

end

end A163062.P10232863248640466743

namespace A163062

/-- `5*A081057(n)-2` -/
def P10232863248640466743.Spec : Prop :=
  ∀ n, P10232863248640466743.a n = A163062 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10232863248640466743.correct : P10232863248640466743.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163062] [A163062.P10232863248640466743.a, A163062.P17978508461233644694.a] [A081057, A081057.P5179079917279485014.a]

end A163062

/-! ## A163062.P2460372222848946406

`A206687(n+2)-a(n-1)` with `a(0)=3`
-/

namespace A163062.P2460372222848946406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A206687 (n + 2) - a (n - 1)

end

end A163062.P2460372222848946406

namespace A163062

/-- `A206687(n+2)-a(n-1)` -/
def P2460372222848946406.Spec : Prop :=
  ∀ n, P2460372222848946406.a n = A163062 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2460372222848946406.correct : P2460372222848946406.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163062] [A163062.P2460372222848946406.a, A163062.P17978508461233644694.a] [A206687, A206687.P16453401065483792388.a]

end A163062

/-! ## A163062.P6752442712446137218

`∑{#}[n, C(n, #)*A163114(#+1)]`
-/

namespace A163062.P6752442712446137218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A163114 (k + 1)

end

end A163062.P6752442712446137218

namespace A163062

/-- `∑{#}[n, C(n, #)*A163114(#+1)]` -/
def P6752442712446137218.Spec : Prop :=
  ∀ n, P6752442712446137218.a n = A163062 n

end A163062

/-! ## A163062.P6904543517528848844

`A162770(n)+A084057(n)`
-/

namespace A163062.P6904543517528848844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162770 n + A084057 n

end

end A163062.P6904543517528848844

namespace A163062

/-- `A162770(n)+A084057(n)` -/
def P6904543517528848844.Spec : Prop :=
  ∀ n, P6904543517528848844.a n = A163062 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6904543517528848844.correct : P6904543517528848844.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163062] [A163062.P6904543517528848844.a, A163062.P17978508461233644694.a] [A084057, A084057.P15831015062418186845.a, A162770, A162770.P15909884501773232748.a]

end A163062

/-! ## A163062.P13284240523985867275

`A163069(n)-A084057(n)`
-/

namespace A163062.P13284240523985867275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163069 n - A084057 n

end

end A163062.P13284240523985867275

namespace A163062

/-- `A163069(n)-A084057(n)` -/
def P13284240523985867275.Spec : Prop :=
  ∀ n, P13284240523985867275.a n = A163062 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13284240523985867275.correct : P13284240523985867275.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163062] [A163062.P13284240523985867275.a, A163062.P17978508461233644694.a] [A084057, A084057.P15831015062418186845.a, A163069, A163069.P4679564003503012842.a]

end A163062

/-! ## A163062.P8334462324262620326

`A087131(n)+A084057(n+1)`
-/

namespace A163062.P8334462324262620326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087131 n + A084057 (n + 1)

end

end A163062.P8334462324262620326

namespace A163062

/-- `A087131(n)+A084057(n+1)` -/
def P8334462324262620326.Spec : Prop :=
  ∀ n, P8334462324262620326.a n = A163062 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8334462324262620326.correct : P8334462324262620326.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163062] [A163062.P8334462324262620326.a, A163062.P17978508461233644694.a] [A084057, A084057.P15831015062418186845.a, A087131, A087131.P12842770828918022610.a, A000032, A000032.P8352177345629330861.a]

end A163062

/-! ## A163062.P501462552678153647

`A103435(n+1)+A087206(n)`
-/

namespace A163062.P501462552678153647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103435 (n + 1) + A087206 n

end

end A163062.P501462552678153647

namespace A163062

/-- `A103435(n+1)+A087206(n)` -/
def P501462552678153647.Spec : Prop :=
  ∀ n, P501462552678153647.a n = A163062 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P501462552678153647.correct : P501462552678153647.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163062] [A163062.P501462552678153647.a, A163062.P17978508461233644694.a] [A087206, A087206.P3833868936067658996.a, A103435, A103435.P5733607655013083088.a, A000045, A000045.P11838749114346432762.a]

end A163062

/-! ## A163062.P17787116403719454062

`A081057(n)+A014334(n+2)`
-/

namespace A163062.P17787116403719454062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081057 n + A014334 (n + 2)

end

end A163062.P17787116403719454062

namespace A163062

/-- `A081057(n)+A014334(n+2)` -/
def P17787116403719454062.Spec : Prop :=
  ∀ n, P17787116403719454062.a n = A163062 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17787116403719454062.correct : P17787116403719454062.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163062] [A163062.P17787116403719454062.a, A163062.P17978508461233644694.a] [A014334, A014334.P13857905234463766476.a, A081057, A081057.P5179079917279485014.a]

end A163062

/-! ## A163062.P15039376134814395091

`A063782(n+1)-A103435(n)`
-/

namespace A163062.P15039376134814395091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063782 (n + 1) - A103435 n

end

end A163062.P15039376134814395091

namespace A163062

/-- `A063782(n+1)-A103435(n)` -/
def P15039376134814395091.Spec : Prop :=
  ∀ n, P15039376134814395091.a n = A163062 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15039376134814395091.correct : P15039376134814395091.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163062] [A163062.P15039376134814395091.a, A163062.P17978508461233644694.a] [A063782, A063782.P750457964841289750.a, A103435, A103435.P5733607655013083088.a, A000045, A000045.P11838749114346432762.a]

end A163062

/-! ## A163062.P2675025899035433391

`A063727(n)+2*A063782(n)`
-/

namespace A163062.P2675025899035433391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063727 n + 2 * A063782 n

end

end A163062.P2675025899035433391

namespace A163062

/-- `A063727(n)+2*A063782(n)` -/
def P2675025899035433391.Spec : Prop :=
  ∀ n, P2675025899035433391.a n = A163062 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2675025899035433391.correct : P2675025899035433391.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163062] [A163062.P2675025899035433391.a, A163062.P17978508461233644694.a] [A063727, A063727.P4628812826446673500.a, A063782, A063782.P750457964841289750.a]

end A163062

/-! ## A163062.P12860055780725608922

`A087206(n)+2*A063727(n)`
-/

namespace A163062.P12860055780725608922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087206 n + 2 * A063727 n

end

end A163062.P12860055780725608922

namespace A163062

/-- `A087206(n)+2*A063727(n)` -/
def P12860055780725608922.Spec : Prop :=
  ∀ n, P12860055780725608922.a n = A163062 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12860055780725608922.correct : P12860055780725608922.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163062] [A163062.P12860055780725608922.a, A163062.P17978508461233644694.a] [A063727, A063727.P4628812826446673500.a, A087206, A087206.P3833868936067658996.a]

end A163062

/-! ## A163062.P2858775345005208334

`A162770(n)+A087131(n)/2`
-/

namespace A163062.P2858775345005208334
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162770 n : ℚ) + (A087131 n : ℚ) / 2

end

end A163062.P2858775345005208334

namespace A163062

/-- `A162770(n)+A087131(n)/2` -/
def P2858775345005208334.Spec : Prop :=
  ∀ n, P2858775345005208334.a n = (A163062 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2858775345005208334.correct : P2858775345005208334.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163062] [A163062.P2858775345005208334.a, A163062.P17978508461233644694.a] [A087131, A087131.P12842770828918022610.a, A162770, A162770.P15909884501773232748.a, A000032, A000032.P8352177345629330861.a]

end A163062

/-! ## A163062.P17657784833983169766

`A163069(n)-A087131(n)/2`
-/

namespace A163062.P17657784833983169766
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163069 n : ℚ) - (A087131 n : ℚ) / 2

end

end A163062.P17657784833983169766

namespace A163062

/-- `A163069(n)-A087131(n)/2` -/
def P17657784833983169766.Spec : Prop :=
  ∀ n, P17657784833983169766.a n = (A163062 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17657784833983169766.correct : P17657784833983169766.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163062] [A163062.P17657784833983169766.a, A163062.P17978508461233644694.a] [A087131, A087131.P12842770828918022610.a, A163069, A163069.P4679564003503012842.a, A000032, A000032.P8352177345629330861.a]

end A163062

/-! ## A163062.P14667154201374168460

`A084057(n+1)+Δ[A006483(n)]`
-/

namespace A163062.P14667154201374168460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006483 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084057 (n + 1) + (f1 (n + 1) - f1 n)

end

end A163062.P14667154201374168460

namespace A163062

/-- `A084057(n+1)+Δ[A006483(n)]` -/
def P14667154201374168460.Spec : Prop :=
  ∀ n, P14667154201374168460.a n = A163062 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14667154201374168460.correct : P14667154201374168460.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163062] [A163062.P14667154201374168460.f1, A163062.P14667154201374168460.a, A163062.P17978508461233644694.a] [A006483, A006483.P1423349417915343725.a, A084057, A084057.P15831015062418186845.a, A000045, A000045.P11838749114346432762.a]

end A163062

/-!
# A163063: Lucas(3n+2) = Fibonacci(3n+1) + Fibonacci(3n+3).

The programs for A163063, the canonical program `A163063.P6713968383257800032` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163063 has offset 0).

The definition of A163063 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000032(3*n+2)` (program `A163063.P6713968383257800032`, by `A163063.P6713968383257800032.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A163063.P6871929884168920553

`ogf((3-x)/(1-4x-x^2))`
-/

namespace A163063.P6871929884168920553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -1] [1, -4, -1] n

end

end A163063.P6871929884168920553

namespace A163063

/-- `ogf((3-x)/(1-4x-x^2))` -/
def P6871929884168920553.Spec : Prop :=
  ∀ n, P6871929884168920553.a n = A163063 n

end A163063

/-! ## A163063.P13070145835208790261

`4*a(n-1)+a(n-2)` with `a(0)=3, a(1)=11`
-/

namespace A163063.P13070145835208790261
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 11] fun n a =>
  4 * a (n - 1) + a (n - 2)

end

end A163063.P13070145835208790261

namespace A163063

/-- `4*a(n-1)+a(n-2)` -/
def P13070145835208790261.Spec : Prop :=
  ∀ n, (P13070145835208790261.a n : ℤ) = A163063 n

end A163063

/-! ## A163063.P6713968383257800032

`A000032(3*n+2)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A163063

/-- `A000032(3*n+2)` -/
def P6713968383257800032.Spec : Prop :=
  ∀ n, P6713968383257800032.a n = A163063 n

theorem P6713968383257800032.correct : P6713968383257800032.Spec := by
  intro n
  simp only [A163063]

end A163063

/-! ## A163063.P708691388582827604

`A033887(n)+A014445(n+1)`
-/

namespace A163063.P708691388582827604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033887 n + A014445 (n + 1)

end

end A163063.P708691388582827604

namespace A163063

/-- `A033887(n)+A014445(n+1)` -/
def P708691388582827604.Spec : Prop :=
  ∀ n, P708691388582827604.a n = A163063 n

end A163063

/-! ## A163063.P12925017448637055317

`A000045(3*n+1)+A000045(3*n+3)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A163063.P12925017448637055317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (3 * n + 1) + A000045 (3 * n + 3)

end

end A163063.P12925017448637055317

namespace A163063

/-- `A000045(3*n+1)+A000045(3*n+3)` -/
def P12925017448637055317.Spec : Prop :=
  ∀ n, P12925017448637055317.a n = A163063 n

end A163063

/-! ## A163063.P8908848674773481352

`round(ϕ^(3*n+2))`
-/

namespace A163063.P8908848674773481352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.goldenRatio ^ (3 * n + 2))

end

end A163063.P8908848674773481352

namespace A163063

/-- `round(ϕ^(3*n+2))` -/
def P8908848674773481352.Spec : Prop :=
  ∀ n, P8908848674773481352.a n = A163063 n

end A163063

/-! ## A163063.P9573770200673135795

`or(1, floor(ϕ^(2*n+n+2)))`
-/

namespace A163063.P9573770200673135795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ⌊Real.goldenRatio ^ (2 * n + (n + 2))⌋

end

end A163063.P9573770200673135795

namespace A163063

/-- `or(1, floor(ϕ^(2*n+n+2)))` -/
def P9573770200673135795.Spec : Prop :=
  ∀ n, P9573770200673135795.a n = A163063 n

end A163063

/-! ## A163063.P8261507585660514602

`A082587(6*n)`
-/

namespace A163063.P8261507585660514602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082587 (6 * n)

end

end A163063.P8261507585660514602

namespace A163063

/-- `A082587(6*n)` -/
def P8261507585660514602.Spec : Prop :=
  ∀ n, P8261507585660514602.a n = A163063 n

end A163063

/-! ## A163063.P14828478633455169045

`A014447(Δ[n²])`
-/

namespace A163063.P14828478633455169045
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014447 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A163063.P14828478633455169045

namespace A163063

/-- `A014447(Δ[n²])` -/
def P14828478633455169045.Spec : Prop :=
  ∀ n, P14828478633455169045.a n = A163063 n

end A163063

/-! ## A163063.P16467929746219610214

`Δ[A048876(n)/2]`
-/

namespace A163063.P16467929746219610214
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048876 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A163063.P16467929746219610214

namespace A163063

/-- `Δ[A048876(n)/2]` -/
def P16467929746219610214.Spec : Prop :=
  ∀ n, P16467929746219610214.a n = (A163063 n : ℚ)

end A163063

/-! ## A163063.P632256559117893103

`Δ[A100886(3*n)]`
-/

namespace A163063.P632256559117893103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100886 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A163063.P632256559117893103

namespace A163063

/-- `Δ[A100886(3*n)]` -/
def P632256559117893103.Spec : Prop :=
  ∀ n, P632256559117893103.a n = A163063 n

end A163063

/-! ## A163063.P8095329586536446800

`Δ[A173714(3*n)]`
-/

namespace A163063.P8095329586536446800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173714 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A163063.P8095329586536446800

namespace A163063

/-- `Δ[A173714(3*n)]` -/
def P8095329586536446800.Spec : Prop :=
  ∀ n, P8095329586536446800.a n = A163063 n

end A163063

/-! ## A163063.P4659399871240411042

`A254729(3*(n+1))`
-/

namespace A163063.P4659399871240411042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254729 (3 * (n + 1))

end

end A163063.P4659399871240411042

namespace A163063

/-- `A254729(3*(n+1))` -/
def P4659399871240411042.Spec : Prop :=
  ∀ n, P4659399871240411042.a n = A163063 n

end A163063

/-! ## A163063.P12021277365781073432

`2*A306672(n)-1`
-/

namespace A163063.P12021277365781073432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A306672 n - 1

end

end A163063.P12021277365781073432

namespace A163063

/-- `2*A306672(n)-1` -/
def P12021277365781073432.Spec : Prop :=
  ∀ n, P12021277365781073432.a n = A163063 n

end A163063

/-! ## A163063.P4473706839871028334

`A000204(3*n+2)`
-/

namespace A163063.P4473706839871028334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000204 (3 * n + 2)

end

end A163063.P4473706839871028334

namespace A163063

/-- `A000204(3*n+2)` -/
def P4473706839871028334.Spec : Prop :=
  ∀ n, P4473706839871028334.a n = A163063 n

end A163063

/-! ## A163063.P8694706661844706536

`A014739(3*n)+2`
-/

namespace A163063.P8694706661844706536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014739 (3 * n) + 2

end

end A163063.P8694706661844706536

namespace A163063

/-- `A014739(3*n)+2` -/
def P8694706661844706536.Spec : Prop :=
  ∀ n, P8694706661844706536.a n = A163063 n

end A163063

/-! ## A163063.P1801703504821514829

`A080023(3*n+2)`
-/

namespace A163063.P1801703504821514829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080023 (3 * n + 2)

end

end A163063.P1801703504821514829

namespace A163063

/-- `A080023(3*n+2)` -/
def P1801703504821514829.Spec : Prop :=
  ∀ n, P1801703504821514829.a n = A163063 n

end A163063

/-! ## A163063.P7264508930595884533

`A169985(3*n+2)`
-/

namespace A163063.P7264508930595884533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169985 (3 * n + 2)

end

end A163063.P7264508930595884533

namespace A163063

/-- `A169985(3*n+2)` -/
def P7264508930595884533.Spec : Prop :=
  ∀ n, P7264508930595884533.a n = A163063 n

end A163063

/-! ## A163063.P8107488937099441832

`A232965(3*n+2)`
-/

namespace A163063.P8107488937099441832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232965 (3 * n + 2)

end

end A163063.P8107488937099441832

namespace A163063

/-- `A232965(3*n+2)` -/
def P8107488937099441832.Spec : Prop :=
  ∀ n, P8107488937099441832.a n = A163063 n

end A163063

/-! ## A163063.P4361197959613092613

`A302675(3*n+2)`
-/

namespace A163063.P4361197959613092613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302675 (3 * n + 2)

end

end A163063.P4361197959613092613

namespace A163063

/-- `A302675(3*n+2)` -/
def P4361197959613092613.Spec : Prop :=
  ∀ n, P4361197959613092613.a n = A163063 n

end A163063

/-!
# A163064: a(n) = ((3+sqrt(5))*(4+sqrt(5))^n + (3-sqrt(5))*(4-sqrt(5))^n)/2.

The programs for A163064, the canonical program `A163064.P16938046952969685604` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163064 has offset 0).

The definition of A163064 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163064.P3036634390836173842

`ogf((3-7x)/(1-8x+11x^2))`
-/

namespace A163064.P3036634390836173842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -7] [1, -8, 11] n

end

end A163064.P3036634390836173842

namespace A163064

/-- `ogf((3-7x)/(1-8x+11x^2))` -/
def P3036634390836173842.Spec : Prop :=
  ∀ n, P3036634390836173842.a n = A163064 n

/-- Found by the tactic `generating_function`. -/
theorem P3036634390836173842.correct : P3036634390836173842.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163064, Nat.add_sub_cancel, A163064.P3036634390836173842.a, A163064.P16938046952969685604.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163064

/-! ## A163064.P16938046952969685604

`8*a(n-1)-11*a(n-2)` with `a(0)=3, a(1)=17`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163064

/-- `8*a(n-1)-11*a(n-2)` -/
def P16938046952969685604.Spec : Prop :=
  ∀ n, P16938046952969685604.a n = A163064 n

theorem P16938046952969685604.correct : P16938046952969685604.Spec := by
  intro n
  simp only [A163064]

end A163064

/-! ## A163064.P5183476854108674088

`Δ[A108404(n)]`
-/

namespace A163064.P5183476854108674088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108404 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A163064.P5183476854108674088

namespace A163064

/-- `Δ[A108404(n)]` -/
def P5183476854108674088.Spec : Prop :=
  ∀ n, P5183476854108674088.a n = A163064 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5183476854108674088.correct : P5183476854108674088.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163064] [A163064.P5183476854108674088.f1, A163064.P5183476854108674088.a, A163064.P16938046952969685604.a] [A108404, A108404.P9114071790083834879.a]

end A163064

/-! ## A163064.P720979806175706721

`Δ[A292466(∑[n+2]-1)]`
-/

namespace A163064.P720979806175706721
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292466 (∑ j ∈ Finset.range (n + 1), f2 j - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A163064.P720979806175706721

namespace A163064

/-- `Δ[A292466(∑[n+2]-1)]` -/
def P720979806175706721.Spec : Prop :=
  ∀ n, P720979806175706721.a n = A163064 n

end A163064

/-! ## A163064.P2239494969154029236

`A162772(n)+A108404(n)`
-/

namespace A163064.P2239494969154029236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162772 n + A108404 n

end

end A163064.P2239494969154029236

namespace A163064

/-- `A162772(n)+A108404(n)` -/
def P2239494969154029236.Spec : Prop :=
  ∀ n, P2239494969154029236.a n = A163064 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2239494969154029236.correct : P2239494969154029236.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163064] [A163064.P2239494969154029236.a, A163064.P16938046952969685604.a] [A108404, A108404.P9114071790083834879.a, A162772, A162772.P15478155942486913829.a]

end A163064

/-! ## A163064.P15744307900273513705

`A108404(n+1)-A108404(n)`
-/

namespace A163064.P15744307900273513705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108404 (n + 1) - A108404 n

end

end A163064.P15744307900273513705

namespace A163064

/-- `A108404(n+1)-A108404(n)` -/
def P15744307900273513705.Spec : Prop :=
  ∀ n, P15744307900273513705.a n = A163064 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15744307900273513705.correct : P15744307900273513705.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163064] [A163064.P15744307900273513705.a, A163064.P16938046952969685604.a] [A108404, A108404.P9114071790083834879.a]

end A163064

/-! ## A163064.P18034232261201225231

`2*A162772(n)-A162769(n)`
-/

namespace A163064.P18034232261201225231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A162772 n - A162769 n

end

end A163064.P18034232261201225231

namespace A163064

/-- `2*A162772(n)-A162769(n)` -/
def P18034232261201225231.Spec : Prop :=
  ∀ n, P18034232261201225231.a n = A163064 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18034232261201225231.correct : P18034232261201225231.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163064] [A163064.P18034232261201225231.a, A163064.P16938046952969685604.a] [A162769, A162769.P16208698405130740683.a, A162772, A162772.P15478155942486913829.a]

end A163064

/-! ## A163064.P15987468823234741589

`((3+sqrt(5))*(4+sqrt(5))^n+(3-sqrt(5))*(4-sqrt(5))^n)/2`
-/

namespace A163064.P15987468823234741589
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((3 + Real.sqrt (5 : ℝ)) * (4 + Real.sqrt (5 : ℝ)) ^ n + (3 - Real.sqrt (5 : ℝ)) * (4 - Real.sqrt (5 : ℝ)) ^ n) / 2

end

end A163064.P15987468823234741589

namespace A163064

/-- `((3+sqrt(5))*(4+sqrt(5))^n+(3-sqrt(5))*(4-sqrt(5))^n)/2` -/
def P15987468823234741589.Spec : Prop :=
  ∀ n, P15987468823234741589.a n = (A163064 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P15987468823234741589.correct : P15987468823234741589.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A163064, Nat.add_sub_cancel, A163064.P15987468823234741589.a, A163064.P16938046952969685604.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A163064, Nat.add_sub_cancel, A163064.P15987468823234741589.a, A163064.P16938046952969685604.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A163064

/-!
# A163065: a(n) = ((3+sqrt(5))*(5+sqrt(5))^n + (3-sqrt(5))*(5-sqrt(5))^n)/2.

The programs for A163065, the canonical program `A163065.P10231856712595889122` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163065 has offset 0).

The definition of A163065 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((3+sqrt(5))*(5+sqrt(5))^n+(3-sqrt(5))*(5-sqrt(5))^n)/2` (program `A163065.P8748258416705986480`, by `A163065.P8748258416705986480.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A163065.P13895867846570093765

`ogf((3-10x)/(1-10x+20x^2))`
-/

namespace A163065.P13895867846570093765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -10] [1, -10, 20] n

end

end A163065.P13895867846570093765

namespace A163065

/-- `ogf((3-10x)/(1-10x+20x^2))` -/
def P13895867846570093765.Spec : Prop :=
  ∀ n, P13895867846570093765.a n = A163065 n

/-- Found by the tactic `generating_function`. -/
theorem P13895867846570093765.correct : P13895867846570093765.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163065, Nat.add_sub_cancel, A163065.P13895867846570093765.a, A163065.P10231856712595889122.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163065

/-! ## A163065.P10231856712595889122

`10*a(n-1)-20*a(n-2)` with `a(0)=3, a(1)=20`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163065

/-- `10*a(n-1)-20*a(n-2)` -/
def P10231856712595889122.Spec : Prop :=
  ∀ n, P10231856712595889122.a n = A163065 n

theorem P10231856712595889122.correct : P10231856712595889122.Spec := by
  intro n
  simp only [A163065]

end A163065

/-! ## A163065.P8748258416705986480

`((3+sqrt(5))*(5+sqrt(5))^n+(3-sqrt(5))*(5-sqrt(5))^n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A163065.P8748258416705986480
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((3 + Real.sqrt (5 : ℝ)) * (5 + Real.sqrt (5 : ℝ)) ^ n + (3 - Real.sqrt (5 : ℝ)) * (5 - Real.sqrt (5 : ℝ)) ^ n) / 2

end

end A163065.P8748258416705986480

namespace A163065

/-- `((3+sqrt(5))*(5+sqrt(5))^n+(3-sqrt(5))*(5-sqrt(5))^n)/2` -/
def P8748258416705986480.Spec : Prop :=
  ∀ n, P8748258416705986480.a n = (A163065 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P8748258416705986480.correct : P8748258416705986480.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A163065, Nat.add_sub_cancel, A163065.P8748258416705986480.a, A163065.P10231856712595889122.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A163065, Nat.add_sub_cancel, A163065.P8748258416705986480.a, A163065.P10231856712595889122.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A163065

/-! ## A163065.P7205438549597737713

`2^n*A081567(n+1)`
-/

namespace A163065.P7205438549597737713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A081567 (n + 1)

end

end A163065.P7205438549597737713

namespace A163065

/-- `2^n*A081567(n+1)` -/
def P7205438549597737713.Spec : Prop :=
  ∀ n, P7205438549597737713.a n = A163065 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7205438549597737713.correct : P7205438549597737713.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163065] [A163065.P7205438549597737713.a, A163065.P10231856712595889122.a] [A081567, A081567.P17864537435507841872.a]

end A163065

/-! ## A163065.P134921533138652938

`∑{#}[n, C(n, #)*A163064(#)]`
-/

namespace A163065.P134921533138652938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A163064 k

end

end A163065.P134921533138652938

namespace A163065

/-- `∑{#}[n, C(n, #)*A163064(#)]` -/
def P134921533138652938.Spec : Prop :=
  ∀ n, P134921533138652938.a n = A163065 n

end A163065

/-! ## A163065.P7524761801004508877

`2^(n-1)*A147748(n+2)`
-/

namespace A163065.P7524761801004508877
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A147748 (n + 2) : ℚ)

end

end A163065.P7524761801004508877

namespace A163065

/-- `2^(n-1)*A147748(n+2)` -/
def P7524761801004508877.Spec : Prop :=
  ∀ n, P7524761801004508877.a n = (A163065 n : ℚ)

end A163065

/-! ## A163065.P8255617466046172732

`A162773(n)+A090139(n)`
-/

namespace A163065.P8255617466046172732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162773 n + A090139 n

end

end A163065.P8255617466046172732

namespace A163065

/-- `A162773(n)+A090139(n)` -/
def P8255617466046172732.Spec : Prop :=
  ∀ n, P8255617466046172732.a n = A163065 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8255617466046172732.correct : P8255617466046172732.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163065] [A163065.P8255617466046172732.a, A163065.P10231856712595889122.a] [A090139, A090139.P5993491295510661191.a, A162773, A162773.P4225715485796992431.a]

end A163065

/-! ## A163065.P5794775585551522940

`Δ[A020876(n)]*A000079(n)`
-/

namespace A163065.P5794775585551522940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020876 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000079 n

end

end A163065.P5794775585551522940

namespace A163065

/-- `Δ[A020876(n)]*A000079(n)` -/
def P5794775585551522940.Spec : Prop :=
  ∀ n, P5794775585551522940.a n = A163065 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5794775585551522940.correct : P5794775585551522940.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163065] [A163065.P5794775585551522940.f1, A163065.P5794775585551522940.a, A163065.P10231856712595889122.a] [A000079, A000079.P10855139691139572931.a, A020876, A020876.P14077743003153328435.a]

end A163065

/-! ## A163065.P10202426792073983390

`A080878(n+2)*A268100(n)`
-/

namespace A163065.P10202426792073983390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080878 (n + 2) * A268100 n

end

end A163065.P10202426792073983390

namespace A163065

/-- `A080878(n+2)*A268100(n)` -/
def P10202426792073983390.Spec : Prop :=
  ∀ n, P10202426792073983390.a n = A163065 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10202426792073983390.correct : P10202426792073983390.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163065] [A163065.P10202426792073983390.a, A163065.P10231856712595889122.a] [A080878, A080878.P2200094174464789267.a, A268100, A268100.P1585747916379144754.a]

end A163065

/-! ## A163065.P4982479836929245138

`A090139(n+1)-2*A090139(n)`
-/

namespace A163065.P4982479836929245138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090139 (n + 1) - 2 * A090139 n

end

end A163065.P4982479836929245138

namespace A163065

/-- `A090139(n+1)-2*A090139(n)` -/
def P4982479836929245138.Spec : Prop :=
  ∀ n, P4982479836929245138.a n = A163065 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4982479836929245138.correct : P4982479836929245138.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163065] [A163065.P4982479836929245138.a, A163065.P10231856712595889122.a] [A090139, A090139.P5993491295510661191.a]

end A163065

/-! ## A163065.P10752909131020343431

`A093145(n+1)+A093123(n+1)/2`
-/

namespace A163065.P10752909131020343431
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A093145 (n + 1) : ℚ) + (A093123 (n + 1) : ℚ) / 2

end

end A163065.P10752909131020343431

namespace A163065

/-- `A093145(n+1)+A093123(n+1)/2` -/
def P10752909131020343431.Spec : Prop :=
  ∀ n, P10752909131020343431.a n = (A163065 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10752909131020343431.correct : P10752909131020343431.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163065] [A163065.P10752909131020343431.a, A163065.P10231856712595889122.a] [A093123, A093123.P8087304089970880975.a, A093145, A093145.P17536245033066901900.a, A093129, A093129.P8083823090599297839.a]

end A163065

/-! ## A163065.P13696062560014805275

`A090139(n+1)-A093123(n+1)/2`
-/

namespace A163065.P13696062560014805275
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090139 (n + 1) : ℚ) - (A093123 (n + 1) : ℚ) / 2

end

end A163065.P13696062560014805275

namespace A163065

/-- `A090139(n+1)-A093123(n+1)/2` -/
def P13696062560014805275.Spec : Prop :=
  ∀ n, P13696062560014805275.a n = (A163065 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13696062560014805275.correct : P13696062560014805275.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163065] [A163065.P13696062560014805275.a, A163065.P10231856712595889122.a] [A090139, A090139.P5993491295510661191.a, A093123, A093123.P8087304089970880975.a, A093129, A093129.P8083823090599297839.a]

end A163065

/-! ## A163065.P10555313969160432288

`A093132(n+1)/2-A093145(n+1)`
-/

namespace A163065.P10555313969160432288
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A093132 (n + 1) : ℚ) / 2 - (A093145 (n + 1) : ℚ)

end

end A163065.P10555313969160432288

namespace A163065

/-- `A093132(n+1)/2-A093145(n+1)` -/
def P10555313969160432288.Spec : Prop :=
  ∀ n, P10555313969160432288.a n = (A163065 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10555313969160432288.correct : P10555313969160432288.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163065] [A163065.P10555313969160432288.a, A163065.P10231856712595889122.a] [A093132, A093132.P2470619464986815204.a, A093145, A093145.P17536245033066901900.a]

end A163065

/-! ## A163065.P18391950614876083119

`A016116(2*n)*A178381(2*n+3)`
-/

namespace A163065.P18391950614876083119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (2 * n) * A178381 (2 * n + 3)

end

end A163065.P18391950614876083119

namespace A163065

/-- `A016116(2*n)*A178381(2*n+3)` -/
def P18391950614876083119.Spec : Prop :=
  ∀ n, P18391950614876083119.a n = A163065 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18391950614876083119.correct : P18391950614876083119.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163065] [A163065.P18391950614876083119.a, A163065.P10231856712595889122.a] [A016116, A016116.P661627231399665482.a, A178381, A178381.P7048481444014556393.a]

end A163065

/-! ## A163065.P6062210551264446052

`lcm(A128018(n+1)/2, A081567(n+1))`
-/

namespace A163065.P6062210551264446052
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.roundAway ((A128018 (n + 1) : ℚ) / 2)) (A081567 (n + 1))

end

end A163065.P6062210551264446052

namespace A163065

/-- `lcm(A128018(n+1)/2, A081567(n+1))` -/
def P6062210551264446052.Spec : Prop :=
  ∀ n, (P6062210551264446052.a n : ℤ) = A163065 n

end A163065

/-! ## A163065.P12108856536496254975

`A000079(n)*A178381(A144396(n+1))`
-/

namespace A163065.P12108856536496254975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A178381 (A144396 (n + 1)).toNat

end

end A163065.P12108856536496254975

namespace A163065

/-- `A000079(n)*A178381(A144396(n+1))` -/
def P12108856536496254975.Spec : Prop :=
  ∀ n, P12108856536496254975.a n = A163065 n

end A163065

/-! ## A163065.P14517249960517902056

`A081567(n+1)/A093129(n)*A093123(n)`
-/

namespace A163065.P14517249960517902056
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A081567 (n + 1) : ℚ) / (A093129 n : ℚ) * (A093123 n : ℚ)

end

end A163065.P14517249960517902056

namespace A163065

/-- `A081567(n+1)/A093129(n)*A093123(n)` -/
def P14517249960517902056.Spec : Prop :=
  ∀ n, P14517249960517902056.a n = (A163065 n : ℚ)

end A163065

/-! ## A163065.P7975092475996813642

`A081567(n+1)+A000225(n)*A081567(n+1)`
-/

namespace A163065.P7975092475996813642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081567 (n + 1) + A000225 n * A081567 (n + 1)

end

end A163065.P7975092475996813642

namespace A163065

/-- `A081567(n+1)+A000225(n)*A081567(n+1)` -/
def P7975092475996813642.Spec : Prop :=
  ∀ n, P7975092475996813642.a n = A163065 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7975092475996813642.correct : P7975092475996813642.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163065] [A163065.P7975092475996813642.a, A163065.P10231856712595889122.a] [A000225, A000225.P6535533121115206393.a, A081567, A081567.P17864537435507841872.a]

end A163065

/-! ## A163065.P5945145443134565667

`(A093131(n+1)+A093129(n+1))*A011782(n+1)`
-/

namespace A163065.P5945145443134565667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A093131 (n + 1) + A093129 (n + 1)) * A011782 (n + 1)

end

end A163065.P5945145443134565667

namespace A163065

/-- `(A093131(n+1)+A093129(n+1))*A011782(n+1)` -/
def P5945145443134565667.Spec : Prop :=
  ∀ n, P5945145443134565667.a n = A163065 n

end A163065

/-!
# A163066: a(n) = 12*a(n-1) - 31*a(n-2) for n > 1; a(0) = 2, a(1) = 17.

The programs for A163066, the canonical program `A163066.P6030062631914876076` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163066 has offset 0).

The definition of A163066 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `12*a(n-1)-31*a(n-2)` (program `A163066.P6030062631914876076`, by `A163066.P6030062631914876076.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A163066.P3119998839537986383

`ogf((2-7x)/(1-12x+31x^2))`
-/

namespace A163066.P3119998839537986383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -7] [1, -12, 31] n

end

end A163066.P3119998839537986383

namespace A163066

/-- `ogf((2-7x)/(1-12x+31x^2))` -/
def P3119998839537986383.Spec : Prop :=
  ∀ n, P3119998839537986383.a n = A163066 n

/-- Found by the tactic `generating_function`. -/
theorem P3119998839537986383.correct : P3119998839537986383.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163066, Nat.add_sub_cancel, A163066.P3119998839537986383.a, A163066.P6030062631914876076.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163066

/-! ## A163066.P6030062631914876076

`12*a(n-1)-31*a(n-2)` with `a(0)=2, a(1)=17`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163066

/-- `12*a(n-1)-31*a(n-2)` -/
def P6030062631914876076.Spec : Prop :=
  ∀ n, P6030062631914876076.a n = A163066 n

theorem P6030062631914876076.correct : P6030062631914876076.Spec := by
  intro n
  simp only [A163066]

end A163066

/-! ## A163066.P2480622836397651185

`((2+sqrt(5))*(6+sqrt(5))^n+(2-sqrt(5))*(6-sqrt(5))^n)/2`
-/

namespace A163066.P2480622836397651185
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((2 + Real.sqrt (5 : ℝ)) * (6 + Real.sqrt (5 : ℝ)) ^ n + (2 - Real.sqrt (5 : ℝ)) * (6 - Real.sqrt (5 : ℝ)) ^ n) / 2

end

end A163066.P2480622836397651185

namespace A163066

/-- `((2+sqrt(5))*(6+sqrt(5))^n+(2-sqrt(5))*(6-sqrt(5))^n)/2` -/
def P2480622836397651185.Spec : Prop :=
  ∀ n, P2480622836397651185.a n = (A163066 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P2480622836397651185.correct : P2480622836397651185.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A163066, Nat.add_sub_cancel, A163066.P2480622836397651185.a, A163066.P6030062631914876076.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A163066, Nat.add_sub_cancel, A163066.P2480622836397651185.a, A163066.P6030062631914876076.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A163066

/-! ## A163066.P9375479944622519488

`A163146(n)+A152107(n)`
-/

namespace A163066.P9375479944622519488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163146 n + A152107 n

end

end A163066.P9375479944622519488

namespace A163066

/-- `A163146(n)+A152107(n)` -/
def P9375479944622519488.Spec : Prop :=
  ∀ n, P9375479944622519488.a n = A163066 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9375479944622519488.correct : P9375479944622519488.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163066] [A163066.P9375479944622519488.a, A163066.P6030062631914876076.a] [A152107, A152107.P10059062708363599975.a, A163146, A163146.P3035225584071907266.a]

end A163066

/-! ## A163066.P9375311501972354805

`Δ[A163306(n)/2]-A152107(n)`
-/

namespace A163066.P9375311501972354805
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163306 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (A152107 n : ℚ)

end

end A163066.P9375311501972354805

namespace A163066

/-- `Δ[A163306(n)/2]-A152107(n)` -/
def P9375311501972354805.Spec : Prop :=
  ∀ n, P9375311501972354805.a n = (A163066 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9375311501972354805.correct : P9375311501972354805.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163066] [A163066.P9375311501972354805.f1, A163066.P9375311501972354805.a, A163066.P6030062631914876076.a] [A152107, A152107.P10059062708363599975.a, A163306, A163306.P11101962459517115574.a]

end A163066

/-! ## A163066.P2709682658012732100

`A152107(n)+A152107(n+1)-5*A152107(n)`
-/

namespace A163066.P2709682658012732100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152107 n + (A152107 (n + 1) - 5 * A152107 n)

end

end A163066.P2709682658012732100

namespace A163066

/-- `A152107(n)+A152107(n+1)-5*A152107(n)` -/
def P2709682658012732100.Spec : Prop :=
  ∀ n, P2709682658012732100.a n = A163066 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2709682658012732100.correct : P2709682658012732100.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163066] [A163066.P2709682658012732100.a, A163066.P6030062631914876076.a] [A152107, A152107.P10059062708363599975.a]

end A163066

/-!
# A163067: a(n) = 14*a(n-1) - 44*a(n-2) for n > 1; a(0) = 2, a(1) = 19.

The programs for A163067, the canonical program `A163067.P8064981868204016591` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163067 has offset 0).

The definition of A163067 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `14*a(n-1)-44*a(n-2)` (program `A163067.P8064981868204016591`, by `A163067.P8064981868204016591.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A163067.P1665100363378241333

`ogf((2-9x)/(1-14x+44x^2))`
-/

namespace A163067.P1665100363378241333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -9] [1, -14, 44] n

end

end A163067.P1665100363378241333

namespace A163067

/-- `ogf((2-9x)/(1-14x+44x^2))` -/
def P1665100363378241333.Spec : Prop :=
  ∀ n, P1665100363378241333.a n = A163067 n

/-- Found by the tactic `generating_function`. -/
theorem P1665100363378241333.correct : P1665100363378241333.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163067, Nat.add_sub_cancel, A163067.P1665100363378241333.a, A163067.P8064981868204016591.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163067

/-! ## A163067.P8064981868204016591

`14*a(n-1)-44*a(n-2)` with `a(0)=2, a(1)=19`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163067

/-- `14*a(n-1)-44*a(n-2)` -/
def P8064981868204016591.Spec : Prop :=
  ∀ n, P8064981868204016591.a n = A163067 n

theorem P8064981868204016591.correct : P8064981868204016591.Spec := by
  intro n
  simp only [A163067]

end A163067

/-! ## A163067.P13921100841515373776

`((2+sqrt(5))*(7+sqrt(5))^n+(2-sqrt(5))*(7-sqrt(5))^n)/2`
-/

namespace A163067.P13921100841515373776
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((2 + Real.sqrt (5 : ℝ)) * (7 + Real.sqrt (5 : ℝ)) ^ n + (2 - Real.sqrt (5 : ℝ)) * (7 - Real.sqrt (5 : ℝ)) ^ n) / 2

end

end A163067.P13921100841515373776

namespace A163067

/-- `((2+sqrt(5))*(7+sqrt(5))^n+(2-sqrt(5))*(7-sqrt(5))^n)/2` -/
def P13921100841515373776.Spec : Prop :=
  ∀ n, P13921100841515373776.a n = (A163067 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P13921100841515373776.correct : P13921100841515373776.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A163067, Nat.add_sub_cancel, A163067.P13921100841515373776.a, A163067.P8064981868204016591.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A163067, Nat.add_sub_cancel, A163067.P13921100841515373776.a, A163067.P8064981868204016591.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A163067

/-! ## A163067.P1905673455165688468

`A163147(n)+A152108(n)`
-/

namespace A163067.P1905673455165688468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163147 n + A152108 n

end

end A163067.P1905673455165688468

namespace A163067

/-- `A163147(n)+A152108(n)` -/
def P1905673455165688468.Spec : Prop :=
  ∀ n, P1905673455165688468.a n = A163067 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1905673455165688468.correct : P1905673455165688468.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163067] [A163067.P1905673455165688468.a, A163067.P8064981868204016591.a] [A152108, A152108.P205280261084092528.a, A163147, A163147.P14456569124751963176.a]

end A163067

/-! ## A163067.P17276048884710854323

`A163147(A056143(n))+((sqrt(5)+7)^n+(7-sqrt(5))^n)/2`
-/

namespace A163067.P17276048884710854323
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A163147 (A056143 n).toNat : ℝ) + ((Real.sqrt (5 : ℝ) + 7) ^ n + (7 - Real.sqrt (5 : ℝ)) ^ n) / 2

end

end A163067.P17276048884710854323

namespace A163067

/-- `A163147(A056143(n))+((sqrt(5)+7)^n+(7-sqrt(5))^n)/2` -/
def P17276048884710854323.Spec : Prop :=
  ∀ n, P17276048884710854323.a n = (A163067 n : ℝ)

end A163067

/-!
# A163068: a(n) = 16*a(n-1) - 59*a(n-2) for n > 1; a(0) = 2, a(1) = 21.

The programs for A163068, the canonical program `A163068.P4481308310900114138` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163068 has offset 0).

The definition of A163068 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `16*a(n-1)-59*a(n-2)` (program `A163068.P4481308310900114138`, by `A163068.P4481308310900114138.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A163068.P15781822971239885968

`ogf((2-11x)/(1-16x+59x^2))`
-/

namespace A163068.P15781822971239885968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -11] [1, -16, 59] n

end

end A163068.P15781822971239885968

namespace A163068

/-- `ogf((2-11x)/(1-16x+59x^2))` -/
def P15781822971239885968.Spec : Prop :=
  ∀ n, P15781822971239885968.a n = A163068 n

/-- Found by the tactic `generating_function`. -/
theorem P15781822971239885968.correct : P15781822971239885968.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163068, Nat.add_sub_cancel, A163068.P15781822971239885968.a, A163068.P4481308310900114138.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163068

/-! ## A163068.P4481308310900114138

`16*a(n-1)-59*a(n-2)` with `a(0)=2, a(1)=21`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163068

/-- `16*a(n-1)-59*a(n-2)` -/
def P4481308310900114138.Spec : Prop :=
  ∀ n, P4481308310900114138.a n = A163068 n

theorem P4481308310900114138.correct : P4481308310900114138.Spec := by
  intro n
  simp only [A163068]

end A163068

/-! ## A163068.P16729739061273386767

`((2+sqrt(5))*(8+sqrt(5))^n+(2-sqrt(5))*(8-sqrt(5))^n)/2`
-/

namespace A163068.P16729739061273386767
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((2 + Real.sqrt (5 : ℝ)) * (8 + Real.sqrt (5 : ℝ)) ^ n + (2 - Real.sqrt (5 : ℝ)) * (8 - Real.sqrt (5 : ℝ)) ^ n) / 2

end

end A163068.P16729739061273386767

namespace A163068

/-- `((2+sqrt(5))*(8+sqrt(5))^n+(2-sqrt(5))*(8-sqrt(5))^n)/2` -/
def P16729739061273386767.Spec : Prop :=
  ∀ n, P16729739061273386767.a n = (A163068 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P16729739061273386767.correct : P16729739061273386767.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A163068, Nat.add_sub_cancel, A163068.P16729739061273386767.a, A163068.P4481308310900114138.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A163068, Nat.add_sub_cancel, A163068.P16729739061273386767.a, A163068.P4481308310900114138.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A163068

/-! ## A163068.P6245772580064060620

`A163148(n)+A152109(n)`
-/

namespace A163068.P6245772580064060620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163148 n + A152109 n

end

end A163068.P6245772580064060620

namespace A163068

/-- `A163148(n)+A152109(n)` -/
def P6245772580064060620.Spec : Prop :=
  ∀ n, P6245772580064060620.a n = A163068 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6245772580064060620.correct : P6245772580064060620.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163068] [A163068.P6245772580064060620.a, A163068.P4481308310900114138.a] [A152109, A152109.P2468254412403243099.a, A163148, A163148.P15424429852054767423.a]

end A163068

/-!
# A163069: a(n) = ((4+sqrt(5))*(1+sqrt(5))^n + (4-sqrt(5))*(1-sqrt(5))^n)/2.

The programs for A163069, the canonical program `A163069.P4679564003503012842` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163069 has offset 0).

The definition of A163069 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163069.P18089914709676791306

`ogf((4+x)/(1-2x-4x^2))`
-/

namespace A163069.P18089914709676791306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 1] [1, -2, -4] n

end

end A163069.P18089914709676791306

namespace A163069

/-- `ogf((4+x)/(1-2x-4x^2))` -/
def P18089914709676791306.Spec : Prop :=
  ∀ n, P18089914709676791306.a n = A163069 n

/-- Found by the tactic `generating_function`. -/
theorem P18089914709676791306.correct : P18089914709676791306.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163069, Nat.add_sub_cancel, A163069.P18089914709676791306.a, A163069.P4679564003503012842.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163069

/-! ## A163069.P4679564003503012842

`2*a(n-1)+4*a(n-2)` with `a(0)=4, a(1)=9`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163069

/-- `2*a(n-1)+4*a(n-2)` -/
def P4679564003503012842.Spec : Prop :=
  ∀ n, (P4679564003503012842.a n : ℤ) = A163069 n

theorem P4679564003503012842.correct : P4679564003503012842.Spec := by
  intro n
  simp only [A163069]

end A163069

/-! ## A163069.P2900074519213178029

`2^(n+1)*A000032(n)+5*2^(n-1)*A000045(n)`
-/

namespace A163069.P2900074519213178029
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ (n + 1) : ℤ) * A000032 n : ℚ) + 5 * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A000045 n : ℚ)

end

end A163069.P2900074519213178029

namespace A163069

/-- `2^(n+1)*A000032(n)+5*2^(n-1)*A000045(n)` -/
def P2900074519213178029.Spec : Prop :=
  ∀ n, P2900074519213178029.a n = (A163069 n : ℚ)

end A163069

/-! ## A163069.P8053080681103301026

`2*(3*a(n-2)-(a(n-2)-a(n-1)))` with `a(0)=4, a(1)=9`
-/

namespace A163069.P8053080681103301026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 9] fun n a =>
  2 * (3 * a (n - 2) - (a (n - 2) - a (n - 1)))

end

end A163069.P8053080681103301026

namespace A163069

/-- `2*(3*a(n-2)-(a(n-2)-a(n-1)))` -/
def P8053080681103301026.Spec : Prop :=
  ∀ n, P8053080681103301026.a n = A163069 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8053080681103301026.correct : P8053080681103301026.Spec := by
  sequence_tactic Tactics.keepers_merged [A163069] [A163069.P8053080681103301026.a, A163069.P4679564003503012842.a] []

end A163069

/-! ## A163069.P9626500221608920119

`2^(n-1)*A022098(n+1)`
-/

namespace A163069.P9626500221608920119
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A022098 (n + 1) : ℚ)

end

end A163069.P9626500221608920119

namespace A163069

/-- `2^(n-1)*A022098(n+1)` -/
def P9626500221608920119.Spec : Prop :=
  ∀ n, P9626500221608920119.a n = (A163069 n : ℚ)

end A163069

/-! ## A163069.P4572172709049525668

`2^(n-2)*A022370(n+1)`
-/

namespace A163069.P4572172709049525668
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * (A022370 (n + 1) : ℚ)

end

end A163069.P4572172709049525668

namespace A163069

/-- `2^(n-2)*A022370(n+1)` -/
def P4572172709049525668.Spec : Prop :=
  ∀ n, P4572172709049525668.a n = (A163069 n : ℚ)

end A163069

/-! ## A163069.P1813911332067172881

`∑{#}[n, C(n, #)*A163141(#+1)]`
-/

namespace A163069.P1813911332067172881
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A163141 (k + 1)

end

end A163069.P1813911332067172881

namespace A163069

/-- `∑{#}[n, C(n, #)*A163141(#+1)]` -/
def P1813911332067172881.Spec : Prop :=
  ∀ n, P1813911332067172881.a n = A163069 n

end A163069

/-! ## A163069.P17455059427056816850

`A163062(n)+A084057(n)`
-/

namespace A163069.P17455059427056816850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163062 n + A084057 n

end

end A163069.P17455059427056816850

namespace A163069

/-- `A163062(n)+A084057(n)` -/
def P17455059427056816850.Spec : Prop :=
  ∀ n, P17455059427056816850.a n = A163069 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17455059427056816850.correct : P17455059427056816850.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163069] [A163069.P17455059427056816850.a, A163069.P4679564003503012842.a] [A084057, A084057.P15831015062418186845.a, A163062, A163062.P17978508461233644694.a]

end A163069

/-! ## A163069.P15010490758727367511

`A162770(n)+A087131(n)`
-/

namespace A163069.P15010490758727367511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162770 n + A087131 n

end

end A163069.P15010490758727367511

namespace A163069

/-- `A162770(n)+A087131(n)` -/
def P15010490758727367511.Spec : Prop :=
  ∀ n, P15010490758727367511.a n = A163069 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15010490758727367511.correct : P15010490758727367511.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163069] [A163069.P15010490758727367511.a, A163069.P4679564003503012842.a] [A087131, A087131.P12842770828918022610.a, A162770, A162770.P15909884501773232748.a, A000032, A000032.P8352177345629330861.a]

end A163069

/-! ## A163069.P18227398386202118570

`A209084(n+1)+A085449(n)`
-/

namespace A163069.P18227398386202118570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209084 (n + 1) + A085449 n

end

end A163069.P18227398386202118570

namespace A163069

/-- `A209084(n+1)+A085449(n)` -/
def P18227398386202118570.Spec : Prop :=
  ∀ n, P18227398386202118570.a n = A163069 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18227398386202118570.correct : P18227398386202118570.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163069] [A163069.P18227398386202118570.a, A163069.P4679564003503012842.a] [A085449, A085449.P739960782031410857.a, A209084, A209084.P17628721794901898696.a]

end A163069

/-! ## A163069.P18416595212566673451

`A319196(n)+A063782(n+1)`
-/

namespace A163069.P18416595212566673451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319196 n + A063782 (n + 1)

end

end A163069.P18416595212566673451

namespace A163069

/-- `A319196(n)+A063782(n+1)` -/
def P18416595212566673451.Spec : Prop :=
  ∀ n, P18416595212566673451.a n = A163069 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18416595212566673451.correct : P18416595212566673451.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163069] [A163069.P18416595212566673451.a, A163069.P4679564003503012842.a] [A063782, A063782.P750457964841289750.a, A319196, A319196.P3358719192898857450.a]

end A163069

/-! ## A163069.P12105536041451453415

`A163062(n)+A203579(n)-1`
-/

namespace A163069.P12105536041451453415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163062 n + (A203579 n - 1)

end

end A163069.P12105536041451453415

namespace A163069

/-- `A163062(n)+A203579(n)-1` -/
def P12105536041451453415.Spec : Prop :=
  ∀ n, P12105536041451453415.a n = A163069 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12105536041451453415.correct : P12105536041451453415.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163069] [A163069.P12105536041451453415.a, A163069.P4679564003503012842.a] [A163062, A163062.P17978508461233644694.a, A203579, A203579.P360852745112911251.a, A014335, A014335.P18281927150287947530.a]

end A163069

/-! ## A163069.P949460763960637584

`A162770(n)+2*A084057(n)`
-/

namespace A163069.P949460763960637584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162770 n + 2 * A084057 n

end

end A163069.P949460763960637584

namespace A163069

/-- `A162770(n)+2*A084057(n)` -/
def P949460763960637584.Spec : Prop :=
  ∀ n, P949460763960637584.a n = A163069 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P949460763960637584.correct : P949460763960637584.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163069] [A163069.P949460763960637584.a, A163069.P4679564003503012842.a] [A084057, A084057.P15831015062418186845.a, A162770, A162770.P15909884501773232748.a]

end A163069

/-! ## A163069.P11812971758618034352

`A085449(n)+4*A063727(n)`
-/

namespace A163069.P11812971758618034352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085449 n + 4 * A063727 n

end

end A163069.P11812971758618034352

namespace A163069

/-- `A085449(n)+4*A063727(n)` -/
def P11812971758618034352.Spec : Prop :=
  ∀ n, P11812971758618034352.a n = A163069 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11812971758618034352.correct : P11812971758618034352.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163069] [A163069.P11812971758618034352.a, A163069.P4679564003503012842.a] [A063727, A063727.P4628812826446673500.a, A085449, A085449.P739960782031410857.a]

end A163069

/-! ## A163069.P2761744149788519421

`A163305(n+1)+2*A087131(n)`
-/

namespace A163069.P2761744149788519421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163305 (n + 1) + 2 * A087131 n

end

end A163069.P2761744149788519421

namespace A163069

/-- `A163305(n+1)+2*A087131(n)` -/
def P2761744149788519421.Spec : Prop :=
  ∀ n, P2761744149788519421.a n = A163069 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2761744149788519421.correct : P2761744149788519421.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163069] [A163069.P2761744149788519421.a, A163069.P4679564003503012842.a] [A087131, A087131.P12842770828918022610.a, A163305, A163305.P16012779075755920142.a, A000032, A000032.P8352177345629330861.a]

end A163069

/-! ## A163069.P17621172985396870513

`A084057(n+1)+3*A084057(n)`
-/

namespace A163069.P17621172985396870513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084057 (n + 1) + 3 * A084057 n

end

end A163069.P17621172985396870513

namespace A163069

/-- `A084057(n+1)+3*A084057(n)` -/
def P17621172985396870513.Spec : Prop :=
  ∀ n, P17621172985396870513.a n = A163069 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17621172985396870513.correct : P17621172985396870513.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163069] [A163069.P17621172985396870513.a, A163069.P4679564003503012842.a] [A084057, A084057.P15831015062418186845.a]

end A163069

/-! ## A163069.P15892660794159367053

`A163062(n)+2^(n-1)*A000032(n)`
-/

namespace A163069.P15892660794159367053
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163062 n : ℚ) + (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A000032 n : ℚ)

end

end A163069.P15892660794159367053

namespace A163069

/-- `A163062(n)+2^(n-1)*A000032(n)` -/
def P15892660794159367053.Spec : Prop :=
  ∀ n, P15892660794159367053.a n = (A163069 n : ℚ)

end A163069

/-! ## A163069.P18258015864856964434

`A163062(n)+Δ[2^(n-1)*A000045(n)]`
-/

namespace A163069.P18258015864856964434
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A000045 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163062 n : ℚ) + (f1 (n + 1) - f1 n)

end

end A163069.P18258015864856964434

namespace A163069

/-- `A163062(n)+Δ[2^(n-1)*A000045(n)]` -/
def P18258015864856964434.Spec : Prop :=
  ∀ n, P18258015864856964434.a n = (A163069 n : ℚ)

end A163069

/-! ## A163069.P1418445312361850581

`A163062(n)+Δ[A000045(n)*A131577(n)]`
-/

namespace A163069.P1418445312361850581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * A131577 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163062 n + (f1 (n + 1) - f1 n)

end

end A163069.P1418445312361850581

namespace A163069

/-- `A163062(n)+Δ[A000045(n)*A131577(n)]` -/
def P1418445312361850581.Spec : Prop :=
  ∀ n, P1418445312361850581.a n = A163069 n

end A163069

/-! ## A163069.P17002661113349684573

`A084057(n+1)+A087131(n)+A084057(n)`
-/

namespace A163069.P17002661113349684573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084057 (n + 1) + (A087131 n + A084057 n)

end

end A163069.P17002661113349684573

namespace A163069

/-- `A084057(n+1)+A087131(n)+A084057(n)` -/
def P17002661113349684573.Spec : Prop :=
  ∀ n, P17002661113349684573.a n = A163069 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17002661113349684573.correct : P17002661113349684573.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163069] [A163069.P17002661113349684573.a, A163069.P4679564003503012842.a] [A084057, A084057.P15831015062418186845.a, A087131, A087131.P12842770828918022610.a, A000032, A000032.P8352177345629330861.a]

end A163069

/-!
# A163070: a(n) = ((4+sqrt(5))*(2+sqrt(5))^n + (4-sqrt(5))*(2-sqrt(5))^n)/2.

The programs for A163070, the canonical program `A163070.P3424793719191467426` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163070 has offset 0).

The definition of A163070 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163070.P16290588097326535339

`ogf((4-3x)/(1-4x-x^2))`
-/

namespace A163070.P16290588097326535339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -3] [1, -4, -1] n

end

end A163070.P16290588097326535339

namespace A163070

/-- `ogf((4-3x)/(1-4x-x^2))` -/
def P16290588097326535339.Spec : Prop :=
  ∀ n, P16290588097326535339.a n = A163070 n

/-- Found by the tactic `generating_function`. -/
theorem P16290588097326535339.correct : P16290588097326535339.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163070, Nat.add_sub_cancel, A163070.P16290588097326535339.a, A163070.P3424793719191467426.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163070

/-! ## A163070.P3424793719191467426

`4*a(n-1)+a(n-2)` with `a(0)=4, a(1)=13`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163070

/-- `4*a(n-1)+a(n-2)` -/
def P3424793719191467426.Spec : Prop :=
  ∀ n, (P3424793719191467426.a n : ℤ) = A163070 n

theorem P3424793719191467426.correct : P3424793719191467426.Spec := by
  intro n
  simp only [A163070]

end A163070

/-! ## A163070.P17290134252727569020

`2*A014448(n)+5*A001076(n)`
-/

namespace A163070.P17290134252727569020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A014448 n + 5 * A001076 n

end

end A163070.P17290134252727569020

namespace A163070

/-- `2*A014448(n)+5*A001076(n)` -/
def P17290134252727569020.Spec : Prop :=
  ∀ n, P17290134252727569020.a n = A163070 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17290134252727569020.correct : P17290134252727569020.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163070] [A163070.P17290134252727569020.a, A163070.P3424793719191467426.a] [A001076, A001076.P17701824972558233071.a, A014448, A014448.P15102495241809714058.a]

end A163070

/-! ## A163070.P413371517309093480

`2*A000032(3*n)+5*A000045(3*n)/2`
-/

namespace A163070.P413371517309093480
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A000032 (3 * n) : ℚ) + (5 * A000045 (3 * n) : ℚ) / 2

end

end A163070.P413371517309093480

namespace A163070

/-- `2*A000032(3*n)+5*A000045(3*n)/2` -/
def P413371517309093480.Spec : Prop :=
  ∀ n, P413371517309093480.a n = (A163070 n : ℚ)

end A163070

/-! ## A163070.P6938679121310668671

`round(ϕ^(3*n)/2)+or(1, floor(ϕ^(2*n+n+2)))`
-/

namespace A163070.P6938679121310668671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.goldenRatio ^ (3 * n) / 2) + Int.lor 1 ⌊Real.goldenRatio ^ (2 * n + (n + 2))⌋

end

end A163070.P6938679121310668671

namespace A163070

/-- `round(ϕ^(3*n)/2)+or(1, floor(ϕ^(2*n+n+2)))` -/
def P6938679121310668671.Spec : Prop :=
  ∀ n, P6938679121310668671.a n = A163070 n

end A163070

/-! ## A163070.P1519234126536598982

`((4+sqrt(5))*(2+sqrt(5))^n+(4-sqrt(5))*(2-sqrt(5))^n)/2`
-/

namespace A163070.P1519234126536598982
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((4 + Real.sqrt (5 : ℝ)) * (2 + Real.sqrt (5 : ℝ)) ^ n + (4 - Real.sqrt (5 : ℝ)) * (2 - Real.sqrt (5 : ℝ)) ^ n) / 2

end

end A163070.P1519234126536598982

namespace A163070

/-- `((4+sqrt(5))*(2+sqrt(5))^n+(4-sqrt(5))*(2-sqrt(5))^n)/2` -/
def P1519234126536598982.Spec : Prop :=
  ∀ n, P1519234126536598982.a n = (A163070 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P1519234126536598982.correct : P1519234126536598982.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A163070, Nat.add_sub_cancel, A163070.P1519234126536598982.a, A163070.P3424793719191467426.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A163070, Nat.add_sub_cancel, A163070.P1519234126536598982.a, A163070.P3424793719191467426.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A163070

/-! ## A163070.P1712432118152855095

`∑{#}[n, C(n, #)*A163069(#)]`
-/

namespace A163070.P1712432118152855095
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A163069 k

end

end A163070.P1712432118152855095

namespace A163070

/-- `∑{#}[n, C(n, #)*A163069(#)]` -/
def P1712432118152855095.Spec : Prop :=
  ∀ n, P1712432118152855095.a n = A163070 n

end A163070

/-! ## A163070.P10776071797269365307

`A163063(n)+A001077(n)`
-/

namespace A163070.P10776071797269365307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163063 n + A001077 n

end

end A163070.P10776071797269365307

namespace A163070

/-- `A163063(n)+A001077(n)` -/
def P10776071797269365307.Spec : Prop :=
  ∀ n, P10776071797269365307.a n = A163070 n

end A163070

/-! ## A163070.P11562983461471371259

`Δ[A048875(n)]-A048875(n)`
-/

namespace A163070.P11562983461471371259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048875 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A048875 n

end

end A163070.P11562983461471371259

namespace A163070

/-- `Δ[A048875(n)]-A048875(n)` -/
def P11562983461471371259.Spec : Prop :=
  ∀ n, P11562983461471371259.a n = A163070 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11562983461471371259.correct : P11562983461471371259.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163070] [A163070.P11562983461471371259.f1, A163070.P11562983461471371259.a, A163070.P3424793719191467426.a] [A048875, A048875.P16732957024664613317.a]

end A163070

/-! ## A163070.P12189483247605701123

`A014448(n)+A001077(n+1)`
-/

namespace A163070.P12189483247605701123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014448 n + A001077 (n + 1)

end

end A163070.P12189483247605701123

namespace A163070

/-- `A014448(n)+A001077(n+1)` -/
def P12189483247605701123.Spec : Prop :=
  ∀ n, P12189483247605701123.a n = A163070 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12189483247605701123.correct : P12189483247605701123.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163070] [A163070.P12189483247605701123.a, A163070.P3424793719191467426.a] [A001077, A001077.P9735676340896861968.a, A014448, A014448.P15102495241809714058.a]

end A163070

/-! ## A163070.P1739110847432747540

`A015448(n+2)-A048877(n)`
-/

namespace A163070.P1739110847432747540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015448 (n + 2) - A048877 n

end

end A163070.P1739110847432747540

namespace A163070

/-- `A015448(n+2)-A048877(n)` -/
def P1739110847432747540.Spec : Prop :=
  ∀ n, P1739110847432747540.a n = A163070 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1739110847432747540.correct : P1739110847432747540.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163070] [A163070.P1739110847432747540.a, A163070.P3424793719191467426.a] [A015448, A015448.P17678901706441707520.a, A048877, A048877.P6173267220112087409.a]

end A163070

/-! ## A163070.P12011225799428230109

`A097924(n)+2*A033887(n)`
-/

namespace A163070.P12011225799428230109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097924 n + 2 * A033887 n

end

end A163070.P12011225799428230109

namespace A163070

/-- `A097924(n)+2*A033887(n)` -/
def P12011225799428230109.Spec : Prop :=
  ∀ n, P12011225799428230109.a n = A163070 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12011225799428230109.correct : P12011225799428230109.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163070] [A163070.P12011225799428230109.a, A163070.P3424793719191467426.a] [A033887, A033887.P8258866833648781459.a, A097924, A097924.P5810216713398720791.a, A000045, A000045.P11838749114346432762.a]

end A163070

/-! ## A163070.P14553506287279349803

`2*A097924(n)-A001076(n)`
-/

namespace A163070.P14553506287279349803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A097924 n - A001076 n

end

end A163070.P14553506287279349803

namespace A163070

/-- `2*A097924(n)-A001076(n)` -/
def P14553506287279349803.Spec : Prop :=
  ∀ n, P14553506287279349803.a n = A163070 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14553506287279349803.correct : P14553506287279349803.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163070] [A163070.P14553506287279349803.a, A163070.P3424793719191467426.a] [A001076, A001076.P17701824972558233071.a, A097924, A097924.P5810216713398720791.a]

end A163070

/-! ## A163070.P11672814254801495716

`A163063(n)+A014448(n)/2`
-/

namespace A163070.P11672814254801495716
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163063 n : ℚ) + (A014448 n : ℚ) / 2

end

end A163070.P11672814254801495716

namespace A163070

/-- `A163063(n)+A014448(n)/2` -/
def P11672814254801495716.Spec : Prop :=
  ∀ n, P11672814254801495716.a n = (A163070 n : ℚ)

end A163070

/-! ## A163070.P2924673639493105905

`A001077(n+1)+2*A001077(n)`
-/

namespace A163070.P2924673639493105905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001077 (n + 1) + 2 * A001077 n

end

end A163070.P2924673639493105905

namespace A163070

/-- `A001077(n+1)+2*A001077(n)` -/
def P2924673639493105905.Spec : Prop :=
  ∀ n, P2924673639493105905.a n = A163070 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2924673639493105905.correct : P2924673639493105905.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163070] [A163070.P2924673639493105905.a, A163070.P3424793719191467426.a] [A001077, A001077.P9735676340896861968.a]

end A163070

/-! ## A163070.P13182530783337372012

`A048875(n+1)-2*A048875(n)`
-/

namespace A163070.P13182530783337372012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048875 (n + 1) - 2 * A048875 n

end

end A163070.P13182530783337372012

namespace A163070

/-- `A048875(n+1)-2*A048875(n)` -/
def P13182530783337372012.Spec : Prop :=
  ∀ n, P13182530783337372012.a n = A163070 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13182530783337372012.correct : P13182530783337372012.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163070] [A163070.P13182530783337372012.a, A163070.P3424793719191467426.a] [A048875, A048875.P16732957024664613317.a]

end A163070

/-! ## A163070.P8449038652624972887

`A013655(3*n)+A001060(3*n)/2`
-/

namespace A163070.P8449038652624972887
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013655 (3 * n) : ℚ) + (A001060 (3 * n) : ℚ) / 2

end

end A163070.P8449038652624972887

namespace A163070

/-- `A013655(3*n)+A001060(3*n)/2` -/
def P8449038652624972887.Spec : Prop :=
  ∀ n, P8449038652624972887.a n = (A163070 n : ℚ)

end A163070

/-! ## A163070.P7670338309972652512

`Δ[A173714(3*n)]+A000032(3*n)/2`
-/

namespace A163070.P7670338309972652512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173714 (3 * n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) + (A000032 (3 * n) : ℚ) / 2

end

end A163070.P7670338309972652512

namespace A163070

/-- `Δ[A173714(3*n)]+A000032(3*n)/2` -/
def P7670338309972652512.Spec : Prop :=
  ∀ n, P7670338309972652512.a n = (A163070 n : ℚ)

end A163070

/-! ## A163070.P9683048120005661953

`A134016(2*(n+1))-A134016(2*n+1)`
-/

namespace A163070.P9683048120005661953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134016 (2 * (n + 1)) - A134016 (2 * n + 1)

end

end A163070.P9683048120005661953

namespace A163070

/-- `A134016(2*(n+1))-A134016(2*n+1)` -/
def P9683048120005661953.Spec : Prop :=
  ∀ n, P9683048120005661953.a n = A163070 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9683048120005661953.correct : P9683048120005661953.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163070] [A163070.P9683048120005661953.a, A163070.P3424793719191467426.a] [A134016, A134016.P17603304716164411107.a]

end A163070

/-! ## A163070.P3488242320300983365

`A000032(3*n)/2+Δ[A000032(2*n+1+n)]/2`
-/

namespace A163070.P3488242320300983365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (2 * n + 1 + n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 (3 * n) : ℚ) / 2 + (f1 (n + 1) - f1 n : ℚ) / 2

end

end A163070.P3488242320300983365

namespace A163070

/-- `A000032(3*n)/2+Δ[A000032(2*n+1+n)]/2` -/
def P3488242320300983365.Spec : Prop :=
  ∀ n, P3488242320300983365.a n = (A163070 n : ℚ)

end A163070

/-!
# A163071: a(n) = ((4+sqrt(5))*(3+sqrt(5))^n + (4-sqrt(5))*(3-sqrt(5))^n)/2.

The programs for A163071, the canonical program `A163071.P4994883776337802486` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163071 has offset 0).

The definition of A163071 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163071.P10449354929090294985

`ogf((4-7x)/(1-6x+4x^2))`
-/

namespace A163071.P10449354929090294985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -7] [1, -6, 4] n

end

end A163071.P10449354929090294985

namespace A163071

/-- `ogf((4-7x)/(1-6x+4x^2))` -/
def P10449354929090294985.Spec : Prop :=
  ∀ n, P10449354929090294985.a n = A163071 n

/-- Found by the tactic `generating_function`. -/
theorem P10449354929090294985.correct : P10449354929090294985.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163071, Nat.add_sub_cancel, A163071.P10449354929090294985.a, A163071.P4994883776337802486.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163071

/-! ## A163071.P4994883776337802486

`6*a(n-1)-4*a(n-2)` with `a(0)=4, a(1)=17`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163071

/-- `6*a(n-1)-4*a(n-2)` -/
def P4994883776337802486.Spec : Prop :=
  ∀ n, P4994883776337802486.a n = A163071 n

theorem P4994883776337802486.correct : P4994883776337802486.Spec := by
  intro n
  simp only [A163071]

end A163071

/-! ## A163071.P13546135031012803854

`2^(n+1)*A005248(n)+5*2^(n-1)*A001906(n)`
-/

namespace A163071.P13546135031012803854
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ (n + 1) : ℤ) * A005248 n : ℚ) + 5 * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A001906 n : ℚ)

end

end A163071.P13546135031012803854

namespace A163071

/-- `2^(n+1)*A005248(n)+5*2^(n-1)*A001906(n)` -/
def P13546135031012803854.Spec : Prop :=
  ∀ n, P13546135031012803854.a n = (A163071 n : ℚ)

end A163071

/-! ## A163071.P16098136905786657034

`2^(n+1)*A000032(2*n)+5*2^(n-1)*A000045(2*n)`
-/

namespace A163071.P16098136905786657034
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ (n + 1) : ℤ) * A000032 (2 * n) : ℚ) + 5 * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A000045 (2 * n) : ℚ)

end

end A163071.P16098136905786657034

namespace A163071

/-- `2^(n+1)*A000032(2*n)+5*2^(n-1)*A000045(2*n)` -/
def P16098136905786657034.Spec : Prop :=
  ∀ n, P16098136905786657034.a n = (A163071 n : ℚ)

end A163071

/-! ## A163071.P12228540944600142884

`∑{#}[n, C(n, #)*A163070(#)]`
-/

namespace A163071.P12228540944600142884
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A163070 k

end

end A163071.P12228540944600142884

namespace A163071

/-- `∑{#}[n, C(n, #)*A163070(#)]` -/
def P12228540944600142884.Spec : Prop :=
  ∀ n, P12228540944600142884.a n = A163071 n

end A163071

/-! ## A163071.P4537540150192776180

`A098648(n+1)+A098648(n)`
-/

namespace A163071.P4537540150192776180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098648 (n + 1) + A098648 n

end

end A163071.P4537540150192776180

namespace A163071

/-- `A098648(n+1)+A098648(n)` -/
def P4537540150192776180.Spec : Prop :=
  ∀ n, P4537540150192776180.a n = A163071 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4537540150192776180.correct : P4537540150192776180.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163071] [A163071.P4537540150192776180.a, A163071.P4994883776337802486.a] [A098648, A098648.P14011534020064153559.a]

end A163071

/-! ## A163071.P12071140221198919807

`5*A082761(n)-A098648(n)`
-/

namespace A163071.P12071140221198919807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A082761 n - A098648 n

end

end A163071.P12071140221198919807

namespace A163071

/-- `5*A082761(n)-A098648(n)` -/
def P12071140221198919807.Spec : Prop :=
  ∀ n, P12071140221198919807.a n = A163071 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12071140221198919807.correct : P12071140221198919807.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163071] [A163071.P12071140221198919807.a, A163071.P4994883776337802486.a] [A082761, A082761.P12374787569396649815.a, A098648, A098648.P14011534020064153559.a]

end A163071

/-! ## A163071.P1476777994821848022

`A228842(n)+Δ[A228842(n)/2]`
-/

namespace A163071.P1476777994821848022
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A228842 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A228842 n : ℚ) + (f1 (n + 1) - f1 n)

end

end A163071.P1476777994821848022

namespace A163071

/-- `A228842(n)+Δ[A228842(n)/2]` -/
def P1476777994821848022.Spec : Prop :=
  ∀ n, P1476777994821848022.a n = (A163071 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1476777994821848022.correct : P1476777994821848022.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163071] [A163071.P1476777994821848022.f1, A163071.P1476777994821848022.a, A163071.P4994883776337802486.a] [A228842, A228842.P15669196099016926791.a, A098648, A098648.P14011534020064153559.a]

end A163071

/-! ## A163071.P10480105038613645008

`A080878(2*(n+1))+A080878(2*n)`
-/

namespace A163071.P10480105038613645008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080878 (2 * (n + 1)) + A080878 (2 * n)

end

end A163071.P10480105038613645008

namespace A163071

/-- `A080878(2*(n+1))+A080878(2*n)` -/
def P10480105038613645008.Spec : Prop :=
  ∀ n, P10480105038613645008.a n = A163071 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10480105038613645008.correct : P10480105038613645008.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163071] [A163071.P10480105038613645008.a, A163071.P4994883776337802486.a] [A080878, A080878.P2200094174464789267.a]

end A163071

/-! ## A163071.P3506517990039769740

`A080877(2*n+1)+A080877(2*n+3)`
-/

namespace A163071.P3506517990039769740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080877 (2 * n + 1) + A080877 (2 * n + 3)

end

end A163071.P3506517990039769740

namespace A163071

/-- `A080877(2*n+1)+A080877(2*n+3)` -/
def P3506517990039769740.Spec : Prop :=
  ∀ n, P3506517990039769740.a n = A163071 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P3506517990039769740.correct : P3506517990039769740.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A163071] [A163071.P3506517990039769740.a, A163071.P4994883776337802486.a] [A080877, A080877.P12211683478253648043.a]

end A163071

/-! ## A163071.P830539126246322479

`((4+sqrt(5))*(3+sqrt(5))^n+(4-sqrt(5))*(3-sqrt(5))^n)/2`
-/

namespace A163071.P830539126246322479
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((4 + Real.sqrt (5 : ℝ)) * (3 + Real.sqrt (5 : ℝ)) ^ n + (4 - Real.sqrt (5 : ℝ)) * (3 - Real.sqrt (5 : ℝ)) ^ n) / 2

end

end A163071.P830539126246322479

namespace A163071

/-- `((4+sqrt(5))*(3+sqrt(5))^n+(4-sqrt(5))*(3-sqrt(5))^n)/2` -/
def P830539126246322479.Spec : Prop :=
  ∀ n, P830539126246322479.a n = (A163071 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P830539126246322479.correct : P830539126246322479.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A163071, Nat.add_sub_cancel, A163071.P830539126246322479.a, A163071.P4994883776337802486.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A163071, Nat.add_sub_cancel, A163071.P830539126246322479.a, A163071.P4994883776337802486.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A163071

/-!
# A163072: a(n) = ((4+sqrt(5))*(5+sqrt(5))^n + (4-sqrt(5))*(5-sqrt(5))^n)/2.

The programs for A163072, the canonical program `A163072.P10524958291922076955` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163072 has offset 0).

The definition of A163072 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((4+sqrt(5))*(5+sqrt(5))^n+(4-sqrt(5))*(5-sqrt(5))^n)/2` (program `A163072.P6261636066890648894`, by `A163072.P6261636066890648894.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A163072.P2862419288856329820

`ogf((4-15x)/(1-10x+20x^2))`
-/

namespace A163072.P2862419288856329820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -15] [1, -10, 20] n

end

end A163072.P2862419288856329820

namespace A163072

/-- `ogf((4-15x)/(1-10x+20x^2))` -/
def P2862419288856329820.Spec : Prop :=
  ∀ n, P2862419288856329820.a n = A163072 n

/-- Found by the tactic `generating_function`. -/
theorem P2862419288856329820.correct : P2862419288856329820.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163072, Nat.add_sub_cancel, A163072.P2862419288856329820.a, A163072.P10524958291922076955.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163072

/-! ## A163072.P10524958291922076955

`10*a(n-1)-20*a(n-2)` with `a(0)=4, a(1)=25`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163072

/-- `10*a(n-1)-20*a(n-2)` -/
def P10524958291922076955.Spec : Prop :=
  ∀ n, P10524958291922076955.a n = A163072 n

theorem P10524958291922076955.correct : P10524958291922076955.Spec := by
  intro n
  simp only [A163072]

end A163072

/-! ## A163072.P6261636066890648894

`((4+sqrt(5))*(5+sqrt(5))^n+(4-sqrt(5))*(5-sqrt(5))^n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A163072.P6261636066890648894
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((4 + Real.sqrt (5 : ℝ)) * (5 + Real.sqrt (5 : ℝ)) ^ n + (4 - Real.sqrt (5 : ℝ)) * (5 - Real.sqrt (5 : ℝ)) ^ n) / 2

end

end A163072.P6261636066890648894

namespace A163072

/-- `((4+sqrt(5))*(5+sqrt(5))^n+(4-sqrt(5))*(5-sqrt(5))^n)/2` -/
def P6261636066890648894.Spec : Prop :=
  ∀ n, P6261636066890648894.a n = (A163072 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P6261636066890648894.correct : P6261636066890648894.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A163072, Nat.add_sub_cancel, A163072.P6261636066890648894.a, A163072.P10524958291922076955.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A163072, Nat.add_sub_cancel, A163072.P6261636066890648894.a, A163072.P10524958291922076955.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A163072

/-! ## A163072.P4387730594043800076

`Δ[A090139(n)]`
-/

namespace A163072.P4387730594043800076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090139 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A163072.P4387730594043800076

namespace A163072

/-- `Δ[A090139(n)]` -/
def P4387730594043800076.Spec : Prop :=
  ∀ n, P4387730594043800076.a n = A163072 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4387730594043800076.correct : P4387730594043800076.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163072] [A163072.P4387730594043800076.f1, A163072.P4387730594043800076.a, A163072.P10524958291922076955.a] [A090139, A090139.P5993491295510661191.a]

end A163072

/-! ## A163072.P2405270574836556068

`A163065(n)+A090139(n)`
-/

namespace A163072.P2405270574836556068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163065 n + A090139 n

end

end A163072.P2405270574836556068

namespace A163072

/-- `A163065(n)+A090139(n)` -/
def P2405270574836556068.Spec : Prop :=
  ∀ n, P2405270574836556068.a n = A163072 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2405270574836556068.correct : P2405270574836556068.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163072] [A163072.P2405270574836556068.a, A163072.P10524958291922076955.a] [A090139, A090139.P5993491295510661191.a, A163065, A163065.P10231856712595889122.a]

end A163072

/-! ## A163072.P10197586062530707627

`A090139(n+1)-A090139(n)`
-/

namespace A163072.P10197586062530707627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090139 (n + 1) - A090139 n

end

end A163072.P10197586062530707627

namespace A163072

/-- `A090139(n+1)-A090139(n)` -/
def P10197586062530707627.Spec : Prop :=
  ∀ n, P10197586062530707627.a n = A163072 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10197586062530707627.correct : P10197586062530707627.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163072] [A163072.P10197586062530707627.a, A163072.P10524958291922076955.a] [A090139, A090139.P5993491295510661191.a]

end A163072

/-! ## A163072.P9310313249630139982

`A162773(n)+2*A090139(n)`
-/

namespace A163072.P9310313249630139982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162773 n + 2 * A090139 n

end

end A163072.P9310313249630139982

namespace A163072

/-- `A162773(n)+2*A090139(n)` -/
def P9310313249630139982.Spec : Prop :=
  ∀ n, P9310313249630139982.a n = A163072 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9310313249630139982.correct : P9310313249630139982.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163072] [A163072.P9310313249630139982.a, A163072.P10524958291922076955.a] [A090139, A090139.P5993491295510661191.a, A162773, A162773.P4225715485796992431.a]

end A163072

/-! ## A163072.P9882763646036169052

`2*A163065(n)-A162773(n)`
-/

namespace A163072.P9882763646036169052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A163065 n - A162773 n

end

end A163072.P9882763646036169052

namespace A163072

/-- `2*A163065(n)-A162773(n)` -/
def P9882763646036169052.Spec : Prop :=
  ∀ n, P9882763646036169052.a n = A163072 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9882763646036169052.correct : P9882763646036169052.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163072] [A163072.P9882763646036169052.a, A163072.P10524958291922076955.a] [A162773, A162773.P4225715485796992431.a, A163065, A163065.P10231856712595889122.a]

end A163072

/-! ## A163072.P16569347487362642296

`Δ[A000079(n)/2*A020876(n)]`
-/

namespace A163072.P16569347487362642296
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 n : ℚ) / 2 * (A020876 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A163072.P16569347487362642296

namespace A163072

/-- `Δ[A000079(n)/2*A020876(n)]` -/
def P16569347487362642296.Spec : Prop :=
  ∀ n, P16569347487362642296.a n = (A163072 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16569347487362642296.correct : P16569347487362642296.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163072] [A163072.P16569347487362642296.f1, A163072.P16569347487362642296.a, A163072.P10524958291922076955.a] [A000079, A000079.P10855139691139572931.a, A020876, A020876.P14077743003153328435.a]

end A163072

/-! ## A163072.P5470300356338971436

`Δ[A163065(n)-A162773(n)]`
-/

namespace A163072.P5470300356338971436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163065 n - A162773 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A163072.P5470300356338971436

namespace A163072

/-- `Δ[A163065(n)-A162773(n)]` -/
def P5470300356338971436.Spec : Prop :=
  ∀ n, P5470300356338971436.a n = A163072 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5470300356338971436.correct : P5470300356338971436.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163072] [A163072.P5470300356338971436.f1, A163072.P5470300356338971436.a, A163072.P10524958291922076955.a] [A162773, A162773.P4225715485796992431.a, A163065, A163065.P10231856712595889122.a]

end A163072

/-!
# A163073: a(n) = ((5+sqrt(5))*(4+sqrt(5))^n + (5-sqrt(5))*(4-sqrt(5))^n)/10.

The programs for A163073, the canonical program `A163073.P7998032801050685580` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163073 has offset 0).

The definition of A163073 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((5+sqrt(5))*(4+sqrt(5))^n+(5-sqrt(5))*(4-sqrt(5))^n)/10` (program `A163073.P5727098075234814393`, by `A163073.P5727098075234814393.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A163073.P15759782687802634626

`ogf((1-3x)/(1-8x+11x^2))`
-/

namespace A163073.P15759782687802634626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3] [1, -8, 11] n

end

end A163073.P15759782687802634626

namespace A163073

/-- `ogf((1-3x)/(1-8x+11x^2))` -/
def P15759782687802634626.Spec : Prop :=
  ∀ n, P15759782687802634626.a n = A163073 n

/-- Found by the tactic `generating_function`. -/
theorem P15759782687802634626.correct : P15759782687802634626.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A163073, Nat.add_sub_cancel, A163073.P15759782687802634626.a, A163073.P7998032801050685580.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A163073

/-! ## A163073.P7998032801050685580

`8*a(n-1)-11*a(n-2)` with `a(0)=1, a(1)=5`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163073

/-- `8*a(n-1)-11*a(n-2)` -/
def P7998032801050685580.Spec : Prop :=
  ∀ n, P7998032801050685580.a n = A163073 n

theorem P7998032801050685580.correct : P7998032801050685580.Spec := by
  intro n
  simp only [A163073]

end A163073

/-! ## A163073.P5727098075234814393

`((5+sqrt(5))*(4+sqrt(5))^n+(5-sqrt(5))*(4-sqrt(5))^n)/10`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A163073.P5727098075234814393
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((5 + Real.sqrt (5 : ℝ)) * (4 + Real.sqrt (5 : ℝ)) ^ n + (5 - Real.sqrt (5 : ℝ)) * (4 - Real.sqrt (5 : ℝ)) ^ n) / 10

end

end A163073.P5727098075234814393

namespace A163073

/-- `((5+sqrt(5))*(4+sqrt(5))^n+(5-sqrt(5))*(4-sqrt(5))^n)/10` -/
def P5727098075234814393.Spec : Prop :=
  ∀ n, P5727098075234814393.a n = (A163073 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P5727098075234814393.correct : P5727098075234814393.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A163073, Nat.add_sub_cancel, A163073.P5727098075234814393.a, A163073.P7998032801050685580.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A163073, Nat.add_sub_cancel, A163073.P5727098075234814393.a, A163073.P7998032801050685580.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A163073

/-! ## A163073.P4510535651224758235

`∑{#}[n, C(n, #)*A082761(#)]`
-/

namespace A163073.P4510535651224758235
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A082761 k

end

end A163073.P4510535651224758235

namespace A163073

/-- `∑{#}[n, C(n, #)*A082761(#)]` -/
def P4510535651224758235.Spec : Prop :=
  ∀ n, P4510535651224758235.a n = A163073 n

end A163073

/-! ## A163073.P10656054532296837419

`A108404(n)+A091870(n)`
-/

namespace A163073.P10656054532296837419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108404 n + A091870 n

end

end A163073.P10656054532296837419

namespace A163073

/-- `A108404(n)+A091870(n)` -/
def P10656054532296837419.Spec : Prop :=
  ∀ n, P10656054532296837419.a n = A163073 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10656054532296837419.correct : P10656054532296837419.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163073] [A163073.P10656054532296837419.a, A163073.P7998032801050685580.a] [A091870, A091870.P8620863928401513789.a, A108404, A108404.P9114071790083834879.a]

end A163073

/-! ## A163073.P11316203131044282614

`A292466(∑[n]+n)+A108404(n)`
-/

namespace A163073.P11316203131044282614
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292466 (∑ j ∈ Finset.range (n + 1), f1 j + n) + A108404 n

end

end A163073.P11316203131044282614

namespace A163073

/-- `A292466(∑[n]+n)+A108404(n)` -/
def P11316203131044282614.Spec : Prop :=
  ∀ n, P11316203131044282614.a n = A163073 n

end A163073

/-! ## A163073.P4245150754012751749

`A292466(A034856(n+1))+A091870(n)`
-/

namespace A163073.P4245150754012751749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292466 (A034856 (n + 1)).toNat + A091870 n

end

end A163073.P4245150754012751749

namespace A163073

/-- `A292466(A034856(n+1))+A091870(n)` -/
def P4245150754012751749.Spec : Prop :=
  ∀ n, P4245150754012751749.a n = A163073 n

end A163073

/-! ## A163073.P2852891174535364197

`A108404(n)-A057428(n)*A091870(n)`
-/

namespace A163073.P2852891174535364197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108404 n - A057428 n * A091870 n

end

end A163073.P2852891174535364197

namespace A163073

/-- `A108404(n)-A057428(n)*A091870(n)` -/
def P2852891174535364197.Spec : Prop :=
  ∀ n, P2852891174535364197.a n = A163073 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2852891174535364197.correct : P2852891174535364197.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A163073] [A163073.P2852891174535364197.a, A163073.P7998032801050685580.a] [A057428, A057428.P8574537373872850588.a, A091870, A091870.P8620863928401513789.a, A108404, A108404.P9114071790083834879.a]

end A163073

/-!
# A163075: Primes of the form k$ + 1. Here '$' denotes the swinging factorial function (A056040).

The programs for A163075, there is no canonical definition to state claims against.
-/

/-! ## A163075.P7716257874582650442

`record[A020639(n!/floor(n/2)!²+1)]`
-/

namespace A163075.P7716257874582650442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (SequenceMachineLib.roundAway ((Nat.factorial n : ℚ) / (Nat.factorial ⌊(n : ℚ) / 2⌋.toNat ^ 2 : ℚ) + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163075.P7716257874582650442

/-! ## A163075.P3942200948545351028

`record[A020639(A056040(n)+1)]`
-/

namespace A163075.P3942200948545351028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A056040 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163075.P3942200948545351028

/-! ## A163075.P9706312844418248890

`record[A020639(A182073(n)+1)]`
-/

namespace A163075.P9706312844418248890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A182073 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163075.P9706312844418248890

/-! ## A163075.P1428477358533844416

`record[A006530(record[A046521(n)+1])]`
-/

namespace A163075.P1428477358533844416
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046521 n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163075.P1428477358533844416

/-!
# A163076: Primes of the form k$ - 1. Here '$' denotes the swinging factorial function (A056040).

The programs for A163076, there is no canonical definition to state claims against.
-/

/-! ## A163076.P10946658715786848691

`p?[∪[A000984(n), A002457(n)]-1]`
-/

namespace A163076.P10946658715786848691
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002457 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A163076.P10946658715786848691

/-! ## A163076.P5640187633634804024

`A163074(lt[A000129(n+1), A286436(3*(n+1))])`
-/

namespace A163076.P5640187633634804024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286436 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163074 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A163076.P5640187633634804024

/-!
# A163077: Numbers k such that k$ + 1 is prime. Here '$' denotes the swinging factorial function (A056040).

The programs for A163077, there is no canonical definition to state claims against.
-/

/-! ## A163077.P1102616560498894207

`lt[A187633(n+2), A082584(A035316(n+1))]`
-/

namespace A163077.P1102616560498894207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187633 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082584 (A035316 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A163077.P1102616560498894207

/-! ## A163077.P17800691378362293764

`lt[A050832(n+1), A050818(A050827(2*n+5))]`
-/

namespace A163077.P17800691378362293764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050832 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050818 (A050827 (2 * n + 5)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A163077.P17800691378362293764

/-!
# A163079: Primes p such that p$ + 1 is also prime. Here '$' denotes the swinging factorial function (A056040).

The programs for A163079, there is no canonical definition to state claims against.
-/

/-! ## A163079.P15337977571231230548

`p?[A163077(n+1)]`
-/

namespace A163079.P15337977571231230548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163077 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A163079.P15337977571231230548

/-! ## A163079.P12034833984433229008

`p?[record[A163077(ceil(C(or(1, n), n)/2))]]`
-/

namespace A163079.P12034833984433229008
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163077 ⌈(Nat.choose (Nat.lor 1 n) n : ℚ) / 2⌉.toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A163079.P12034833984433229008

/-! ## A163079.P14428986816550027598

`filter[A163077(n+2), A010051(#)]`
-/

namespace A163079.P14428986816550027598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163077 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A163079.P14428986816550027598

/-! ## A163079.P10033235162808723302

`filter[A163077(n+2), A323153(#)]`
-/

namespace A163079.P10033235162808723302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163077 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A163079.P10033235162808723302

/-! ## A163079.P6005784169276762114

`filter[A163077(n+2), A327861(#)]`
-/

namespace A163079.P6005784169276762114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163077 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A327861 (f1 j).toNat = 1) n)

end

end A163079.P6005784169276762114

/-!
# A163080: Primes p such that p$ - 1 is also prime. Here '$' denotes the swinging factorial function (A056040).

The programs for A163080, there is no canonical definition to state claims against.
-/

/-! ## A163080.P6280353315635431147

`p?[A163078(n+1)]`
-/

namespace A163080.P6280353315635431147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163078 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A163080.P6280353315635431147

/-! ## A163080.P1745799729191359318

`p?[record[A163078(A152271(n))]]`
-/

namespace A163080.P1745799729191359318
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163078 (A152271 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A163080.P1745799729191359318

/-! ## A163080.P15162532109525976625

`filter[A163078(n+1), A010051(#)]`
-/

namespace A163080.P15162532109525976625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163078 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A163080.P15162532109525976625

/-! ## A163080.P16568214582134098603

`∩[A000040(n+1), A163078(n+1)]`
-/

namespace A163080.P16568214582134098603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163078 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163080.P16568214582134098603

/-! ## A163080.P3058968669513036726

`∩[A006005(n+1), A163078(n+1)]`
-/

namespace A163080.P3058968669513036726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163078 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163080.P3058968669513036726

/-!
# A163081: Primes of the form p$ + 1 where p is prime, where '$' denotes the swinging factorial (A056040).

The programs for A163081, there is no canonical definition to state claims against.
-/

/-! ## A163081.P13469334139145400784

`A056040(A163079(n+1))+1`
-/

namespace A163081.P13469334139145400784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056040 (A163079 (n + 1)).toNat + 1

end

end A163081.P13469334139145400784

/-!
# A163082: Primes of the form p$ - 1 where p is prime, where '$' denotes the swinging factorial (A056040).

The programs for A163082, there is no canonical definition to state claims against.
-/

/-! ## A163082.P4014748402889293315

`A056040(A163080(n+1))-1`
-/

namespace A163082.P4014748402889293315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056040 (A163080 (n + 1)).toNat - 1

end

end A163082.P4014748402889293315

/-!
# A163084: Number of reduced words of length n in Coxeter group on 13 generators S_i with relations (S_i)^2 = (S_i S_j)^4 = I.

The programs for A163084, there is no canonical definition to state claims against.
-/

/-! ## A163084.P7629379977121796153

`A166558(n)-A326463(A064898(n))`
-/

namespace A163084.P7629379977121796153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166558 n - A326463 (A064898 n).toNat

end

end A163084.P7629379977121796153

/-!
# A163085: Product of first n swinging factorials (A056040).

The programs for A163085, the canonical program `A163085.P3618263368506217731` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163085 has offset 0).

The definition of A163085 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A163085.P3618263368506217731

`a(n-1)*n!/floor(n/2)!²` with `a(0)=1`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A163085

/-- `a(n-1)*n!/floor(n/2)!²` -/
def P3618263368506217731.Spec : Prop :=
  ∀ n, P3618263368506217731.a n = (A163085 n : ℚ)

end A163085

/-! ## A163085.P6212927175520626229

`∏[n!/floor(n/2)!²]`
-/

namespace A163085.P6212927175520626229
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) / (Nat.factorial ⌊(n : ℚ) / 2⌋.toNat ^ 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A163085.P6212927175520626229

namespace A163085

/-- `∏[n!/floor(n/2)!²]` -/
def P6212927175520626229.Spec : Prop :=
  ∀ n, P6212927175520626229.a n = (A163085 n : ℚ)

end A163085

/-! ## A163085.P16948932791253475829

`∏[n^(n%2)*C(2*floor(n/2), floor(n/2))]`
-/

namespace A163085.P16948932791253475829
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ (n % 2) * Nat.choose (2 * ⌊(n : ℚ) / 2⌋).toNat ⌊(n : ℚ) / 2⌋.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A163085.P16948932791253475829

namespace A163085

/-- `∏[n^(n%2)*C(2*floor(n/2), floor(n/2))]` -/
def P16948932791253475829.Spec : Prop :=
  ∀ n, (P16948932791253475829.a n : ℤ) = A163085 n

end A163085

/-! ## A163085.P2769112136962194922

`∏[A056040(n)]`
-/

namespace A163085.P2769112136962194922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A163085.P2769112136962194922

namespace A163085

/-- `∏[A056040(n)]` -/
def P2769112136962194922.Spec : Prop :=
  ∀ n, P2769112136962194922.a n = A163085 n

end A163085

/-! ## A163085.P16363928275632685312

`∏[sqrt(A327998(n))]`
-/

namespace A163085.P16363928275632685312
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A327998 n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A163085.P16363928275632685312

namespace A163085

/-- `∏[sqrt(A327998(n))]` -/
def P16363928275632685312.Spec : Prop :=
  ∀ n, P16363928275632685312.a n = (A163085 n : ℝ)

end A163085

/-!
# A163086: Product of first n terms of A163085.

The programs for A163086, there is no canonical definition to state claims against.
-/

/-! ## A163086.P7072277422661575242

`∏[∏[n!/floor(n/2)!²]]`
-/

namespace A163086.P7072277422661575242
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) / (Nat.factorial ⌊(n : ℚ) / 2⌋.toNat ^ 2 : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A163086.P7072277422661575242

/-! ## A163086.P17278032054299828296

`∏[A163085(n)]`
-/

namespace A163086.P17278032054299828296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163085 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A163086.P17278032054299828296

/-! ## A163086.P16732664292966521782

`∏[∏[A056040(n)]]`
-/

namespace A163086.P16732664292966521782
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056040 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A163086.P16732664292966521782

/-! ## A163086.P325244531081949106

`∏[∏[sqrt(A327998(n))]]`
-/

namespace A163086.P325244531081949106
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A327998 n : ℝ)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A163086.P325244531081949106

/-! ## A163086.P5967897679693568619

`∏[∏[A182073(∑[n])]]`
-/

namespace A163086.P5967897679693568619
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182073 (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A163086.P5967897679693568619

/-!
# A163087: Product{k|n} k$. Here '$' denotes the swinging factorial function (A056040).

The programs for A163087, the canonical program `A163087.P13228092064453547001` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163087 has offset 0).

The definition of A163087 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 144 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A163087.P13228092064453547001

`∏{d}[n, A056040(#)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A163087

/-- `∏{d}[n, A056040(#)]` -/
def P13228092064453547001.Spec : Prop :=
  ∀ n, P13228092064453547001.a n = A163087 n

theorem P13228092064453547001.correct : P13228092064453547001.Spec := by
  intro n
  simp only [A163087]

end A163087

/-! ## A163087.P8945399007761971600

`A056040(n)*A163088(n)`
-/

namespace A163087.P8945399007761971600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056040 n * A163088 n

end

end A163087.P8945399007761971600

namespace A163087

/-- `A056040(n)*A163088(n)` -/
def P8945399007761971600.Spec : Prop :=
  ∀ n, P8945399007761971600.a n = A163087 n

end A163087

/-! ## A163087.P285642474503334843

`sqrt(A327998(n))*A163088(n)`
-/

namespace A163087.P285642474503334843
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A327998 n : ℝ) * (A163088 n : ℝ)

end

end A163087.P285642474503334843

namespace A163087

/-- `sqrt(A327998(n))*A163088(n)` -/
def P285642474503334843.Spec : Prop :=
  ∀ n, P285642474503334843.a n = (A163087 n : ℝ)

end A163087

/-! ## A163087.P17265027407135622948

`n!/A163089(n)`
-/

namespace A163087.P17265027407135622948
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) / (A163089 n : ℚ)

end

end A163087.P17265027407135622948

namespace A163087

/-- `n!/A163089(n)` -/
def P17265027407135622948.Spec : Prop :=
  ∀ n, P17265027407135622948.a n = (A163087 n : ℚ)

end A163087

/-! ## A163087.P11420774371447359471

`A000142(n)/A163089(n)`
-/

namespace A163087.P11420774371447359471
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 n : ℚ) / (A163089 n : ℚ)

end

end A163087.P11420774371447359471

namespace A163087

/-- `A000142(n)/A163089(n)` -/
def P11420774371447359471.Spec : Prop :=
  ∀ n, P11420774371447359471.a n = (A163087 n : ℚ)

end A163087

/-!
# A163088: (Product{k|n} k$) / n$. Here '$' denotes the swinging factorial function (A056040).

The programs for A163088, the canonical program `A163088.P2830907696303753989` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163088 has offset 0).

The definition of A163088 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A163087, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A163088.P2830907696303753989

`A163087(n)/A056040(n)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A163088

/-- `A163087(n)/A056040(n)` -/
def P2830907696303753989.Spec : Prop :=
  ∀ n, P2830907696303753989.a n = (A163088 n : ℚ)

end A163088

/-! ## A163088.P6243749990575488197

`A163087(n)/sqrt(A327998(n))`
-/

namespace A163088.P6243749990575488197
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A163087 n : ℝ) / Real.sqrt (A327998 n : ℝ)

end

end A163088.P6243749990575488197

namespace A163088

/-- `A163087(n)/sqrt(A327998(n))` -/
def P6243749990575488197.Spec : Prop :=
  ∀ n, P6243749990575488197.a n = (A163088 n : ℝ)

end A163088

/-! ## A163088.P14884929254218494400

`A163087(n)/(∑[char[2*n]]*A057977(n))`
-/

namespace A163088.P14884929254218494400
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163087 n : ℚ) / (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A057977 n : ℚ)

end

end A163088.P14884929254218494400

namespace A163088

/-- `A163087(n)/(∑[char[2*n]]*A057977(n))` -/
def P14884929254218494400.Spec : Prop :=
  ∀ n, P14884929254218494400.a n = (A163088 n : ℚ)

end A163088

/-! ## A163088.P4955240826862142278

`A163087(n)/A328001(A000217(n))`
-/

namespace A163088.P4955240826862142278
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163087 n : ℚ) / (A328001 (A000217 n).toNat : ℚ)

end

end A163088.P4955240826862142278

namespace A163088

/-- `A163087(n)/A328001(A000217(n))` -/
def P4955240826862142278.Spec : Prop :=
  ∀ n, P4955240826862142278.a n = (A163088 n : ℚ)

end A163088

/-! ## A163088.P15558818191592772113

`A163087(n)/A182073(∑[n])`
-/

namespace A163088.P15558818191592772113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163087 n : ℚ) / (A182073 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ)

end

end A163088.P15558818191592772113

namespace A163088

/-- `A163087(n)/A182073(∑[n])` -/
def P15558818191592772113.Spec : Prop :=
  ∀ n, P15558818191592772113.a n = (A163088 n : ℚ)

end A163088

/-!
# A163089: n! / (Product{k|n} k$). Here '$' denotes the swinging factorial function (A056040).

The programs for A163089, the canonical program `A163089.P10666734151274875849` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163089 has offset 0).

The definition of A163089 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A163087, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A163089.P10666734151274875849

`n!/A163087(n)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A163089

/-- `n!/A163087(n)` -/
def P10666734151274875849.Spec : Prop :=
  ∀ n, P10666734151274875849.a n = (A163089 n : ℚ)

end A163089

/-! ## A163089.P4260262925950802469

`A000142(n)/A163087(n)`
-/

namespace A163089.P4260262925950802469
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 n : ℚ) / (A163087 n : ℚ)

end

end A163089.P4260262925950802469

namespace A163089

/-- `A000142(n)/A163087(n)` -/
def P4260262925950802469.Spec : Prop :=
  ∀ n, P4260262925950802469.a n = (A163089 n : ℚ)

end A163089

/-! ## A163089.P9572840865910456322

`n!/(A056040(n)*A163088(n))`
-/

namespace A163089.P9572840865910456322
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) / (A056040 n * A163088 n : ℚ)

end

end A163089.P9572840865910456322

namespace A163089

/-- `n!/(A056040(n)*A163088(n))` -/
def P9572840865910456322.Spec : Prop :=
  ∀ n, P9572840865910456322.a n = (A163089 n : ℚ)

end A163089

/-! ## A163089.P1661883115688417982

`A094587(A000217(n))/A163087(n)`
-/

namespace A163089.P1661883115688417982
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A094587 (A000217 n).toNat : ℚ) / (A163087 n : ℚ)

end

end A163089.P1661883115688417982

namespace A163089

/-- `A094587(A000217(n))/A163087(n)` -/
def P1661883115688417982.Spec : Prop :=
  ∀ n, P1661883115688417982.a n = (A163089 n : ℚ)

end A163089

/-!
# A163090: Number of reduced words of length n in Coxeter group on 14 generators S_i with relations (S_i)^2 = (S_i S_j)^4 = I.

The programs for A163090, there is no canonical definition to state claims against.
-/

/-! ## A163090.P11379885695071288936

`A167700(A182053(2*(n+1)))+A030008(n)`
-/

namespace A163090.P11379885695071288936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167700 (A182053 (2 * (n + 1))).toNat + A030008 n

end

end A163090.P11379885695071288936

/-!
# A163094: a(n) = A162796(n)/2.

The programs for A163094, there is no canonical definition to state claims against.
-/

/-! ## A163094.P18438464658834823703

`A162796(n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A163094.P18438464658834823703
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162796 n : ℚ) / 2

end

end A163094.P18438464658834823703

/-! ## A163094.P13986077347781220361

`∑[A162794(n)/2]`
-/

namespace A163094.P13986077347781220361
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162794 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163094.P13986077347781220361

/-! ## A163094.P2103613513196073901

`A255747(2*n)/2`
-/

namespace A163094.P2103613513196073901
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255747 (2 * n) : ℚ) / 2

end

end A163094.P2103613513196073901

/-! ## A163094.P8055602650139499429

`∑[A139251(2*n)/2]`
-/

namespace A163094.P8055602650139499429
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139251 (2 * n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A163094.P8055602650139499429

/-! ## A163094.P6419616303862872572

`A266530(4*n+2)/4`
-/

namespace A163094.P6419616303862872572
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266530 (4 * n + 2) : ℚ) / 4

end

end A163094.P6419616303862872572

/-! ## A163094.P15076063316540278538

`floor(A169707(2*n+1)/8)`
-/

namespace A163094.P15076063316540278538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A169707 (2 * n + 1) : ℚ) / 8⌋

end

end A163094.P15076063316540278538

/-! ## A163094.P4016800735436504961

`record[A255747(and(n, n+1))/2]`
-/

namespace A163094.P4016800735436504961
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255747 (Nat.land n (n + 1)) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163094.P4016800735436504961

/-! ## A163094.P16822734962146528576

`record[A255747(n%or(1, n))/2]`
-/

namespace A163094.P16822734962146528576
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255747 (n % Nat.lor 1 n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A163094.P16822734962146528576

/-! ## A163094.P10007848840469073462

`A160406(2*n+1)-(2*n+1)`
-/

namespace A163094.P10007848840469073462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160406 (2 * n + 1) - (2 * n + 1 : ℤ)

end

end A163094.P10007848840469073462

/-! ## A163094.P17874318935225707325

`A001281(A162796(n))`
-/

namespace A163094.P17874318935225707325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A162796 n).toNat

end

end A163094.P17874318935225707325

/-!
# A163095: a(n) = A000788(n)^2.

The programs for A163095, the canonical program `A163095.P4667298633254708483` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A163095 has offset 0).

The definition of A163095 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000788, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A163095.P4667298633254708483

`A000788(n)²`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A163095

/-- `A000788(n)²` -/
def P4667298633254708483.Spec : Prop :=
  ∀ n, P4667298633254708483.a n = A163095 n

theorem P4667298633254708483.correct : P4667298633254708483.Spec := by
  intro n
  simp only [A163095]

end A163095

/-! ## A163095.P13067128506501581407

`∑[a(and(n-1, n))+1]²` with `a(0)=0`
-/

namespace A163095.P13067128506501581407
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (Int.land ((n : ℤ) - 1) (n : ℤ)).toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A163095.P13067128506501581407

namespace A163095

/-- `∑[a(and(n-1, n))+1]²` -/
def P13067128506501581407.Spec : Prop :=
  ∀ n, (P13067128506501581407.a n : ℤ) = A163095 n

end A163095

/-! ## A163095.P12000790054343943963

`∑[∑[∑{e}[xor(n, -n), 2-#]]]²`
-/

namespace A163095.P12000790054343943963
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-(n : ℤ))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, (2 - (Nat.factorization (f3 n).natAbs p : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A163095.P12000790054343943963

namespace A163095

/-- `∑[∑[∑{e}[xor(n, -n), 2-#]]]²` -/
def P12000790054343943963.Spec : Prop :=
  ∀ n, P12000790054343943963.a n = A163095 n

end A163095

/-! ## A163095.P7283637914915217861

`∑[a(and(n, n-1))+1]^2` with `a(0)=0`
-/

namespace A163095.P7283637914915217861
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A163095.P7283637914915217861

namespace A163095

/-- `∑[a(and(n, n-1))+1]^2` -/
def P7283637914915217861.Spec : Prop :=
  ∀ n, (P7283637914915217861.a n : ℤ) = A163095 n

end A163095

/-! ## A163095.P9973372832566513469

`∑[a(floor(n/2))+n%2]²` with `a(0)=0`
-/

namespace A163095.P9973372832566513469
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 ⌊(n : ℚ) / 2⌋.toNat + n % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A163095.P9973372832566513469

namespace A163095

/-- `∑[a(floor(n/2))+n%2]²` -/
def P9973372832566513469.Spec : Prop :=
  ∀ n, (P9973372832566513469.a n : ℤ) = A163095 n

end A163095

/-! ## A163095.P7320053135950169303

`∑[a(floor(n/2))+2-gcd(2, n)]²` with `a(0)=0`
-/

namespace A163095.P7320053135950169303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 ⌊(n : ℚ) / 2⌋.toNat + (2 - (Nat.gcd 2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A163095.P7320053135950169303

namespace A163095

/-- `∑[a(floor(n/2))+2-gcd(2, n)]²` -/
def P7320053135950169303.Spec : Prop :=
  ∀ n, P7320053135950169303.a n = A163095 n

end A163095

/-! ## A163095.P18025001927538057488

`∑[n-(∑[val(n+1, 2)]-val(n+1, 2))]²`
-/

namespace A163095.P18025001927538057488
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (SequenceMachineLib.valuation (n + 1) 2 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A163095.P18025001927538057488

namespace A163095

/-- `∑[n-(∑[val(n+1, 2)]-val(n+1, 2))]²` -/
def P18025001927538057488.Spec : Prop :=
  ∀ n, P18025001927538057488.a n = A163095 n

end A163095

/-! ## A163095.P6803389785261603226

`∑[A000120(n)]²`
-/

namespace A163095.P6803389785261603226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A163095.P6803389785261603226

namespace A163095

/-- `∑[A000120(n)]²` -/
def P6803389785261603226.Spec : Prop :=
  ∀ n, P6803389785261603226.a n = A163095 n

end A163095

/-! ## A163095.P13748179115024420283

`∑[log2(A001316(n))]²`
-/

namespace A163095.P13748179115024420283
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A001316 n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A163095.P13748179115024420283

namespace A163095

/-- `∑[log2(A001316(n))]²` -/
def P13748179115024420283.Spec : Prop :=
  ∀ n, P13748179115024420283.a n = (A163095 n : ℝ)

end A163095

/-! ## A163095.P11828982689379850800

`∑[∑[A088705(n)]]²`
-/

namespace A163095.P11828982689379850800
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088705 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A163095.P11828982689379850800

namespace A163095

/-- `∑[∑[A088705(n)]]²` -/
def P11828982689379850800.Spec : Prop :=
  ∀ n, P11828982689379850800.a n = A163095 n

end A163095

/-! ## A163095.P7550752018874160176

`(∑[A324467(n)]/3)²`
-/

namespace A163095.P7550752018874160176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324467 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 3) ^ 2

end

end A163095.P7550752018874160176

namespace A163095

/-- `(∑[A324467(n)]/3)²` -/
def P7550752018874160176.Spec : Prop :=
  ∀ n, P7550752018874160176.a n = (A163095 n : ℚ)

end A163095

/-! ## A163095.P11878622071649033782

`∑[val(A102377(n), 2)]²`
-/

namespace A163095.P11878622071649033782
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A102377 n).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A163095.P11878622071649033782

namespace A163095

/-- `∑[val(A102377(n), 2)]²` -/
def P11878622071649033782.Spec : Prop :=
  ∀ n, (P11878622071649033782.a n : ℤ) = A163095 n

end A163095

/-! ## A163095.P18228629737134119740

`∑[val(A160713(n), 2)]²`
-/

namespace A163095.P18228629737134119740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A160713 n).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A163095.P18228629737134119740

namespace A163095

/-- `∑[val(A160713(n), 2)]²` -/
def P18228629737134119740.Spec : Prop :=
  ∀ n, (P18228629737134119740.a n : ℤ) = A163095 n

end A163095

/-! ## A163095.P10743998149265214642

`∑[n-A011371(n)]²`
-/

namespace A163095.P10743998149265214642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A011371 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A163095.P10743998149265214642

namespace A163095

/-- `∑[n-A011371(n)]²` -/
def P10743998149265214642.Spec : Prop :=
  ∀ n, P10743998149265214642.a n = A163095 n

end A163095

/-! ## A163095.P7932495298084649712

`∑[n-A092391(n)]²`
-/

namespace A163095.P7932495298084649712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A092391 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A163095.P7932495298084649712

namespace A163095

/-- `∑[n-A092391(n)]²` -/
def P7932495298084649712.Spec : Prop :=
  ∀ n, P7932495298084649712.a n = A163095 n

end A163095

/-! ## A163095.P16596866075287337184

`(∑[n]-A174605(n))²`
-/

namespace A163095.P16596866075287337184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A174605 n) ^ 2

end

end A163095.P16596866075287337184

namespace A163095

/-- `(∑[n]-A174605(n))²` -/
def P16596866075287337184.Spec : Prop :=
  ∀ n, P16596866075287337184.a n = A163095 n

end A163095

/-! ## A163095.P8560684704383819296

`∑[log2(Δ[A006046(n)])]²`
-/

namespace A163095.P8560684704383819296
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006046 n

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (f2 (n + 1) - f2 n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A163095.P8560684704383819296

namespace A163095

/-- `∑[log2(Δ[A006046(n)])]²` -/
def P8560684704383819296.Spec : Prop :=
  ∀ n, P8560684704383819296.a n = (A163095 n : ℝ)

end A163095

/-! ## A163095.P9913257427726565943

`∑[∑{d}[n, A297115(#)]]²`
-/

namespace A163095.P9913257427726565943
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A297115 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A163095.P9913257427726565943

namespace A163095

/-- `∑[∑{d}[n, A297115(#)]]²` -/
def P9913257427726565943.Spec : Prop :=
  ∀ n, P9913257427726565943.a n = A163095 n

end A163095

/-! ## A163095.P15242914984459885253

`∑[log2(A060632(2*n))]²`
-/

namespace A163095.P15242914984459885253
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A060632 (2 * n) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A163095.P15242914984459885253

namespace A163095

/-- `∑[log2(A060632(2*n))]²` -/
def P15242914984459885253.Spec : Prop :=
  ∀ n, P15242914984459885253.a n = (A163095 n : ℝ)

end A163095

/-! ## A163095.P17645974420067875104

`∑[log2(A102376(n))/2]²`
-/

namespace A163095.P17645974420067875104
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A102376 n : ℝ) / 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A163095.P17645974420067875104

namespace A163095

/-- `∑[log2(A102376(n))/2]²` -/
def P17645974420067875104.Spec : Prop :=
  ∀ n, P17645974420067875104.a n = (A163095 n : ℝ)

end A163095

/-!
# A163096: Odd numbers with an even number of partitions.

The programs for A163096, there is no canonical definition to state claims against.
-/

/-! ## A163096.P8391629691386651658

`∩[2*n+1, A209920(n+1)]`
-/

namespace A163096.P8391629691386651658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209920 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163096.P8391629691386651658

/-! ## A163096.P13607837404727989820

`∩[A209920(n+1), A020742(n)]`
-/

namespace A163096.P13607837404727989820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209920 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020742 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163096.P13607837404727989820

/-! ## A163096.P6770162859917913235

`∩[A209920(n+1), A060747(n)]`
-/

namespace A163096.P6770162859917913235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209920 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060747 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163096.P6770162859917913235

/-! ## A163096.P18317598733549468379

`∩[A209920(n+1), A140139(n+1)]`
-/

namespace A163096.P18317598733549468379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209920 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140139 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163096.P18317598733549468379

/-! ## A163096.P11898772016954546272

`∩[A209920(n+1), A144396(n+1)]`
-/

namespace A163096.P11898772016954546272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209920 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144396 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163096.P11898772016954546272

/-! ## A163096.P62317217760828374

`∩[2*n+1, A001560(n+1)]`
-/

namespace A163096.P62317217760828374
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001560 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163096.P62317217760828374

/-! ## A163096.P16822341000667473280

`∩[A001560(n+1), A004273(n)]`
-/

namespace A163096.P16822341000667473280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001560 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163096.P16822341000667473280

/-! ## A163096.P6072752414584028476

`∩[A001560(n+1), A020742(n)]`
-/

namespace A163096.P6072752414584028476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001560 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020742 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163096.P6072752414584028476

/-! ## A163096.P3305698702077968331

`∩[A001560(n+1), A060747(n)]`
-/

namespace A163096.P3305698702077968331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001560 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060747 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163096.P3305698702077968331

/-! ## A163096.P3433580285604494462

`∩[A001560(n+1), A062545(n)]`
-/

namespace A163096.P3433580285604494462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001560 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062545 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163096.P3433580285604494462

/-! ## A163096.P2188038197427659607

`∩[A001560(n+1), A223134(n)]`
-/

namespace A163096.P2188038197427659607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001560 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223134 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163096.P2188038197427659607

/-! ## A163096.P4158260000978298910

`∩[A001560(n+1), A005818(n+1)]`
-/

namespace A163096.P4158260000978298910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001560 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005818 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163096.P4158260000978298910

/-! ## A163096.P6302064753697047886

`∩[A001560(n+1), A020735(n+1)]`
-/

namespace A163096.P6302064753697047886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001560 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020735 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163096.P6302064753697047886

/-! ## A163096.P1501796259933527142

`∩[A001560(n+1), A144396(n+1)]`
-/

namespace A163096.P1501796259933527142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001560 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144396 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163096.P1501796259933527142

/-! ## A163096.P17432600936827010362

`lt[A040051(n), n%2]`
-/

namespace A163096.P17432600936827010362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040051 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A163096.P17432600936827010362

/-! ## A163096.P16942172664842316688

`eq[1, (A000025(n)+1)%2]`
-/

namespace A163096.P16942172664842316688
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000025 n + 1) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163096.P16942172664842316688

/-! ## A163096.P8382307764429302858

`lt[and(1, A081362(n))%2, and(1, n)]`
-/

namespace A163096.P8382307764429302858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.land 1 (A081362 n)) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A163096.P8382307764429302858

/-! ## A163096.P15566242414196453018

`eq[A040051(n), A142150(n)]`
-/

namespace A163096.P15566242414196453018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040051 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A163096.P15566242414196453018

/-! ## A163096.P16448289834472931575

`eq[A040051(n), A237420(n)]`
-/

namespace A163096.P16448289834472931575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040051 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237420 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A163096.P16448289834472931575

/-! ## A163096.P12887640255437925037

`eq[A040051(n), A266439(n)]`
-/

namespace A163096.P12887640255437925037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040051 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266439 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A163096.P12887640255437925037

/-!
# A163097: Even numbers with an odd number of partitions.

The programs for A163097, there is no canonical definition to state claims against.
-/

/-! ## A163097.P1431176355226328379

`2*A163099(1+n)`
-/

namespace A163097.P1431176355226328379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A163099 (1 + n)

end

end A163097.P1431176355226328379

/-! ## A163097.P14323998140838388615

`2*comp[A163098(n+1)]`
-/

namespace A163097.P14323998140838388615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163098 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A163097.P14323998140838388615

/-! ## A163097.P2447412708437402672

`∩[2*n, A052002(n+1)]`
-/

namespace A163097.P2447412708437402672
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052002 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163097.P2447412708437402672

/-! ## A163097.P9727213490250714992

`A005843(A163099(n+1))`
-/

namespace A163097.P9727213490250714992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A163099 (n + 1)).toNat

end

end A163097.P9727213490250714992

/-! ## A163097.P2234859963409319535

`∩[A052002(n+1), A005843(n)]`
-/

namespace A163097.P2234859963409319535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052002 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163097.P2234859963409319535

/-! ## A163097.P1669804682275527346

`∩[A052002(n+1), A163300(n+1)]`
-/

namespace A163097.P1669804682275527346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052002 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163300 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163097.P1669804682275527346

/-! ## A163097.P11728534214826135836

`∩[2*n, A209920(n+1)]`
-/

namespace A163097.P11728534214826135836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209920 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163097.P11728534214826135836

/-! ## A163097.P11235121654139217817

`∩[A209920(n+1), A004271(n)]`
-/

namespace A163097.P11235121654139217817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209920 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004271 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163097.P11235121654139217817

/-! ## A163097.P16280398688623529303

`∩[A209920(n+1), A004272(n)]`
-/

namespace A163097.P16280398688623529303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209920 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004272 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163097.P16280398688623529303

/-! ## A163097.P15599507955049511875

`∩[A209920(n+1), A004275(n)]`
-/

namespace A163097.P15599507955049511875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209920 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163097.P15599507955049511875

/-! ## A163097.P6888439454744170556

`∩[A209920(n+1), A005843(n)]`
-/

namespace A163097.P6888439454744170556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209920 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A163097.P6888439454744170556

/-! ## A163097.P469247113405521944

`comp[or(n, A040051(n))]`
-/

namespace A163097.P469247113405521944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (A040051 n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A163097.P469247113405521944

/-! ## A163097.P4826673327449412192

`eq[1, A053268(n)%2]`
-/

namespace A163097.P4826673327449412192
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A053268 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163097.P4826673327449412192

/-! ## A163097.P5862516912598941847

`eq[1, A081362(n)%2]`
-/

namespace A163097.P5862516912598941847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A081362 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163097.P5862516912598941847

/-! ## A163097.P11023422208230666409

`filter[2*n, A040051(#)]`
-/

namespace A163097.P11023422208230666409
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A040051 (f1 j) = 1) n)

end

end A163097.P11023422208230666409

/-! ## A163097.P6500315086324834862

`filter[2*n, A069935(#)]`
-/

namespace A163097.P6500315086324834862
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069935 (f1 j) = 1) n)

end

end A163097.P6500315086324834862

/-! ## A163097.P6077594547392132622

`2*eq[1, A040051(2*n)]`
-/

namespace A163097.P6077594547392132622
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040051 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163097.P6077594547392132622

/-! ## A163097.P2404683074813218750

`2*lt[A278478(2*n), 1]`
-/

namespace A163097.P2404683074813218750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278478 (2 * n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A163097.P2404683074813218750

/-! ## A163097.P14770245323386570045

`2*lt[A355676(2*n), 1]`
-/

namespace A163097.P14770245323386570045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355676 (2 * n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A163097.P14770245323386570045

/-! ## A163097.P15835752169250556202

`lt[n%2, A000700(n)%2]`
-/

namespace A163097.P15835752169250556202
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000700 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A163097.P15835752169250556202

/-!
# A163098: a(n) = A127219(n)/2.

The programs for A163098, there is no canonical definition to state claims against.
-/

/-! ## A163098.P3566035215304553465

`A127219(n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A163098.P3566035215304553465
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127219 (n + 1) : ℚ) / 2

end

end A163098.P3566035215304553465

/-! ## A163098.P6907944321403951500

`comp[A163099(1+n)]`
-/

namespace A163098.P6907944321403951500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163099 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A163098.P6907944321403951500

/-! ## A163098.P14669354424493549228

`lt[A069910(n)%2, 1]`
-/

namespace A163098.P14669354424493549228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A069910 n) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A163098.P14669354424493549228

/-! ## A163098.P529314759460386860

`lt[0, A278478(2*n)]`
-/

namespace A163098.P529314759460386860
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278478 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A163098.P529314759460386860

/-! ## A163098.P12382518555259270227

`lt[0, A355676(2*n)]`
-/

namespace A163098.P12382518555259270227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355676 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A163098.P12382518555259270227

/-! ## A163098.P18316216191511003051

`eq[0, A000039(n)%2]`
-/

namespace A163098.P18316216191511003051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000039 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163098.P18316216191511003051

/-! ## A163098.P3144125185786998283

`eq[0, A040051(2*n)]`
-/

namespace A163098.P3144125185786998283
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040051 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163098.P3144125185786998283

/-! ## A163098.P15229296652500085838

`A001281(A127219(n+1))`
-/

namespace A163098.P15229296652500085838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A127219 (n + 1)).toNat

end

end A163098.P15229296652500085838

/-! ## A163098.P12037325946797498488

`eq[0, A058696(n)%2]`
-/

namespace A163098.P12037325946797498488
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A058696 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163098.P12037325946797498488

/-! ## A163098.P4808566642672604304

`eq[0, A000041(2*n)%2]`
-/

namespace A163098.P4808566642672604304
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000041 (2 * n)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163098.P4808566642672604304

/-!
# A163099: a(n) = A163097(n)/2.

The programs for A163099, there is no canonical definition to state claims against.
-/

/-! ## A163099.P10488960389322977385

`A163097(n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A163099.P10488960389322977385
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163097 (n + 1) : ℚ) / 2

end

end A163099.P10488960389322977385

/-! ## A163099.P12809153444511916468

`comp[A163098(1+n)]`
-/

namespace A163099.P12809153444511916468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163098 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A163099.P12809153444511916468

/-! ## A163099.P4421418873786713616

`∩[A052002(n+1), A005843(n)]/2`
-/

namespace A163099.P4421418873786713616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052002 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A163099.P4421418873786713616

/-! ## A163099.P12282480075427440137

`∩[A052002(n+1), A163300(n+1)]/2`
-/

namespace A163099.P12282480075427440137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052002 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163300 (n + 1)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A163099.P12282480075427440137

/-! ## A163099.P13434274825186398004

`∩[A209920(n+1), A004271(n)]/2`
-/

namespace A163099.P13434274825186398004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209920 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004271 n

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A163099.P13434274825186398004

/-! ## A163099.P13827067663579682352

`∩[A209920(n+1), A004272(n)]/2`
-/

namespace A163099.P13827067663579682352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209920 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004272 n

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A163099.P13827067663579682352

/-! ## A163099.P2437134919213804408

`∩[A209920(n+1), A004275(n)]/2`
-/

namespace A163099.P2437134919213804408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209920 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 n

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A163099.P2437134919213804408

/-! ## A163099.P14510272983081161514

`∩[A209920(n+1), A005843(n)]/2`
-/

namespace A163099.P14510272983081161514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209920 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A163099.P14510272983081161514

/-! ## A163099.P9900938102944833972

`eq[0, A278478(2*n)]`
-/

namespace A163099.P9900938102944833972
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278478 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163099.P9900938102944833972

/-! ## A163099.P12515137626018912641

`eq[0, A355676(2*n)]`
-/

namespace A163099.P12515137626018912641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355676 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163099.P12515137626018912641

/-! ## A163099.P6860554442442219788

`lt[0, A040051(2*n)]`
-/

namespace A163099.P6860554442442219788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040051 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A163099.P6860554442442219788

/-! ## A163099.P16320176543152270964

`eq[1, A069935(2*n)]`
-/

namespace A163099.P16320176543152270964
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069935 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163099.P16320176543152270964

/-! ## A163099.P15662449279367748188

`eq[1, and(1, A000025(2*n))]`
-/

namespace A163099.P15662449279367748188
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A000025 (2 * n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A163099.P15662449279367748188

/-! ## A163099.P15395997814595763353

`A001281(A163097(n+1))`
-/

namespace A163099.P15395997814595763353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A163097 (n + 1)).toNat

end

end A163099.P15395997814595763353

/-! ## A163099.P7093316535561875824

`eq[A000034(n), A040051(n)]/2`
-/

namespace A163099.P7093316535561875824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040051 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℚ) / 2

end

end A163099.P7093316535561875824

/-! ## A163099.P16845597901917029522

`eq[A010684(n), A040051(n)]/2`
-/

namespace A163099.P16845597901917029522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010684 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040051 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℚ) / 2

end

end A163099.P16845597901917029522

/-! ## A163099.P14969277898724609633

`eq[A010685(n), A040051(n)]/2`
-/

namespace A163099.P14969277898724609633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010685 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040051 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℚ) / 2

end

end A163099.P14969277898724609633

/-! ## A163099.P14235926303244101015

`eq[A010686(n), A040051(n)]/2`
-/

namespace A163099.P14235926303244101015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010686 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040051 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℚ) / 2

end

end A163099.P14235926303244101015

/-! ## A163099.P4773168634279335086

`eq[A010687(n), A040051(n)]/2`
-/

namespace A163099.P4773168634279335086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010687 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040051 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℚ) / 2

end

end A163099.P4773168634279335086

/-! ## A163099.P11634778294422601314

`eq[A010688(n), A040051(n)]/2`
-/

namespace A163099.P11634778294422601314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010688 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040051 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℚ) / 2

end

end A163099.P11634778294422601314

