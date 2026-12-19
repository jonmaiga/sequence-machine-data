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
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C003
import Seq.B003.C005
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A206400: Number of composites of the form n^2 + 1 between two successive primes of this form.

The programs for A206400, there is no canonical definition to state claims against.
-/

/-! ## A206400.P11266916216945494891

`A214516(1+n)-1`
-/

namespace A206400.P11266916216945494891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214516 (1 + n) - 1

end

end A206400.P11266916216945494891

/-! ## A206400.P16268195314057588210

`A341521(C(A214516(n+1), 2))`
-/

namespace A206400.P16268195314057588210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341521 (Nat.choose (A214516 (n + 1)).toNat 2)

end

end A206400.P16268195314057588210

/-! ## A206400.P2266806863427962068

`∑[A214516(n+1)]%A005574(n+1)`
-/

namespace A206400.P2266806863427962068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214516 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A005574 (n + 1))

end

end A206400.P2266806863427962068

/-! ## A206400.P17334986641109478995

`2*A001912(n+1)-A090693(n+1)`
-/

namespace A206400.P17334986641109478995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001912 (n + 1) - A090693 (n + 1)

end

end A206400.P17334986641109478995

/-! ## A206400.P16197563255145254014

`Δ[A005574(1+n)]-1`
-/

namespace A206400.P16197563255145254014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005574 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A206400.P16197563255145254014

/-! ## A206400.P10007877911813568491

`Δ[A089593(n+1)]-1`
-/

namespace A206400.P10007877911813568491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089593 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A206400.P10007877911813568491

/-! ## A206400.P17792855284467146249

`Δ[A090693(n+1)]-1`
-/

namespace A206400.P17792855284467146249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090693 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A206400.P17792855284467146249

/-! ## A206400.P15752362905135471559

`Δ[A059793(n)/2]-1`
-/

namespace A206400.P15752362905135471559
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059793 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A206400.P15752362905135471559

/-! ## A206400.P2977906575770471199

`floor(Δ[sqrt(A002496(n+1))])`
-/

namespace A206400.P2977906575770471199
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A002496 (n + 1) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f1 (n + 1) - f1 n⌋

end

end A206400.P2977906575770471199

/-! ## A206400.P12616207820499936923

`Δ[sqrt(A075408(n+1))]-1`
-/

namespace A206400.P12616207820499936923
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A075408 (n + 1) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A206400.P12616207820499936923

/-! ## A206400.P9178764036545178932

`A063196(Δ[A005574(n+1)])`
-/

namespace A206400.P9178764036545178932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005574 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063196 (f1 (n + 1) - f1 n).toNat

end

end A206400.P9178764036545178932

/-! ## A206400.P17561911589578324562

`A089593(n+2)-A005574(n+1)`
-/

namespace A206400.P17561911589578324562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089593 (n + 2) - A005574 (n + 1)

end

end A206400.P17561911589578324562

/-! ## A206400.P8145623037684543710

`A005574(n+2)-A090693(n+1)`
-/

namespace A206400.P8145623037684543710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005574 (n + 2) - A090693 (n + 1)

end

end A206400.P8145623037684543710

/-! ## A206400.P15389728886778438314

`A005574(n+2)-(A005574(n+1)+1)`
-/

namespace A206400.P15389728886778438314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005574 (n + 2) - (A005574 (n + 1) + 1)

end

end A206400.P15389728886778438314

/-! ## A206400.P17571130600901739149

`A090693(n+2)-(A090693(n+1)+1)`
-/

namespace A206400.P17571130600901739149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090693 (n + 2) - (A090693 (n + 1) + 1)

end

end A206400.P17571130600901739149

/-! ## A206400.P9678533286806482393

`A005574(n+2)-A020725(A005574(n+1))`
-/

namespace A206400.P9678533286806482393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005574 (n + 2) - A020725 (A005574 (n + 1)).toNat

end

end A206400.P9678533286806482393

/-! ## A206400.P5486961979519733245

`runs[A071868(n+1)]-1`
-/

namespace A206400.P5486961979519733245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071868 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℤ) - 1

end

end A206400.P5486961979519733245

/-! ## A206400.P14781482481355020682

`Δ[eq[1, A193330(n)]]-1`
-/

namespace A206400.P14781482481355020682
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193330 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1

end

end A206400.P14781482481355020682

/-! ## A206400.P2620367351541606134

`Δ[eq[1, A284376(n)]]-1`
-/

namespace A206400.P2620367351541606134
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284376 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1

end

end A206400.P2620367351541606134

/-! ## A206400.P8815129491462549112

`Δ[eq[2, A193432(n)]]-1`
-/

namespace A206400.P8815129491462549112
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193432 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1

end

end A206400.P8815129491462549112

/-!
# A206401: E.g.f. A(x) satisfies: exp(A(x)) = x + exp(3*A(x)^2/2), with A(0) = 0.

The programs for A206401, there is no canonical definition to state claims against.
-/

/-! ## A206401.P15699784184953367752

`A401170(A000522(n))-n`
-/

namespace A206401.P15699784184953367752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401170 (A000522 n).toNat - (n : ℤ)

end

end A206401.P15699784184953367752

/-!
# A206404: E.g.f. A(x) satisfies: exp(-A(x)) = exp(-A(x)^2) - x, with A(0) = 0.

The programs for A206404, there is no canonical definition to state claims against.
-/

/-! ## A206404.P13485122089075674395

`or(A034448(A140054(n+1)), A328720(n+1))`
-/

namespace A206404.P13485122089075674395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A034448 (A140054 (n + 1)).toNat) (A328720 (n + 1))

end

end A206404.P13485122089075674395

/-!
# A206405: E.g.f. A(x) satisfies: exp(A(x)) = x + 2*exp(A(x)^2) - exp(A(x)^3), with A(0) = 0.

The programs for A206405, there is no canonical definition to state claims against.
-/

/-! ## A206405.P4224953121450790572

`A186219(2*(2*(n+1))^(n-1))`
-/

namespace A206405.P4224953121450790572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186219 (SequenceMachineLib.roundAway (2 * (2 * (n + 1) : ℚ) ^ ((n : ℤ) - 1 : ℤ))).toNat

end

end A206405.P4224953121450790572

/-!
# A206406: Number of (n+1) X (n+1) 0..2 arrays with every 2 X 3 or 3 X 2 subblock having an equal number of clockwise and counterclockwise edge increases.

The programs for A206406, there is no canonical definition to state claims against.
-/

/-! ## A206406.P5097151099502875056

`A206414(∑[4*n]+1)`
-/

namespace A206406.P5097151099502875056
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206414 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A206406.P5097151099502875056

/-!
# A206407: Number of (n+1) X 2 0..2 arrays with every 2 X 3 or 3 X 2 subblock having an equal number of clockwise and counterclockwise edge increases.

The programs for A206407, the canonical program `A206407.P923986614122508784` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206407 has offset 1).

The definition of A206407 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 123 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A206407.P923986614122508784

`ogf((81-306x+27x^2+84x^3)/(1-9x+17x^2-x^3-4x^4))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206407

/-- `ogf((81-306x+27x^2+84x^3)/(1-9x+17x^2-x^3-4x^4))` -/
def P923986614122508784.Spec : Prop :=
  ∀ n, P923986614122508784.a n = A206407 (n + 1)

theorem P923986614122508784.correct : P923986614122508784.Spec := by
  intro n
  simp only [A206407, Nat.add_sub_cancel]

end A206407

/-! ## A206407.P2159561335418845788

`A206414(∑[n]+1)`
-/

namespace A206407.P2159561335418845788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206414 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A206407.P2159561335418845788

namespace A206407

/-- `A206414(∑[n]+1)` -/
def P2159561335418845788.Spec : Prop :=
  ∀ n, P2159561335418845788.a n = A206407 (n + 1)

end A206407

/-! ## A206407.P842468831435312229

`record[root(A206414(n+1), A004070(n))]`
-/

namespace A206407.P842468831435312229
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A206414 (n + 1) : ℝ) ^ (1 / (A004070 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206407.P842468831435312229

namespace A206407

/-- `record[root(A206414(n+1), A004070(n))]` -/
def P842468831435312229.Spec : Prop :=
  ∀ n, P842468831435312229.a n = (A206407 (n + 1) : ℝ)

end A206407

/-! ## A206407.P4001696523025029798

`record[root(A206414(n+1), A144404(n))]`
-/

namespace A206407.P4001696523025029798
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A206414 (n + 1) : ℝ) ^ (1 / (A144404 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206407.P4001696523025029798

namespace A206407

/-- `record[root(A206414(n+1), A144404(n))]` -/
def P4001696523025029798.Spec : Prop :=
  ∀ n, P4001696523025029798.a n = (A206407 (n + 1) : ℝ)

end A206407

/-! ## A206407.P14821345403445908941

`record[gcd(A002262(n), A206414(n+1))]`
-/

namespace A206407.P14821345403445908941
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A206414 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206407.P14821345403445908941

namespace A206407

/-- `record[gcd(A002262(n), A206414(n+1))]` -/
def P14821345403445908941.Spec : Prop :=
  ∀ n, (P14821345403445908941.a n : ℤ) = A206407 (n + 1)

end A206407

/-!
# A206408: Number of (n+1) X 3 0..2 arrays with every 2 X 3 or 3 X 2 subblock having an equal number of clockwise and counterclockwise edge increases.

The programs for A206408, there is no canonical definition to state claims against.
-/

/-! ## A206408.P5084400452280489995

`A206414(∑[n+1]+2)`
-/

namespace A206408.P5084400452280489995
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206414 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A206408.P5084400452280489995

/-! ## A206408.P12144312987271797159

`record[gcd(A002262(n), A206414(n+2))]`
-/

namespace A206408.P12144312987271797159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A206414 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206408.P12144312987271797159

/-! ## A206408.P7730963659656808451

`record[A206414(A347129(2^val(n+1, 2))+2)]`
-/

namespace A206408.P7730963659656808451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206414 (A347129 (2 ^ SequenceMachineLib.valuation (n + 1) 2) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206408.P7730963659656808451

/-!
# A206409: Number of (n+1) X 4 0..2 arrays with every 2 X 3 or 3 X 2 subblock having an equal number of clockwise and counterclockwise edge increases.

The programs for A206409, there is no canonical definition to state claims against.
-/

/-! ## A206409.P7421906582396685848

`A206414(∑[n+2]+4)`
-/

namespace A206409.P7421906582396685848
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206414 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A206409.P7421906582396685848

/-!
# A206410: Number of (n+1) X 5 0..2 arrays with every 2 X 3 or 3 X 2 subblock having an equal number of clockwise and counterclockwise edge increases.

The programs for A206410, there is no canonical definition to state claims against.
-/

/-! ## A206410.P15540888091571840487

`A206414(A374004(n+1))`
-/

namespace A206410.P15540888091571840487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206414 (A374004 (n + 1)).toNat

end

end A206410.P15540888091571840487

/-! ## A206410.P16684922226761977277

`A206414(A141214(n+1))`
-/

namespace A206410.P16684922226761977277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206414 (A141214 (n + 1)).toNat

end

end A206410.P16684922226761977277

/-!
# A206411: Number of (n+1) X 6 0..2 arrays with every 2 X 3 or 3 X 2 subblock having an equal number of clockwise and counterclockwise edge increases.

The programs for A206411, there is no canonical definition to state claims against.
-/

/-! ## A206411.P16274554653111258241

`A206414(A374005(n+1))`
-/

namespace A206411.P16274554653111258241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206414 (A374005 (n + 1)).toNat

end

end A206411.P16274554653111258241

/-!
# A206412: Number of (n+1) X 7 0..2 arrays with every 2 X 3 or 3 X 2 subblock having an equal number of clockwise and counterclockwise edge increases.

The programs for A206412, there is no canonical definition to state claims against.
-/

/-! ## A206412.P7413799632963127484

`A206414(A374007(n+1))`
-/

namespace A206412.P7413799632963127484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206414 (A374007 (n + 1)).toNat

end

end A206412.P7413799632963127484

/-!
# A206413: Number of (n+1) X 8 0..2 arrays with every 2 X 3 or 3 X 2 subblock having an equal number of clockwise and counterclockwise edge increases.

The programs for A206413, there is no canonical definition to state claims against.
-/

/-! ## A206413.P6757633099743115451

`A206414(eq[8, A131818(n+1)])`
-/

namespace A206413.P6757633099743115451
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206414 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A206413.P6757633099743115451

/-!
# A206415: Achromatic number of K_5 X K_n.

The programs for A206415, there is no canonical definition to state claims against.
-/

/-! ## A206415.P12789539702996775219

`A330780(4*A110833(n+1))`
-/

namespace A206415.P12789539702996775219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330780 (4 * A110833 (n + 1)).toNat

end

end A206415.P12789539702996775219

/-! ## A206415.P1101523339703819359

`lt[A124940(A124939(3*n+1)), A124983(n+1)]`
-/

namespace A206415.P1101523339703819359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124940 (A124939 (3 * n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124983 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A206415.P1101523339703819359

/-! ## A206415.P7760835179731016912

`lt[A124940(A124939(3*n+1)), A027757(3*(n+1))]`
-/

namespace A206415.P7760835179731016912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124940 (A124939 (3 * n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027757 (3 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A206415.P7760835179731016912

/-!
# A206417: (5*F(n)+3*L(n)-8)/2.

The programs for A206417, the canonical program `A206417.P2195007074502506346` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206417 has offset 1).

The definition of A206417 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206417.P12183075887933100853

`ogf((3x+x^2)/(1-2x+x^3))`
-/

namespace A206417.P12183075887933100853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 1] [1, -2, 0, 1] n

end

end A206417.P12183075887933100853

namespace A206417

/-- `ogf((3x+x^2)/(1-2x+x^3))` -/
def P12183075887933100853.Spec : Prop :=
  ∀ n, P12183075887933100853.a n = A206417 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12183075887933100853.correct : P12183075887933100853.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206417, Nat.add_sub_cancel, A206417.P12183075887933100853.a, A206417.P2195007074502506346.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A206417

/-! ## A206417.P2195007074502506346

`2*a(n-1)-a(n-3)` with `a(0)=0, a(1)=3, a(2)=7`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206417

/-- `2*a(n-1)-a(n-3)` -/
def P2195007074502506346.Spec : Prop :=
  ∀ n, P2195007074502506346.a n = A206417 (n + 1)

theorem P2195007074502506346.correct : P2195007074502506346.Spec := by
  intro n
  simp only [A206417, Nat.add_sub_cancel]

end A206417

/-! ## A206417.P5658088508360889196

`A000032(n+3)-4`
-/

namespace A206417.P5658088508360889196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 3) - 4

end

end A206417.P5658088508360889196

namespace A206417

/-- `A000032(n+3)-4` -/
def P5658088508360889196.Spec : Prop :=
  ∀ n, P5658088508360889196.a n = A206417 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5658088508360889196.correct : P5658088508360889196.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206417] [A206417.P5658088508360889196.a, A206417.P2195007074502506346.a] [A000032, A000032.P8352177345629330861.a]

end A206417

/-! ## A206417.P5732950962562792699

`A000045(n+1)+3*A000045(n+2)-4`
-/

namespace A206417.P5732950962562792699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + 3 * A000045 (n + 2) - 4

end

end A206417.P5732950962562792699

namespace A206417

/-- `A000045(n+1)+3*A000045(n+2)-4` -/
def P5732950962562792699.Spec : Prop :=
  ∀ n, P5732950962562792699.a n = A206417 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5732950962562792699.correct : P5732950962562792699.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206417] [A206417.P5732950962562792699.a, A206417.P2195007074502506346.a] [A000045, A000045.P11838749114346432762.a]

end A206417

/-! ## A206417.P10333178143995947381

`round(ϕ^(n+3))-4`
-/

namespace A206417.P10333178143995947381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.goldenRatio ^ (n + 3)) - 4

end

end A206417.P10333178143995947381

namespace A206417

/-- `round(ϕ^(n+3))-4` -/
def P10333178143995947381.Spec : Prop :=
  ∀ n, P10333178143995947381.a n = A206417 (n + 1)

end A206417

/-! ## A206417.P13545879285132446299

`floor(tan(5)+ϕ^(n+3))`
-/

namespace A206417.P13545879285132446299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.tan (5 : ℝ) + Real.goldenRatio ^ (n + 3)⌋

end

end A206417.P13545879285132446299

namespace A206417

/-- `floor(tan(5)+ϕ^(n+3))` -/
def P13545879285132446299.Spec : Prop :=
  ∀ n, P13545879285132446299.a n = A206417 (n + 1)

end A206417

/-! ## A206417.P3626478418950265987

`floor(ϕ^(n+3)-sinh(2))`
-/

namespace A206417.P3626478418950265987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio ^ (n + 3) - Real.sinh (2 : ℝ)⌋

end

end A206417.P3626478418950265987

namespace A206417

/-- `floor(ϕ^(n+3)-sinh(2))` -/
def P3626478418950265987.Spec : Prop :=
  ∀ n, P3626478418950265987.a n = A206417 (n + 1)

end A206417

/-! ## A206417.P17860966479750996718

`floor(cot(6)+ϕ^(n+3))`
-/

namespace A206417.P17860966479750996718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cot (6 : ℝ) + Real.goldenRatio ^ (n + 3)⌋

end

end A206417.P17860966479750996718

namespace A206417

/-- `floor(cot(6)+ϕ^(n+3))` -/
def P17860966479750996718.Spec : Prop :=
  ∀ n, P17860966479750996718.a n = A206417 (n + 1)

end A206417

/-! ## A206417.P1522949212182773890

`floor(ϕ*a(n-1))+3` with `a(0)=0`
-/

namespace A206417.P1522949212182773890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊Real.goldenRatio * (a (n - 1) : ℝ)⌋ + 3

end

end A206417.P1522949212182773890

namespace A206417

/-- `floor(ϕ*a(n-1))+3` -/
def P1522949212182773890.Spec : Prop :=
  ∀ n, P1522949212182773890.a n = A206417 (n + 1)

end A206417

/-! ## A206417.P5429031775954548635

`round(ϕ*(a(n-1)+ϕ))` with `a(0)=0`
-/

namespace A206417.P5429031775954548635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  SequenceMachineLib.roundAway (Real.goldenRatio * ((a (n - 1) : ℝ) + Real.goldenRatio))

end

end A206417.P5429031775954548635

namespace A206417

/-- `round(ϕ*(a(n-1)+ϕ))` -/
def P5429031775954548635.Spec : Prop :=
  ∀ n, P5429031775954548635.a n = A206417 (n + 1)

end A206417

/-! ## A206417.P10966288171902591361

`ceil(ϕ*a(n-1))+2` with `a(0)=0, a(1)=3`
-/

namespace A206417.P10966288171902591361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n a =>
  ⌈Real.goldenRatio * (a (n - 1) : ℝ)⌉ + 2

end

end A206417.P10966288171902591361

namespace A206417

/-- `ceil(ϕ*a(n-1))+2` -/
def P10966288171902591361.Spec : Prop :=
  ∀ n, P10966288171902591361.a n = A206417 (n + 1)

end A206417

/-! ## A206417.P12598851569701117320

`a(n-1)+a(n-2)+4` with `a(0)=0, a(1)=3`
-/

namespace A206417.P12598851569701117320
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 3] fun n a =>
  a (n - 1) + a (n - 2) + 4

end

end A206417.P12598851569701117320

namespace A206417

/-- `a(n-1)+a(n-2)+4` -/
def P12598851569701117320.Spec : Prop :=
  ∀ n, (P12598851569701117320.a n : ℤ) = A206417 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12598851569701117320.correct : P12598851569701117320.Spec := by
  sequence_tactic Tactics.keepers_merged [A206417] [A206417.P12598851569701117320.a, A206417.P2195007074502506346.a] []

end A206417

/-! ## A206417.P12336798900025638708

`a(n-1)-(a(n-3)-a(n-1))` with `a(0)=0, a(1)=3, a(2)=7`
-/

namespace A206417.P12336798900025638708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 7] fun n a =>
  a (n - 1) - (a (n - 3) - a (n - 1))

end

end A206417.P12336798900025638708

namespace A206417

/-- `a(n-1)-(a(n-3)-a(n-1))` -/
def P12336798900025638708.Spec : Prop :=
  ∀ n, P12336798900025638708.a n = A206417 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P12336798900025638708.correct : P12336798900025638708.Spec := by
  intro n
  simp only [A206417, Nat.add_sub_cancel, A206417.P12336798900025638708.a, A206417.P2195007074502506346.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A206417

/-! ## A206417.P15344208930384668937

`abs(A244213(n+3))`
-/

namespace A206417.P15344208930384668937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A244213 (n + 3)|

end

end A206417.P15344208930384668937

namespace A206417

/-- `abs(A244213(n+3))` -/
def P15344208930384668937.Spec : Prop :=
  ∀ n, P15344208930384668937.a n = A206417 (n + 1)

end A206417

/-! ## A206417.P17358570613957685267

`record[A000032(abs(3-n))-4]`
-/

namespace A206417.P17358570613957685267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 |3 - (n : ℤ)|.toNat - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206417.P17358570613957685267

namespace A206417

/-- `record[A000032(abs(3-n))-4]` -/
def P17358570613957685267.Spec : Prop :=
  ∀ n, P17358570613957685267.a n = A206417 (n + 1)

end A206417

/-! ## A206417.P12166244604105021085

`floor(∑[(ϕ+2)*A000045(n)])`
-/

namespace A206417.P12166244604105021085
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Real.goldenRatio + 2) * (A000045 n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A206417.P12166244604105021085

namespace A206417

/-- `floor(∑[(ϕ+2)*A000045(n)])` -/
def P12166244604105021085.Spec : Prop :=
  ∀ n, P12166244604105021085.a n = A206417 (n + 1)

end A206417

/-! ## A206417.P16143697392406084959

`abs(4-A000032(2*n-(n-3)))`
-/

namespace A206417.P16143697392406084959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |4 - A000032 ((2 * n : ℤ) - ((n : ℤ) - 3)).toNat|

end

end A206417.P16143697392406084959

namespace A206417

/-- `abs(4-A000032(2*n-(n-3)))` -/
def P16143697392406084959.Spec : Prop :=
  ∀ n, P16143697392406084959.a n = A206417 (n + 1)

end A206417

/-! ## A206417.P1500315625628334882

`floor((ϕ+2)*(A000045(n+2)-1))`
-/

namespace A206417.P1500315625628334882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Real.goldenRatio + 2) * (A000045 (n + 2) - 1 : ℝ)⌋

end

end A206417.P1500315625628334882

namespace A206417

/-- `floor((ϕ+2)*(A000045(n+2)-1))` -/
def P1500315625628334882.Spec : Prop :=
  ∀ n, P1500315625628334882.a n = A206417 (n + 1)

end A206417

/-! ## A206417.P3493504872247015079

`∑[A288219(n)-A000032(n)]`
-/

namespace A206417.P3493504872247015079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288219 n - A000032 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206417.P3493504872247015079

namespace A206417

/-- `∑[A288219(n)-A000032(n)]` -/
def P3493504872247015079.Spec : Prop :=
  ∀ n, P3493504872247015079.a n = A206417 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3493504872247015079.correct : P3493504872247015079.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206417] [A206417.P3493504872247015079.f1, A206417.P3493504872247015079.a, A206417.P2195007074502506346.a] [A000032, A000032.P8352177345629330861.a, A288219, A288219.P15521803199415828258.a]

end A206417

/-! ## A206417.P10469177726393110947

`∑[A000204(n+1)%A000285(n)]`
-/

namespace A206417.P10469177726393110947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000204 (n + 1)) (A000285 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206417.P10469177726393110947

namespace A206417

/-- `∑[A000204(n+1)%A000285(n)]` -/
def P10469177726393110947.Spec : Prop :=
  ∀ n, P10469177726393110947.a n = A206417 (n + 1)

end A206417

/-!
# A206418: a(n) is the least integer k > 1 such that 1 + k^(5^n) + k^(2*5^n) + k^(3*5^n) + k^(4*5^n) is prime.

The programs for A206418, there is no canonical definition to state claims against.
-/

/-! ## A206418.P16195804591541295016

`A085398(5^(n+1))`
-/

namespace A206418.P16195804591541295016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085398 (5 ^ (n + 1))

end

end A206418.P16195804591541295016

/-!
# A206419: Fibonacci sequence beginning 11, 7.

The programs for A206419, the canonical program `A206419.P7480489538668303579` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206419 has offset 1).

The definition of A206419 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A206419.anchor : A206419 1 = 11 ∧ A206419 2 = 7 ∧ ∀ n, 1 ≤ n → A206419 (n + 2) = A206419 (n + 1) + A206419 n` in `Proof.A206.A206419`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A206419.P10922585871463550514

`ogf((11-4x)/(1-x-x^2))`
-/

namespace A206419.P10922585871463550514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [11, -4] [1, -1, -1] n

end

end A206419.P10922585871463550514

namespace A206419

/-- `ogf((11-4x)/(1-x-x^2))` -/
def P10922585871463550514.Spec : Prop :=
  ∀ n, P10922585871463550514.a n = A206419 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10922585871463550514.correct : P10922585871463550514.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206419, Nat.add_sub_cancel, A206419.P10922585871463550514.a, A206419.P7480489538668303579.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A206419

/-! ## A206419.P7480489538668303579

`a(n-1)+a(n-2)` with `a(0)=11, a(1)=7`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206419

/-- `a(n-1)+a(n-2)` -/
def P7480489538668303579.Spec : Prop :=
  ∀ n, (P7480489538668303579.a n : ℤ) = A206419 (n + 1)

theorem P7480489538668303579.correct : P7480489538668303579.Spec := by
  intro n
  simp only [A206419, Nat.add_sub_cancel]

end A206419

/-! ## A206419.P16511427823966671447

`11*A000045(n+1)-4*A000045(n)`
-/

namespace A206419.P16511427823966671447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * A000045 (n + 1) - 4 * A000045 n

end

end A206419.P16511427823966671447

namespace A206419

/-- `11*A000045(n+1)-4*A000045(n)` -/
def P16511427823966671447.Spec : Prop :=
  ∀ n, P16511427823966671447.a n = A206419 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16511427823966671447.correct : P16511427823966671447.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206419] [A206419.P16511427823966671447.a, A206419.P7480489538668303579.a] [A000045, A000045.P11838749114346432762.a]

end A206419

/-! ## A206419.P7332767340397228387

`a(n-1)-floor(-a(n-2))` with `a(0)=11, a(1)=7`

`floor` is left out, it is the identity on integers.
-/

namespace A206419.P7332767340397228387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [11, 7] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A206419.P7332767340397228387

namespace A206419

/-- `a(n-1)-floor(-a(n-2))` -/
def P7332767340397228387.Spec : Prop :=
  ∀ n, P7332767340397228387.a n = A206419 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7332767340397228387.correct : P7332767340397228387.Spec := by
  sequence_tactic Tactics.keepers_merged [A206419] [A206419.P7332767340397228387.a, A206419.P7480489538668303579.a] []

end A206419

/-! ## A206419.P2097494048749172697

`a(n-1)-ceil(-a(n-2))` with `a(0)=11, a(1)=7`

`ceil` is left out, it is the identity on integers.
-/

namespace A206419.P2097494048749172697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [11, 7] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A206419.P2097494048749172697

namespace A206419

/-- `a(n-1)-ceil(-a(n-2))` -/
def P2097494048749172697.Spec : Prop :=
  ∀ n, P2097494048749172697.a n = A206419 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2097494048749172697.correct : P2097494048749172697.Spec := by
  sequence_tactic Tactics.keepers_merged [A206419] [A206419.P2097494048749172697.a, A206419.P7480489538668303579.a] []

end A206419

/-! ## A206419.P10354175052397286544

`a(n-1)-round(-a(n-2))` with `a(0)=11, a(1)=7`

`round` is left out, it is the identity on integers.
-/

namespace A206419.P10354175052397286544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [11, 7] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A206419.P10354175052397286544

namespace A206419

/-- `a(n-1)-round(-a(n-2))` -/
def P10354175052397286544.Spec : Prop :=
  ∀ n, P10354175052397286544.a n = A206419 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10354175052397286544.correct : P10354175052397286544.Spec := by
  sequence_tactic Tactics.keepers_merged [A206419] [A206419.P10354175052397286544.a, A206419.P7480489538668303579.a] []

end A206419

/-! ## A206419.P12110103096000459275

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=15, a(1)=4`
-/

namespace A206419.P12110103096000459275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [15, 4] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A206419.P12110103096000459275

namespace A206419

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P12110103096000459275.Spec : Prop :=
  ∀ n, P12110103096000459275.a n = A206419 (n + 1)

end A206419

/-! ## A206419.P11790815491958851078

`a(n-1)-(char[1]-a(n-2))` with `a(0)=11, a(1)=7`
-/

namespace A206419.P11790815491958851078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [11, 7] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A206419.P11790815491958851078

namespace A206419

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P11790815491958851078.Spec : Prop :=
  ∀ n, P11790815491958851078.a n = A206419 (n + 1)

end A206419

/-! ## A206419.P17378922423029963752

`A190995(n)+A118658(n)`
-/

namespace A206419.P17378922423029963752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190995 n + A118658 n

end

end A206419.P17378922423029963752

namespace A206419

/-- `A190995(n)+A118658(n)` -/
def P17378922423029963752.Spec : Prop :=
  ∀ n, P17378922423029963752.a n = A206419 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17378922423029963752.correct : P17378922423029963752.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206419] [A206419.P17378922423029963752.a, A206419.P7480489538668303579.a] [A118658, A118658.P8652943087803871292.a, A190995, A190995.P18057764635252338058.a]

end A206419

/-! ## A206419.P15123024233997543199

`A212804(n)+A190996(n)`
-/

namespace A206419.P15123024233997543199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n + A190996 n

end

end A206419.P15123024233997543199

namespace A206419

/-- `A212804(n)+A190996(n)` -/
def P15123024233997543199.Spec : Prop :=
  ∀ n, P15123024233997543199.a n = A206419 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15123024233997543199.correct : P15123024233997543199.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206419] [A206419.P15123024233997543199.a, A206419.P7480489538668303579.a] [A190996, A190996.P13109645690583072028.a, A212804, A212804.P11720252403142705008.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A206419

/-! ## A206419.P10853584574942856420

`A020712(n)+Δ[A187892(n)]`
-/

namespace A206419.P10853584574942856420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187892 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020712 n + (f1 (n + 1) - f1 n)

end

end A206419.P10853584574942856420

namespace A206419

/-- `A020712(n)+Δ[A187892(n)]` -/
def P10853584574942856420.Spec : Prop :=
  ∀ n, P10853584574942856420.a n = A206419 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10853584574942856420.correct : P10853584574942856420.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206419] [A206419.P10853584574942856420.f1, A206419.P10853584574942856420.a, A206419.P7480489538668303579.a] [A020712, A020712.P17792486667251270204.a, A187892, A187892.P2790419022995706593.a]

end A206419

/-! ## A206419.P6288875625311958392

`A156279(n)+A022086(n+1)`
-/

namespace A206419.P6288875625311958392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156279 n + A022086 (n + 1)

end

end A206419.P6288875625311958392

namespace A206419

/-- `A156279(n)+A022086(n+1)` -/
def P6288875625311958392.Spec : Prop :=
  ∀ n, P6288875625311958392.a n = A206419 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6288875625311958392.correct : P6288875625311958392.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206419] [A206419.P6288875625311958392.a, A206419.P7480489538668303579.a] [A022086, A022086.P12032342305681498850.a, A156279, A156279.P9077705383115846954.a, A187893, A187893.P11336405958645449488.a]

end A206419

/-! ## A206419.P10894302677797693493

`A022101(n+1)-A022088(n)`
-/

namespace A206419.P10894302677797693493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022101 (n + 1) - A022088 n

end

end A206419.P10894302677797693493

namespace A206419

/-- `A022101(n+1)-A022088(n)` -/
def P10894302677797693493.Spec : Prop :=
  ∀ n, P10894302677797693493.a n = A206419 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10894302677797693493.correct : P10894302677797693493.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206419] [A206419.P10894302677797693493.a, A206419.P7480489538668303579.a] [A022088, A022088.P13238787405379109622.a, A022101, A022101.P15823990390624724794.a, A000045, A000045.P11838749114346432762.a]

end A206419

/-! ## A206419.P14476303845096240072

`A022345(n+1)-A022087(n)`
-/

namespace A206419.P14476303845096240072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022345 (n + 1) - A022087 n

end

end A206419.P14476303845096240072

namespace A206419

/-- `A022345(n+1)-A022087(n)` -/
def P14476303845096240072.Spec : Prop :=
  ∀ n, P14476303845096240072.a n = A206419 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14476303845096240072.correct : P14476303845096240072.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206419] [A206419.P14476303845096240072.a, A206419.P7480489538668303579.a] [A022087, A022087.P15759272974687768527.a, A022345, A022345.P11331629753888677578.a, A000045, A000045.P11838749114346432762.a]

end A206419

/-! ## A206419.P6476751300755188765

`A022346(n+1)-A022095(n)`
-/

namespace A206419.P6476751300755188765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022346 (n + 1) - A022095 n

end

end A206419.P6476751300755188765

namespace A206419

/-- `A022346(n+1)-A022095(n)` -/
def P6476751300755188765.Spec : Prop :=
  ∀ n, P6476751300755188765.a n = A206419 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6476751300755188765.correct : P6476751300755188765.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206419] [A206419.P6476751300755188765.a, A206419.P7480489538668303579.a] [A022095, A022095.P17672997871501638119.a, A022346, A022346.P3506680417996539901.a, A000045, A000045.P11838749114346432762.a]

end A206419

/-! ## A206419.P8043983586961380505

`A206420(n+1)-A000045(n)`
-/

namespace A206419.P8043983586961380505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206420 (n + 1) - A000045 n

end

end A206419.P8043983586961380505

namespace A206419

/-- `A206420(n+1)-A000045(n)` -/
def P8043983586961380505.Spec : Prop :=
  ∀ n, P8043983586961380505.a n = A206419 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8043983586961380505.correct : P8043983586961380505.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206419] [A206419.P8043983586961380505.a, A206419.P7480489538668303579.a] [A000045, A000045.P11838749114346432762.a, A206420, A206420.P3550530061030299848.a]

end A206419

/-! ## A206419.P5986097175892590434

`A206610(n+1)-A000032(n)`
-/

namespace A206419.P5986097175892590434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206610 (n + 1) - A000032 n

end

end A206419.P5986097175892590434

namespace A206419

/-- `A206610(n+1)-A000032(n)` -/
def P5986097175892590434.Spec : Prop :=
  ∀ n, P5986097175892590434.a n = A206419 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5986097175892590434.correct : P5986097175892590434.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206419] [A206419.P5986097175892590434.a, A206419.P7480489538668303579.a] [A000032, A000032.P8352177345629330861.a, A206610, A206610.P16858076307894253414.a]

end A206419

/-! ## A206419.P1150394688682069475

`A206641(n+1)-A013655(n)`
-/

namespace A206419.P1150394688682069475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206641 (n + 1) - A013655 n

end

end A206419.P1150394688682069475

namespace A206419

/-- `A206641(n+1)-A013655(n)` -/
def P1150394688682069475.Spec : Prop :=
  ∀ n, P1150394688682069475.a n = A206419 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1150394688682069475.correct : P1150394688682069475.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206419] [A206419.P1150394688682069475.a, A206419.P7480489538668303579.a] [A013655, A013655.P8111097168935384148.a, A206641, A206641.P14558521030104861216.a]

end A206419

/-! ## A206419.P15721768206467795133

`A206608(n+1)-A020695(n)`
-/

namespace A206419.P15721768206467795133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206608 (n + 1) - A020695 n

end

end A206419.P15721768206467795133

namespace A206419

/-- `A206608(n+1)-A020695(n)` -/
def P15721768206467795133.Spec : Prop :=
  ∀ n, P15721768206467795133.a n = A206419 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15721768206467795133.correct : P15721768206467795133.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206419] [A206419.P15721768206467795133.a, A206419.P7480489538668303579.a] [A020695, A020695.P5292720263086745780.a, A206608, A206608.P17965867753104673435.a]

end A206419

/-! ## A206419.P15637279887270467278

`A280154(n)+A000045(n+2)`
-/

namespace A206419.P15637279887270467278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280154 n + A000045 (n + 2)

end

end A206419.P15637279887270467278

namespace A206419

/-- `A280154(n)+A000045(n+2)` -/
def P15637279887270467278.Spec : Prop :=
  ∀ n, P15637279887270467278.a n = A206419 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15637279887270467278.correct : P15637279887270467278.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206419] [A206419.P15637279887270467278.a, A206419.P7480489538668303579.a] [A000045, A000045.P11838749114346432762.a, A280154, A280154.P2275525319764460113.a, A000032, A000032.P8352177345629330861.a]

end A206419

/-!
# A206420: Fibonacci sequence beginning 11, 8.

The programs for A206420, the canonical program `A206420.P3550530061030299848` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206420 has offset 1).

The definition of A206420 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A206420.anchor : A206420 1 = 11 ∧ A206420 2 = 8 ∧ ∀ n, 1 ≤ n → A206420 (n + 2) = A206420 (n + 1) + A206420 n` in `Proof.A206.A206420`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A206420.P979169460318548513

`ogf((11-3x)/(1-x-x^2))`
-/

namespace A206420.P979169460318548513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [11, -3] [1, -1, -1] n

end

end A206420.P979169460318548513

namespace A206420

/-- `ogf((11-3x)/(1-x-x^2))` -/
def P979169460318548513.Spec : Prop :=
  ∀ n, P979169460318548513.a n = A206420 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P979169460318548513.correct : P979169460318548513.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206420, Nat.add_sub_cancel, A206420.P979169460318548513.a, A206420.P3550530061030299848.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A206420

/-! ## A206420.P3550530061030299848

`a(n-1)+a(n-2)` with `a(0)=11, a(1)=8`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206420

/-- `a(n-1)+a(n-2)` -/
def P3550530061030299848.Spec : Prop :=
  ∀ n, (P3550530061030299848.a n : ℤ) = A206420 (n + 1)

theorem P3550530061030299848.correct : P3550530061030299848.Spec := by
  intro n
  simp only [A206420, Nat.add_sub_cancel]

end A206420

/-! ## A206420.P15742223565825968386

`11*A000045(n+1)-3*A000045(n)`
-/

namespace A206420.P15742223565825968386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * A000045 (n + 1) - 3 * A000045 n

end

end A206420.P15742223565825968386

namespace A206420

/-- `11*A000045(n+1)-3*A000045(n)` -/
def P15742223565825968386.Spec : Prop :=
  ∀ n, P15742223565825968386.a n = A206420 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15742223565825968386.correct : P15742223565825968386.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206420] [A206420.P15742223565825968386.a, A206420.P3550530061030299848.a] [A000045, A000045.P11838749114346432762.a]

end A206420

/-! ## A206420.P2213818790895458170

`a(n-1)-floor(-a(n-2))` with `a(0)=11, a(1)=8`

`floor` is left out, it is the identity on integers.
-/

namespace A206420.P2213818790895458170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [11, 8] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A206420.P2213818790895458170

namespace A206420

/-- `a(n-1)-floor(-a(n-2))` -/
def P2213818790895458170.Spec : Prop :=
  ∀ n, P2213818790895458170.a n = A206420 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2213818790895458170.correct : P2213818790895458170.Spec := by
  sequence_tactic Tactics.keepers_merged [A206420] [A206420.P2213818790895458170.a, A206420.P3550530061030299848.a] []

end A206420

/-! ## A206420.P12193111565000967668

`a(n-1)-ceil(-a(n-2))` with `a(0)=11, a(1)=8`

`ceil` is left out, it is the identity on integers.
-/

namespace A206420.P12193111565000967668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [11, 8] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A206420.P12193111565000967668

namespace A206420

/-- `a(n-1)-ceil(-a(n-2))` -/
def P12193111565000967668.Spec : Prop :=
  ∀ n, P12193111565000967668.a n = A206420 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12193111565000967668.correct : P12193111565000967668.Spec := by
  sequence_tactic Tactics.keepers_merged [A206420] [A206420.P12193111565000967668.a, A206420.P3550530061030299848.a] []

end A206420

/-! ## A206420.P16586228701898948922

`a(n-1)-(char[1]-a(n-2))` with `a(0)=11, a(1)=8`
-/

namespace A206420.P16586228701898948922
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [11, 8] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A206420.P16586228701898948922

namespace A206420

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P16586228701898948922.Spec : Prop :=
  ∀ n, P16586228701898948922.a n = A206420 (n + 1)

end A206420

/-! ## A206420.P15341263776757180928

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=11, a(1)=8`

`floor` is left out, it is the identity on integers.
-/

namespace A206420.P15341263776757180928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [11, 8] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A206420.P15341263776757180928

namespace A206420

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P15341263776757180928.Spec : Prop :=
  ∀ n, P15341263776757180928.a n = A206420 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15341263776757180928.correct : P15341263776757180928.Spec := by
  sequence_tactic Tactics.keepers_merged [A206420] [A206420.P15341263776757180928.a, A206420.P3550530061030299848.a] []

end A206420

/-! ## A206420.P5383246794901973039

`A190995(n)+A000032(n)`
-/

namespace A206420.P5383246794901973039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190995 n + A000032 n

end

end A206420.P5383246794901973039

namespace A206420

/-- `A190995(n)+A000032(n)` -/
def P5383246794901973039.Spec : Prop :=
  ∀ n, P5383246794901973039.a n = A206420 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5383246794901973039.correct : P5383246794901973039.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206420] [A206420.P5383246794901973039.a, A206420.P3550530061030299848.a] [A000032, A000032.P8352177345629330861.a, A190995, A190995.P18057764635252338058.a]

end A206420

/-! ## A206420.P15464177365679178195

`A184959(n)+A152163(n)`
-/

namespace A206420.P15464177365679178195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184959 n + A152163 n

end

end A206420.P15464177365679178195

namespace A206420

/-- `A184959(n)+A152163(n)` -/
def P15464177365679178195.Spec : Prop :=
  ∀ n, P15464177365679178195.a n = A206420 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15464177365679178195.correct : P15464177365679178195.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206420] [A206420.P15464177365679178195.a, A206420.P3550530061030299848.a] [A152163, A152163.P15912959983015136417.a, A184959, A184959.P7984108584746166401.a]

end A206420

/-! ## A206420.P2511868371336102293

`A190996(n)+A000045(n+1)`
-/

namespace A206420.P2511868371336102293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190996 n + A000045 (n + 1)

end

end A206420.P2511868371336102293

namespace A206420

/-- `A190996(n)+A000045(n+1)` -/
def P2511868371336102293.Spec : Prop :=
  ∀ n, P2511868371336102293.a n = A206420 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2511868371336102293.correct : P2511868371336102293.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206420] [A206420.P2511868371336102293.a, A206420.P3550530061030299848.a] [A000045, A000045.P11838749114346432762.a, A190996, A190996.P13109645690583072028.a, A000032, A000032.P8352177345629330861.a]

end A206420

/-! ## A206420.P16393775878638610911

`A206419(n+1)+A000045(n)`
-/

namespace A206420.P16393775878638610911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206419 (n + 1) + A000045 n

end

end A206420.P16393775878638610911

namespace A206420

/-- `A206419(n+1)+A000045(n)` -/
def P16393775878638610911.Spec : Prop :=
  ∀ n, P16393775878638610911.a n = A206420 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16393775878638610911.correct : P16393775878638610911.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206420] [A206420.P16393775878638610911.a, A206420.P3550530061030299848.a] [A000045, A000045.P11838749114346432762.a, A206419, A206419.P7480489538668303579.a]

end A206420

/-! ## A206420.P16986708221704020633

`A280154(n)+A000032(n+1)`
-/

namespace A206420.P16986708221704020633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280154 n + A000032 (n + 1)

end

end A206420.P16986708221704020633

namespace A206420

/-- `A280154(n)+A000032(n+1)` -/
def P16986708221704020633.Spec : Prop :=
  ∀ n, P16986708221704020633.a n = A206420 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16986708221704020633.correct : P16986708221704020633.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206420] [A206420.P16986708221704020633.a, A206420.P3550530061030299848.a] [A000032, A000032.P8352177345629330861.a, A280154, A280154.P2275525319764460113.a]

end A206420

/-! ## A206420.P12121767599335687809

`A280154(n)+A000204(n+1)`
-/

namespace A206420.P12121767599335687809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280154 n + A000204 (n + 1)

end

end A206420.P12121767599335687809

namespace A206420

/-- `A280154(n)+A000204(n+1)` -/
def P12121767599335687809.Spec : Prop :=
  ∀ n, P12121767599335687809.a n = A206420 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12121767599335687809.correct : P12121767599335687809.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206420] [A206420.P12121767599335687809.a, A206420.P3550530061030299848.a] [A000204, A000204.P16665566879852712575.a, A280154, A280154.P2275525319764460113.a, A000032, A000032.P8352177345629330861.a]

end A206420

/-! ## A206420.P2101504356668459884

`A022346(n+1)-A000285(n)`
-/

namespace A206420.P2101504356668459884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022346 (n + 1) - A000285 n

end

end A206420.P2101504356668459884

namespace A206420

/-- `A022346(n+1)-A000285(n)` -/
def P2101504356668459884.Spec : Prop :=
  ∀ n, P2101504356668459884.a n = A206420 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2101504356668459884.correct : P2101504356668459884.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206420] [A206420.P2101504356668459884.a, A206420.P3550530061030299848.a] [A000285, A000285.P4375140302630972773.a, A022346, A022346.P3506680417996539901.a, A000045, A000045.P11838749114346432762.a]

end A206420

/-! ## A206420.P6710027168990337913

`A022101(n+1)-A022087(n)`
-/

namespace A206420.P6710027168990337913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022101 (n + 1) - A022087 n

end

end A206420.P6710027168990337913

namespace A206420

/-- `A022101(n+1)-A022087(n)` -/
def P6710027168990337913.Spec : Prop :=
  ∀ n, P6710027168990337913.a n = A206420 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6710027168990337913.correct : P6710027168990337913.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206420] [A206420.P6710027168990337913.a, A206420.P3550530061030299848.a] [A022087, A022087.P15759272974687768527.a, A022101, A022101.P15823990390624724794.a, A000045, A000045.P11838749114346432762.a]

end A206420

/-! ## A206420.P5170036486767918358

`A022345(n+1)-A022086(n)`
-/

namespace A206420.P5170036486767918358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022345 (n + 1) - A022086 n

end

end A206420.P5170036486767918358

namespace A206420

/-- `A022345(n+1)-A022086(n)` -/
def P5170036486767918358.Spec : Prop :=
  ∀ n, P5170036486767918358.a n = A206420 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5170036486767918358.correct : P5170036486767918358.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206420] [A206420.P5170036486767918358.a, A206420.P3550530061030299848.a] [A022086, A022086.P12032342305681498850.a, A022345, A022345.P11331629753888677578.a, A000045, A000045.P11838749114346432762.a, A187893, A187893.P11336405958645449488.a]

end A206420

/-! ## A206420.P17015623403824453964

`A156279(n)+A000032(n+2)`
-/

namespace A206420.P17015623403824453964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156279 n + A000032 (n + 2)

end

end A206420.P17015623403824453964

namespace A206420

/-- `A156279(n)+A000032(n+2)` -/
def P17015623403824453964.Spec : Prop :=
  ∀ n, P17015623403824453964.a n = A206420 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17015623403824453964.correct : P17015623403824453964.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206420] [A206420.P17015623403824453964.a, A206420.P3550530061030299848.a] [A000032, A000032.P8352177345629330861.a, A156279, A156279.P9077705383115846954.a]

end A206420

/-! ## A206420.P15416857345386830652

`A156279(n)+A000204(n+2)`
-/

namespace A206420.P15416857345386830652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156279 n + A000204 (n + 2)

end

end A206420.P15416857345386830652

namespace A206420

/-- `A156279(n)+A000204(n+2)` -/
def P15416857345386830652.Spec : Prop :=
  ∀ n, P15416857345386830652.a n = A206420 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15416857345386830652.correct : P15416857345386830652.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206420] [A206420.P15416857345386830652.a, A206420.P3550530061030299848.a] [A000204, A000204.P16665566879852712575.a, A156279, A156279.P9077705383115846954.a]

end A206420

/-! ## A206420.P15670386778183983221

`A206422(n+1)-A000045(n)`
-/

namespace A206420.P15670386778183983221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206422 (n + 1) - A000045 n

end

end A206420.P15670386778183983221

namespace A206420

/-- `A206422(n+1)-A000045(n)` -/
def P15670386778183983221.Spec : Prop :=
  ∀ n, P15670386778183983221.a n = A206420 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15670386778183983221.correct : P15670386778183983221.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206420] [A206420.P15670386778183983221.a, A206420.P3550530061030299848.a] [A000045, A000045.P11838749114346432762.a, A206422, A206422.P17763430790334703902.a]

end A206420

/-! ## A206420.P10723694773123003926

`A206609(n+1)-A000032(n)`
-/

namespace A206420.P10723694773123003926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206609 (n + 1) - A000032 n

end

end A206420.P10723694773123003926

namespace A206420

/-- `A206609(n+1)-A000032(n)` -/
def P10723694773123003926.Spec : Prop :=
  ∀ n, P10723694773123003926.a n = A206420 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10723694773123003926.correct : P10723694773123003926.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206420] [A206420.P10723694773123003926.a, A206420.P3550530061030299848.a] [A000032, A000032.P8352177345629330861.a, A206609, A206609.P9568327497703040843.a]

end A206420

/-!
# A206421: Corresponding values of sigma(m) of numbers in A206036.

The programs for A206421, the canonical program `A206421.P15901470685015747675` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206421 has offset 1).

The definition of A206421 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A206036, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A206421.P15901470685015747675

`A000203(A206036(n+1))`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A206421

/-- `A000203(A206036(n+1))` -/
def P15901470685015747675.Spec : Prop :=
  ∀ n, P15901470685015747675.a n = A206421 (n + 1)

theorem P15901470685015747675.correct : P15901470685015747675.Spec := by
  intro n
  simp only [A206421, Nat.add_sub_cancel]

end A206421

/-! ## A206421.P3882133138796897351

`∑{d}[A206036(1+n), #]`
-/

namespace A206421.P3882133138796897351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206036 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A206421.P3882133138796897351

namespace A206421

/-- `∑{d}[A206036(1+n), #]` -/
def P3882133138796897351.Spec : Prop :=
  ∀ n, (P3882133138796897351.a n : ℤ) = A206421 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3882133138796897351.correct : P3882133138796897351.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206421] [A206421.P3882133138796897351.f1, A206421.P3882133138796897351.a, A206421.P15901470685015747675.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A206036, A206036.P10851375619231835458.f1, A206036.P10851375619231835458.f2, A206036.P10851375619231835458.a, A070242, A070242.P12885930861024029533.a, A054973, A054973.P11460821789159201527.f1, A054973.P11460821789159201527.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A074754, A074754.P14534040090181209810.f1, A074754.P14534040090181209810.a]

end A206421

/-! ## A206421.P8911583638975463993

`∑{d}[lt[1, A070242(n+1)]+1, #]`
-/

namespace A206421.P8911583638975463993
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070242 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A206421.P8911583638975463993

namespace A206421

/-- `∑{d}[lt[1, A070242(n+1)]+1, #]` -/
def P8911583638975463993.Spec : Prop :=
  ∀ n, (P8911583638975463993.a n : ℤ) = A206421 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8911583638975463993.correct : P8911583638975463993.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206421] [A206421.P8911583638975463993.f2, A206421.P8911583638975463993.f3, A206421.P8911583638975463993.f1, A206421.P8911583638975463993.a, A206421.P15901470685015747675.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A070242, A070242.P12885930861024029533.a, A206036, A206036.P10851375619231835458.f1, A206036.P10851375619231835458.f2, A206036.P10851375619231835458.a, A054973, A054973.P11460821789159201527.f1, A054973.P11460821789159201527.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A074754, A074754.P14534040090181209810.f1, A074754.P14534040090181209810.a]

end A206421

/-! ## A206421.P93361504866901829

`∑{d}[lt[A241479(n+2), n]+2, #]`
-/

namespace A206421.P93361504866901829
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241479 (n + 2)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A206421.P93361504866901829

namespace A206421

/-- `∑{d}[lt[A241479(n+2), n]+2, #]` -/
def P93361504866901829.Spec : Prop :=
  ∀ n, (P93361504866901829.a n : ℤ) = A206421 (n + 1)

end A206421

/-! ## A206421.P16359025846358143068

`A069290(A206036(n+1)²)`
-/

namespace A206421.P16359025846358143068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069290 (A206036 (n + 1) ^ 2).toNat

end

end A206421.P16359025846358143068

namespace A206421

/-- `A069290(A206036(n+1)²)` -/
def P16359025846358143068.Spec : Prop :=
  ∀ n, P16359025846358143068.a n = A206421 (n + 1)

end A206421

/-!
# A206422: Fibonacci sequence beginning 11, 9.

The programs for A206422, the canonical program `A206422.P17763430790334703902` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206422 has offset 1).

The definition of A206422 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A206422.anchor : A206422 1 = 11 ∧ A206422 2 = 9 ∧ ∀ n, 1 ≤ n → A206422 (n + 2) = A206422 (n + 1) + A206422 n` in `Proof.A206.A206422`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A206422.P7758126107504231669

`ogf((11-2x)/(1-x-x^2))`
-/

namespace A206422.P7758126107504231669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [11, -2] [1, -1, -1] n

end

end A206422.P7758126107504231669

namespace A206422

/-- `ogf((11-2x)/(1-x-x^2))` -/
def P7758126107504231669.Spec : Prop :=
  ∀ n, P7758126107504231669.a n = A206422 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7758126107504231669.correct : P7758126107504231669.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206422, Nat.add_sub_cancel, A206422.P7758126107504231669.a, A206422.P17763430790334703902.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A206422

/-! ## A206422.P17763430790334703902

`a(n-1)+a(n-2)` with `a(0)=11, a(1)=9`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206422

/-- `a(n-1)+a(n-2)` -/
def P17763430790334703902.Spec : Prop :=
  ∀ n, (P17763430790334703902.a n : ℤ) = A206422 (n + 1)

theorem P17763430790334703902.correct : P17763430790334703902.Spec := by
  intro n
  simp only [A206422, Nat.add_sub_cancel]

end A206422

/-! ## A206422.P108439026148076577

`11*A000045(n+1)-2*A000045(n)`
-/

namespace A206422.P108439026148076577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * A000045 (n + 1) - 2 * A000045 n

end

end A206422.P108439026148076577

namespace A206422

/-- `11*A000045(n+1)-2*A000045(n)` -/
def P108439026148076577.Spec : Prop :=
  ∀ n, P108439026148076577.a n = A206422 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P108439026148076577.correct : P108439026148076577.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206422] [A206422.P108439026148076577.a, A206422.P17763430790334703902.a] [A000045, A000045.P11838749114346432762.a]

end A206422

/-! ## A206422.P7733200380933385191

`a(n-1)-floor(-a(n-2))` with `a(0)=11, a(1)=9`

`floor` is left out, it is the identity on integers.
-/

namespace A206422.P7733200380933385191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [11, 9] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A206422.P7733200380933385191

namespace A206422

/-- `a(n-1)-floor(-a(n-2))` -/
def P7733200380933385191.Spec : Prop :=
  ∀ n, P7733200380933385191.a n = A206422 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7733200380933385191.correct : P7733200380933385191.Spec := by
  sequence_tactic Tactics.keepers_merged [A206422] [A206422.P7733200380933385191.a, A206422.P17763430790334703902.a] []

end A206422

/-! ## A206422.P6129290917717815560

`a(n-1)-ceil(-a(n-2))` with `a(0)=11, a(1)=9`

`ceil` is left out, it is the identity on integers.
-/

namespace A206422.P6129290917717815560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [11, 9] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A206422.P6129290917717815560

namespace A206422

/-- `a(n-1)-ceil(-a(n-2))` -/
def P6129290917717815560.Spec : Prop :=
  ∀ n, P6129290917717815560.a n = A206422 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6129290917717815560.correct : P6129290917717815560.Spec := by
  sequence_tactic Tactics.keepers_merged [A206422] [A206422.P6129290917717815560.a, A206422.P17763430790334703902.a] []

end A206422

/-! ## A206422.P12393168689658127183

`a(n-1)-round(-a(n-2))` with `a(0)=11, a(1)=9`

`round` is left out, it is the identity on integers.
-/

namespace A206422.P12393168689658127183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [11, 9] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A206422.P12393168689658127183

namespace A206422

/-- `a(n-1)-round(-a(n-2))` -/
def P12393168689658127183.Spec : Prop :=
  ∀ n, P12393168689658127183.a n = A206422 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12393168689658127183.correct : P12393168689658127183.Spec := by
  sequence_tactic Tactics.keepers_merged [A206422] [A206422.P12393168689658127183.a, A206422.P17763430790334703902.a] []

end A206422

/-! ## A206422.P8742410275132757799

`a(n-1)-(char[1]-a(n-2))` with `a(0)=11, a(1)=9`
-/

namespace A206422.P8742410275132757799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [11, 9] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A206422.P8742410275132757799

namespace A206422

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P8742410275132757799.Spec : Prop :=
  ∀ n, P8742410275132757799.a n = A206422 (n + 1)

end A206422

/-! ## A206422.P4362430843980458371

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=11, a(1)=9`

`floor` is left out, it is the identity on integers.
-/

namespace A206422.P4362430843980458371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [11, 9] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A206422.P4362430843980458371

namespace A206422

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P4362430843980458371.Spec : Prop :=
  ∀ n, P4362430843980458371.a n = A206422 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4362430843980458371.correct : P4362430843980458371.Spec := by
  sequence_tactic Tactics.keepers_merged [A206422] [A206422.P4362430843980458371.a, A206422.P17763430790334703902.a] []

end A206422

/-! ## A206422.P6509040103233661419

`2-(4/2-a(n-1)-a(n-2))` with `a(0)=11, a(1)=9`
-/

namespace A206422.P6509040103233661419
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [11, 9] fun n a =>
  2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2))

end

end A206422.P6509040103233661419

namespace A206422

/-- `2-(4/2-a(n-1)-a(n-2))` -/
def P6509040103233661419.Spec : Prop :=
  ∀ n, P6509040103233661419.a n = (A206422 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P6509040103233661419.correct : P6509040103233661419.Spec := by
  sequence_tactic Tactics.keepers_merged [A206422] [A206422.P6509040103233661419.a, A206422.P17763430790334703902.a] []

end A206422

/-! ## A206422.P5927077123372288007

`A156279(n)+A020701(n)`
-/

namespace A206422.P5927077123372288007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156279 n + A020701 n

end

end A206422.P5927077123372288007

namespace A206422

/-- `A156279(n)+A020701(n)` -/
def P5927077123372288007.Spec : Prop :=
  ∀ n, P5927077123372288007.a n = A206422 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5927077123372288007.correct : P5927077123372288007.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206422] [A206422.P5927077123372288007.a, A206422.P17763430790334703902.a] [A020701, A020701.P3023773977330208485.a, A156279, A156279.P9077705383115846954.a]

end A206422

/-! ## A206422.P18229953641486734889

`A280154(n)+A000285(n)`
-/

namespace A206422.P18229953641486734889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280154 n + A000285 n

end

end A206422.P18229953641486734889

namespace A206422

/-- `A280154(n)+A000285(n)` -/
def P18229953641486734889.Spec : Prop :=
  ∀ n, P18229953641486734889.a n = A206422 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18229953641486734889.correct : P18229953641486734889.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206422] [A206422.P18229953641486734889.a, A206422.P17763430790334703902.a] [A000285, A000285.P4375140302630972773.a, A280154, A280154.P2275525319764460113.a, A000032, A000032.P8352177345629330861.a]

end A206422

/-! ## A206422.P18052568237544556269

`A212804(n)+A184959(n)`
-/

namespace A206422.P18052568237544556269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n + A184959 n

end

end A206422.P18052568237544556269

namespace A206422

/-- `A212804(n)+A184959(n)` -/
def P18052568237544556269.Spec : Prop :=
  ∀ n, P18052568237544556269.a n = A206422 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18052568237544556269.correct : P18052568237544556269.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206422] [A206422.P18052568237544556269.a, A206422.P17763430790334703902.a] [A184959, A184959.P7984108584746166401.a, A212804, A212804.P11720252403142705008.a]

end A206422

/-! ## A206422.P4106074883597323825

`A118658(n)+A022092(n+1)`
-/

namespace A206422.P4106074883597323825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 n + A022092 (n + 1)

end

end A206422.P4106074883597323825

namespace A206422

/-- `A118658(n)+A022092(n+1)` -/
def P4106074883597323825.Spec : Prop :=
  ∀ n, P4106074883597323825.a n = A206422 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4106074883597323825.correct : P4106074883597323825.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206422] [A206422.P4106074883597323825.a, A206422.P17763430790334703902.a] [A022092, A022092.P12154545116690058814.a, A118658, A118658.P8652943087803871292.a, A000045, A000045.P11838749114346432762.a]

end A206422

/-! ## A206422.P1047346405336953111

`A152163(n)+A022093(n+1)`
-/

namespace A206422.P1047346405336953111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152163 n + A022093 (n + 1)

end

end A206422.P1047346405336953111

namespace A206422

/-- `A152163(n)+A022093(n+1)` -/
def P1047346405336953111.Spec : Prop :=
  ∀ n, P1047346405336953111.a n = A206422 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1047346405336953111.correct : P1047346405336953111.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206422] [A206422.P1047346405336953111.a, A206422.P17763430790334703902.a] [A022093, A022093.P316154037428549231.a, A152163, A152163.P15912959983015136417.a, A000045, A000045.P11838749114346432762.a]

end A206422

/-! ## A206422.P12107595411775203261

`A156279(n)+A020695(n+1)`
-/

namespace A206422.P12107595411775203261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156279 n + A020695 (n + 1)

end

end A206422.P12107595411775203261

namespace A206422

/-- `A156279(n)+A020695(n+1)` -/
def P12107595411775203261.Spec : Prop :=
  ∀ n, P12107595411775203261.a n = A206422 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12107595411775203261.correct : P12107595411775203261.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206422] [A206422.P12107595411775203261.a, A206422.P17763430790334703902.a] [A020695, A020695.P5292720263086745780.a, A156279, A156279.P9077705383115846954.a]

end A206422

/-! ## A206422.P16655815930313624933

`A206420(n+1)+A000045(n)`
-/

namespace A206422.P16655815930313624933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206420 (n + 1) + A000045 n

end

end A206422.P16655815930313624933

namespace A206422

/-- `A206420(n+1)+A000045(n)` -/
def P16655815930313624933.Spec : Prop :=
  ∀ n, P16655815930313624933.a n = A206422 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16655815930313624933.correct : P16655815930313624933.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206422] [A206422.P16655815930313624933.a, A206422.P17763430790334703902.a] [A000045, A000045.P11838749114346432762.a, A206420, A206420.P3550530061030299848.a]

end A206422

/-! ## A206422.P841292914882684873

`A280154(n)+A104449(n+1)`
-/

namespace A206422.P841292914882684873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280154 n + A104449 (n + 1)

end

end A206422.P841292914882684873

namespace A206422

/-- `A280154(n)+A104449(n+1)` -/
def P841292914882684873.Spec : Prop :=
  ∀ n, P841292914882684873.a n = A206422 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P841292914882684873.correct : P841292914882684873.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206422] [A206422.P841292914882684873.a, A206422.P17763430790334703902.a] [A104449, A104449.P3916126840219185072.a, A280154, A280154.P2275525319764460113.a, A000032, A000032.P8352177345629330861.a]

end A206422

/-! ## A206422.P17407929672996534631

`A022101(n+1)-A022086(n)`
-/

namespace A206422.P17407929672996534631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022101 (n + 1) - A022086 n

end

end A206422.P17407929672996534631

namespace A206422

/-- `A022101(n+1)-A022086(n)` -/
def P17407929672996534631.Spec : Prop :=
  ∀ n, P17407929672996534631.a n = A206422 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17407929672996534631.correct : P17407929672996534631.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206422] [A206422.P17407929672996534631.a, A206422.P17763430790334703902.a] [A022086, A022086.P12032342305681498850.a, A022101, A022101.P15823990390624724794.a, A187893, A187893.P11336405958645449488.a]

end A206422

/-! ## A206422.P11899501376729420398

`A190996(n)+A000045(n+2)`
-/

namespace A206422.P11899501376729420398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190996 n + A000045 (n + 2)

end

end A206422.P11899501376729420398

namespace A206422

/-- `A190996(n)+A000045(n+2)` -/
def P11899501376729420398.Spec : Prop :=
  ∀ n, P11899501376729420398.a n = A206422 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11899501376729420398.correct : P11899501376729420398.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206422] [A206422.P11899501376729420398.a, A206422.P17763430790334703902.a] [A000045, A000045.P11838749114346432762.a, A190996, A190996.P13109645690583072028.a, A000032, A000032.P8352177345629330861.a]

end A206422

/-! ## A206422.P6656380013377159849

`A206608(n+1)-A000032(n)`
-/

namespace A206422.P6656380013377159849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206608 (n + 1) - A000032 n

end

end A206422.P6656380013377159849

namespace A206422

/-- `A206608(n+1)-A000032(n)` -/
def P6656380013377159849.Spec : Prop :=
  ∀ n, P6656380013377159849.a n = A206422 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6656380013377159849.correct : P6656380013377159849.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206422] [A206422.P6656380013377159849.a, A206422.P17763430790334703902.a] [A000032, A000032.P8352177345629330861.a, A206608, A206608.P17965867753104673435.a]

end A206422

/-!
# A206423: Fibonacci sequence beginning 12, 7.

The programs for A206423, the canonical program `A206423.P167268090402775244` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206423 has offset 1).

The definition of A206423 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A206423.anchor : A206423 1 = 12 ∧ A206423 2 = 7 ∧ ∀ n, 1 ≤ n → A206423 (n + 2) = A206423 (n + 1) + A206423 n` in `Proof.A206.A206423`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A206423.P1965388105037381162

`ogf((12-5x)/(1-x-x^2))`
-/

namespace A206423.P1965388105037381162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12, -5] [1, -1, -1] n

end

end A206423.P1965388105037381162

namespace A206423

/-- `ogf((12-5x)/(1-x-x^2))` -/
def P1965388105037381162.Spec : Prop :=
  ∀ n, P1965388105037381162.a n = A206423 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1965388105037381162.correct : P1965388105037381162.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206423, Nat.add_sub_cancel, A206423.P1965388105037381162.a, A206423.P167268090402775244.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A206423

/-! ## A206423.P167268090402775244

`a(n-1)+a(n-2)` with `a(0)=12, a(1)=7`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206423

/-- `a(n-1)+a(n-2)` -/
def P167268090402775244.Spec : Prop :=
  ∀ n, (P167268090402775244.a n : ℤ) = A206423 (n + 1)

theorem P167268090402775244.correct : P167268090402775244.Spec := by
  intro n
  simp only [A206423, Nat.add_sub_cancel]

end A206423

/-! ## A206423.P13769560164496191339

`12*A000045(n+1)-5*A000045(n)`
-/

namespace A206423.P13769560164496191339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A000045 (n + 1) - 5 * A000045 n

end

end A206423.P13769560164496191339

namespace A206423

/-- `12*A000045(n+1)-5*A000045(n)` -/
def P13769560164496191339.Spec : Prop :=
  ∀ n, P13769560164496191339.a n = A206423 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13769560164496191339.correct : P13769560164496191339.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206423] [A206423.P13769560164496191339.a, A206423.P167268090402775244.a] [A000045, A000045.P11838749114346432762.a]

end A206423

/-! ## A206423.P6942433875725481060

`a(n-1)-floor(-a(n-2))` with `a(0)=12, a(1)=7`

`floor` is left out, it is the identity on integers.
-/

namespace A206423.P6942433875725481060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [12, 7] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A206423.P6942433875725481060

namespace A206423

/-- `a(n-1)-floor(-a(n-2))` -/
def P6942433875725481060.Spec : Prop :=
  ∀ n, P6942433875725481060.a n = A206423 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6942433875725481060.correct : P6942433875725481060.Spec := by
  sequence_tactic Tactics.keepers_merged [A206423] [A206423.P6942433875725481060.a, A206423.P167268090402775244.a] []

end A206423

/-! ## A206423.P13459885022514956263

`a(n-1)-ceil(-a(n-2))` with `a(0)=12, a(1)=7`

`ceil` is left out, it is the identity on integers.
-/

namespace A206423.P13459885022514956263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [12, 7] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A206423.P13459885022514956263

namespace A206423

/-- `a(n-1)-ceil(-a(n-2))` -/
def P13459885022514956263.Spec : Prop :=
  ∀ n, P13459885022514956263.a n = A206423 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13459885022514956263.correct : P13459885022514956263.Spec := by
  sequence_tactic Tactics.keepers_merged [A206423] [A206423.P13459885022514956263.a, A206423.P167268090402775244.a] []

end A206423

/-! ## A206423.P11225855735130017745

`a(n-1)-round(-a(n-2))` with `a(0)=12, a(1)=7`

`round` is left out, it is the identity on integers.
-/

namespace A206423.P11225855735130017745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [12, 7] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A206423.P11225855735130017745

namespace A206423

/-- `a(n-1)-round(-a(n-2))` -/
def P11225855735130017745.Spec : Prop :=
  ∀ n, P11225855735130017745.a n = A206423 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11225855735130017745.correct : P11225855735130017745.Spec := by
  sequence_tactic Tactics.keepers_merged [A206423] [A206423.P11225855735130017745.a, A206423.P167268090402775244.a] []

end A206423

/-! ## A206423.P453554704629523968

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=17, a(1)=5`
-/

namespace A206423.P453554704629523968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [17, 5] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A206423.P453554704629523968

namespace A206423

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P453554704629523968.Spec : Prop :=
  ∀ n, P453554704629523968.a n = A206423 (n + 1)

end A206423

/-! ## A206423.P11356864669858217657

`a(n-1)-(char[1]-a(n-2))` with `a(0)=12, a(1)=7`
-/

namespace A206423.P11356864669858217657
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [12, 7] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A206423.P11356864669858217657

namespace A206423

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P11356864669858217657.Spec : Prop :=
  ∀ n, P11356864669858217657.a n = A206423 (n + 1)

end A206423

/-! ## A206423.P9237916150820491069

`A190996(n)+A118658(n)`
-/

namespace A206423.P9237916150820491069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190996 n + A118658 n

end

end A206423.P9237916150820491069

namespace A206423

/-- `A190996(n)+A118658(n)` -/
def P9237916150820491069.Spec : Prop :=
  ∀ n, P9237916150820491069.a n = A206423 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9237916150820491069.correct : P9237916150820491069.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206423] [A206423.P9237916150820491069.a, A206423.P167268090402775244.a] [A118658, A118658.P8652943087803871292.a, A190996, A190996.P13109645690583072028.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A206423

/-! ## A206423.P17267351099374226938

`A206420(n+1)+A152163(n)`
-/

namespace A206423.P17267351099374226938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206420 (n + 1) + A152163 n

end

end A206423.P17267351099374226938

namespace A206423

/-- `A206420(n+1)+A152163(n)` -/
def P17267351099374226938.Spec : Prop :=
  ∀ n, P17267351099374226938.a n = A206423 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17267351099374226938.correct : P17267351099374226938.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206423] [A206423.P17267351099374226938.a, A206423.P167268090402775244.a] [A152163, A152163.P15912959983015136417.a, A206420, A206420.P3550530061030299848.a]

end A206423

/-! ## A206423.P1540431978923479934

`A212804(n)+A206419(n+1)`
-/

namespace A206423.P1540431978923479934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n + A206419 (n + 1)

end

end A206423.P1540431978923479934

namespace A206423

/-- `A212804(n)+A206419(n+1)` -/
def P1540431978923479934.Spec : Prop :=
  ∀ n, P1540431978923479934.a n = A206423 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1540431978923479934.correct : P1540431978923479934.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206423] [A206423.P1540431978923479934.a, A206423.P167268090402775244.a] [A206419, A206419.P7480489538668303579.a, A212804, A212804.P11720252403142705008.a]

end A206423

/-! ## A206423.P9318004285293701425

`A022346(n+1)-A022088(n)`
-/

namespace A206423.P9318004285293701425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022346 (n + 1) - A022088 n

end

end A206423.P9318004285293701425

namespace A206423

/-- `A022346(n+1)-A022088(n)` -/
def P9318004285293701425.Spec : Prop :=
  ∀ n, P9318004285293701425.a n = A206423 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9318004285293701425.correct : P9318004285293701425.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206423] [A206423.P9318004285293701425.a, A206423.P167268090402775244.a] [A022088, A022088.P13238787405379109622.a, A022346, A022346.P3506680417996539901.a, A000045, A000045.P11838749114346432762.a]

end A206423

/-! ## A206423.P16955019626463500910

`A206607(n+1)-A000285(n)`
-/

namespace A206423.P16955019626463500910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206607 (n + 1) - A000285 n

end

end A206423.P16955019626463500910

namespace A206423

/-- `A206607(n+1)-A000285(n)` -/
def P16955019626463500910.Spec : Prop :=
  ∀ n, P16955019626463500910.a n = A206423 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16955019626463500910.correct : P16955019626463500910.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206423] [A206423.P16955019626463500910.a, A206423.P167268090402775244.a] [A000285, A000285.P4375140302630972773.a, A206607, A206607.P2845953090329881249.a]

end A206423

/-! ## A206423.P17416554795927499159

`A280154(n)+A006355(n+2)`
-/

namespace A206423.P17416554795927499159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280154 n + A006355 (n + 2)

end

end A206423.P17416554795927499159

namespace A206423

/-- `A280154(n)+A006355(n+2)` -/
def P17416554795927499159.Spec : Prop :=
  ∀ n, P17416554795927499159.a n = A206423 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17416554795927499159.correct : P17416554795927499159.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206423] [A206423.P17416554795927499159.a, A206423.P167268090402775244.a] [A006355, A006355.P1385237304681338080.a, A280154, A280154.P2275525319764460113.a, A000032, A000032.P8352177345629330861.a]

end A206423

/-! ## A206423.P2556316621628376373

`A206612(n+1)-A152163(n)`
-/

namespace A206423.P2556316621628376373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206612 (n + 1) - A152163 n

end

end A206423.P2556316621628376373

namespace A206423

/-- `A206612(n+1)-A152163(n)` -/
def P2556316621628376373.Spec : Prop :=
  ∀ n, P2556316621628376373.a n = A206423 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2556316621628376373.correct : P2556316621628376373.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206423] [A206423.P2556316621628376373.a, A206423.P167268090402775244.a] [A152163, A152163.P15912959983015136417.a, A206612, A206612.P2282506863032743482.a]

end A206423

/-! ## A206423.P17969934481944906391

`A280154(n)+A118658(n+2)`
-/

namespace A206423.P17969934481944906391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280154 n + A118658 (n + 2)

end

end A206423.P17969934481944906391

namespace A206423

/-- `A280154(n)+A118658(n+2)` -/
def P17969934481944906391.Spec : Prop :=
  ∀ n, P17969934481944906391.a n = A206423 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17969934481944906391.correct : P17969934481944906391.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206423] [A206423.P17969934481944906391.a, A206423.P167268090402775244.a] [A118658, A118658.P8652943087803871292.a, A280154, A280154.P2275525319764460113.a, A000032, A000032.P8352177345629330861.a]

end A206423

/-! ## A206423.P5852253833014615239

`A206611(n+1)-A212804(n)`
-/

namespace A206423.P5852253833014615239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206611 (n + 1) - A212804 n

end

end A206423.P5852253833014615239

namespace A206423

/-- `A206611(n+1)-A212804(n)` -/
def P5852253833014615239.Spec : Prop :=
  ∀ n, P5852253833014615239.a n = A206423 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5852253833014615239.correct : P5852253833014615239.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206423] [A206423.P5852253833014615239.a, A206423.P167268090402775244.a] [A206611, A206611.P15323059358089091524.a, A212804, A212804.P11720252403142705008.a]

end A206423

/-! ## A206423.P10862071219785293810

`A184959(n)+2*A152163(n)`
-/

namespace A206423.P10862071219785293810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184959 n + 2 * A152163 n

end

end A206423.P10862071219785293810

namespace A206423

/-- `A184959(n)+2*A152163(n)` -/
def P10862071219785293810.Spec : Prop :=
  ∀ n, P10862071219785293810.a n = A206423 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10862071219785293810.correct : P10862071219785293810.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206423] [A206423.P10862071219785293810.a, A206423.P167268090402775244.a] [A152163, A152163.P15912959983015136417.a, A184959, A184959.P7984108584746166401.a]

end A206423

/-! ## A206423.P7190902238877842379

`A190996(n)+2*A212804(n)`
-/

namespace A206423.P7190902238877842379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190996 n + 2 * A212804 n

end

end A206423.P7190902238877842379

namespace A206423

/-- `A190996(n)+2*A212804(n)` -/
def P7190902238877842379.Spec : Prop :=
  ∀ n, P7190902238877842379.a n = A206423 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7190902238877842379.correct : P7190902238877842379.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206423] [A206423.P7190902238877842379.a, A206423.P167268090402775244.a] [A190996, A190996.P13109645690583072028.a, A212804, A212804.P11720252403142705008.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A206423

/-! ## A206423.P11212650204411202660

`A000045(n)+6*A000032(n)`
-/

namespace A206423.P11212650204411202660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + 6 * A000032 n

end

end A206423.P11212650204411202660

namespace A206423

/-- `A000045(n)+6*A000032(n)` -/
def P11212650204411202660.Spec : Prop :=
  ∀ n, P11212650204411202660.a n = A206423 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11212650204411202660.correct : P11212650204411202660.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206423] [A206423.P11212650204411202660.a, A206423.P167268090402775244.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A206423

/-!
# A206424: The number of 1's in row n of Pascal's Triangle (mod 3).

The programs for A206424, the canonical program `A206424.P9717290498445311267` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206424 has offset 0).

The definition of A206424 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206424.P9494682268886425101

`A006047(n)-A227428(n)`
-/

namespace A206424.P9494682268886425101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006047 n - A227428 n

end

end A206424.P9494682268886425101

namespace A206424

/-- `A006047(n)-A227428(n)` -/
def P9494682268886425101.Spec : Prop :=
  ∀ n, P9494682268886425101.a n = A206424 n

end A206424

/-! ## A206424.P8932125769408079471

`n+1-A062296(n)-A227428(n)`
-/

namespace A206424.P8932125769408079471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A062296 n - A227428 n

end

end A206424.P8932125769408079471

namespace A206424

/-- `n+1-A062296(n)-A227428(n)` -/
def P8932125769408079471.Spec : Prop :=
  ∀ n, P8932125769408079471.a n = A206424 n

end A206424

/-! ## A206424.P9717290498445311267

`1/2*∑{#}[n, (C(n, #)+C(n, #)²)%3]`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206424

/-- `1/2*∑{#}[n, (C(n, #)+C(n, #)²)%3]` -/
def P9717290498445311267.Spec : Prop :=
  ∀ n, P9717290498445311267.a n = (A206424 n : ℚ)

end A206424

/-! ## A206424.P17237868033879064005

`A109168(A006047(n))`
-/

namespace A206424.P17237868033879064005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109168 (A006047 n).toNat

end

end A206424.P17237868033879064005

namespace A206424

/-- `A109168(A006047(n))` -/
def P17237868033879064005.Spec : Prop :=
  ∀ n, P17237868033879064005.a n = A206424 n

end A206424

/-! ## A206424.P5816962217825573327

`A227428(n)+A120880(n)`
-/

namespace A206424.P5816962217825573327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227428 n + A120880 n

end

end A206424.P5816962217825573327

namespace A206424

/-- `A227428(n)+A120880(n)` -/
def P5816962217825573327.Spec : Prop :=
  ∀ n, P5816962217825573327.a n = A206424 n

end A206424

/-! ## A206424.P14644118301536918778

`2*A006047(n)-A051638(n)`
-/

namespace A206424.P14644118301536918778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006047 n - A051638 n

end

end A206424.P14644118301536918778

namespace A206424

/-- `2*A006047(n)-A051638(n)` -/
def P14644118301536918778.Spec : Prop :=
  ∀ n, P14644118301536918778.a n = A206424 n

end A206424

/-! ## A206424.P11467639447154350807

`(A120880(n)+A006047(n))/2`
-/

namespace A206424.P11467639447154350807
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A120880 n + A006047 n : ℚ) / 2

end

end A206424.P11467639447154350807

namespace A206424

/-- `(A120880(n)+A006047(n))/2` -/
def P11467639447154350807.Spec : Prop :=
  ∀ n, P11467639447154350807.a n = (A206424 n : ℚ)

end A206424

/-! ## A206424.P15235063992369375937

`A051638(n)-2*A227428(n)`
-/

namespace A206424.P15235063992369375937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051638 n - 2 * A227428 n

end

end A206424.P15235063992369375937

namespace A206424

/-- `A051638(n)-2*A227428(n)` -/
def P15235063992369375937.Spec : Prop :=
  ∀ n, P15235063992369375937.a n = A206424 n

end A206424

/-! ## A206424.P3942965327183747182

`A227428(n)+2^A062756(n)`
-/

namespace A206424.P3942965327183747182
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A227428 n : ℚ) + (2 : ℚ) ^ (A062756 n : ℤ)

end

end A206424.P3942965327183747182

namespace A206424

/-- `A227428(n)+2^A062756(n)` -/
def P3942965327183747182.Spec : Prop :=
  ∀ n, P3942965327183747182.a n = (A206424 n : ℚ)

end A206424

/-! ## A206424.P14708889282463027772

`(A006047(n)+A006047(A244042(n)))/2`
-/

namespace A206424.P14708889282463027772
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006047 n + A006047 (A244042 n).toNat : ℚ) / 2

end

end A206424.P14708889282463027772

namespace A206424

/-- `(A006047(n)+A006047(A244042(n)))/2` -/
def P14708889282463027772.Spec : Prop :=
  ∀ n, P14708889282463027772.a n = (A206424 n : ℚ)

end A206424

/-! ## A206424.P4666140637750337599

`A051638(n)+A051638(n)-A385859(n)`
-/

namespace A206424.P4666140637750337599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051638 n + (A051638 n - A385859 n)

end

end A206424.P4666140637750337599

namespace A206424

/-- `A051638(n)+A051638(n)-A385859(n)` -/
def P4666140637750337599.Spec : Prop :=
  ∀ n, P4666140637750337599.a n = A206424 n

end A206424

/-! ## A206424.P1948346416651432252

`A227428(A016789(n))-2*A227428(n)`
-/

namespace A206424.P1948346416651432252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227428 (A016789 n).toNat - 2 * A227428 n

end

end A206424.P1948346416651432252

namespace A206424

/-- `A227428(A016789(n))-2*A227428(n)` -/
def P1948346416651432252.Spec : Prop :=
  ∀ n, P1948346416651432252.a n = A206424 n

end A206424

/-! ## A206424.P7080391357119866281

`A227428(A017185(n))-2*A227428(n)`
-/

namespace A206424.P7080391357119866281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227428 (A017185 n).toNat - 2 * A227428 n

end

end A206424.P7080391357119866281

namespace A206424

/-- `A227428(A017185(n))-2*A227428(n)` -/
def P7080391357119866281.Spec : Prop :=
  ∀ n, P7080391357119866281.a n = A206424 n

end A206424

/-! ## A206424.P9241145643187535837

`A227428(A017233(n))-2*A227428(n)`
-/

namespace A206424.P9241145643187535837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227428 (A017233 n).toNat - 2 * A227428 n

end

end A206424.P9241145643187535837

namespace A206424

/-- `A227428(A017233(n))-2*A227428(n)` -/
def P9241145643187535837.Spec : Prop :=
  ∀ n, P9241145643187535837.a n = A206424 n

end A206424

/-! ## A206424.P6144957071307325116

`A227428(A124388(n))-2*A227428(n)`
-/

namespace A206424.P6144957071307325116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227428 (A124388 n).toNat - 2 * A227428 n

end

end A206424.P6144957071307325116

namespace A206424

/-- `A227428(A124388(n))-2*A227428(n)` -/
def P6144957071307325116.Spec : Prop :=
  ∀ n, P6144957071307325116.a n = A206424 n

end A206424

/-! ## A206424.P11226897796791993524

`A385435(2*n+1)-A385859(n)`
-/

namespace A206424.P11226897796791993524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385435 (2 * n + 1) - A385859 n

end

end A206424.P11226897796791993524

namespace A206424

/-- `A385435(2*n+1)-A385859(n)` -/
def P11226897796791993524.Spec : Prop :=
  ∀ n, P11226897796791993524.a n = A206424 n

end A206424

/-! ## A206424.P14392783632986704416

`A227428(n)+gcd(A000079(n), A006047(n))`
-/

namespace A206424.P14392783632986704416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227428 n + (Int.gcd (A000079 n) (A006047 n) : ℤ)

end

end A206424.P14392783632986704416

namespace A206424

/-- `A227428(n)+gcd(A000079(n), A006047(n))` -/
def P14392783632986704416.Spec : Prop :=
  ∀ n, P14392783632986704416.a n = A206424 n

end A206424

/-!
# A206426: Nonnegative values x of solutions (x, y) to the Diophantine equation x^2+(x+161)^2 = y^2.

The programs for A206426, there is no canonical definition to state claims against.
-/

/-! ## A206426.P5422818918730933910

`A201916(3*n+1)/17`
-/

namespace A206426.P5422818918730933910
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A201916 (3 * n + 1) : ℚ) / 17

end

end A206426.P5422818918730933910

/-!
# A206427: Square array 2^(m-1)*(3^n+1), read by antidiagonals.

The programs for A206427, the canonical program `A206427.P7202861878662009243` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206427 has offset 0).

The definition of A206427 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206427.P7202861878662009243

`2^(col(n)-1)*(3^(row(n)-col(n))+1)`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206427

/-- `2^(col(n)-1)*(3^(row(n)-col(n))+1)` -/
def P7202861878662009243.Spec : Prop :=
  ∀ n, P7202861878662009243.a n = (A206427 n : ℚ)

end A206427

/-! ## A206427.P7223273235711498247

`2^col(n)*A048673(2^(row(n)-col(n)))`
-/

namespace A206427.P7223273235711498247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ SequenceMachineLib.triCol n : ℤ) * A048673 (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ))).toNat

end

end A206427.P7223273235711498247

namespace A206427

/-- `2^col(n)*A048673(2^(row(n)-col(n)))` -/
def P7223273235711498247.Spec : Prop :=
  ∀ n, P7223273235711498247.a n = A206427 n

end A206427

/-! ## A206427.P4285802805992918317

`2^col(n)*A033879(3^(row(n)-col(n)))`
-/

namespace A206427.P4285802805992918317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ SequenceMachineLib.triCol n : ℤ) * A033879 (SequenceMachineLib.roundAway ((3 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ))).toNat

end

end A206427.P4285802805992918317

namespace A206427

/-- `2^col(n)*A033879(3^(row(n)-col(n)))` -/
def P4285802805992918317.Spec : Prop :=
  ∀ n, P4285802805992918317.a n = A206427 n

end A206427

/-! ## A206427.P1169151608786879597

`2^(n-C(∑[char[∑[n]]], 2))*A007051(C(comp[∑[n]]-n, 2)-(n+1))`
-/

namespace A206427.P1169151608786879597
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) : ℤ) * (A007051 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - (n + 1)) : ℚ)

end

end A206427.P1169151608786879597

namespace A206427

/-- `2^(n-C(∑[char[∑[n]]], 2))*A007051(C(comp[∑[n]]-n, 2)-(n+1))` -/
def P1169151608786879597.Spec : Prop :=
  ∀ n, P1169151608786879597.a n = (A206427 n : ℚ)

end A206427

/-! ## A206427.P15781206670914143128

`A293974(A073216(n))`
-/

namespace A206427.P15781206670914143128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293974 (A073216 n).toNat

end

end A206427.P15781206670914143128

namespace A206427

/-- `A293974(A073216(n))` -/
def P15781206670914143128.Spec : Prop :=
  ∀ n, P15781206670914143128.a n = A206427 n

end A206427

/-! ## A206427.P6826364743005002257

`A206428(n)+A059268(n)`
-/

namespace A206427.P6826364743005002257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206428 n + A059268 n

end

end A206427.P6826364743005002257

namespace A206427

/-- `A206428(n)+A059268(n)` -/
def P6826364743005002257.Spec : Prop :=
  ∀ n, P6826364743005002257.a n = A206427 n

end A206427

/-! ## A206427.P13781159318695245189

`A175840(n)-A206428(n)`
-/

namespace A206427.P13781159318695245189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175840 n - A206428 n

end

end A206427.P13781159318695245189

namespace A206427

/-- `A175840(n)-A206428(n)` -/
def P13781159318695245189.Spec : Prop :=
  ∀ n, P13781159318695245189.a n = A206427 n

end A206427

/-! ## A206427.P16480610796389280188

`A145036(A099375(n)+1+n)`
-/

namespace A206427.P16480610796389280188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145036 (A099375 n + 1 + (n : ℤ)).toNat

end

end A206427.P16480610796389280188

namespace A206427

/-- `A145036(A099375(n)+1+n)` -/
def P16480610796389280188.Spec : Prop :=
  ∀ n, P16480610796389280188.a n = A206427 n

end A206427

/-! ## A206427.P16826035845616555232

`A048471(n)+A059268(n)-1`
-/

namespace A206427.P16826035845616555232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048471 n + (A059268 n - 1)

end

end A206427.P16826035845616555232

namespace A206427

/-- `A048471(n)+A059268(n)-1` -/
def P16826035845616555232.Spec : Prop :=
  ∀ n, P16826035845616555232.a n = A206427 n

end A206427

/-!
# A206428: Rectangular array, a(m,n) = 2^(m-1)*(3^n-1), read by antidiagonals.

The programs for A206428, the canonical program `A206428.P12000891421378517434` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206428 has offset 0).

The definition of A206428 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206428.P12000891421378517434

`2^(col(n)-1)*(3^(row(n)-col(n))-1)`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206428

/-- `2^(col(n)-1)*(3^(row(n)-col(n))-1)` -/
def P12000891421378517434.Spec : Prop :=
  ∀ n, P12000891421378517434.a n = (A206428 n : ℚ)

end A206428

/-! ## A206428.P15387719422813499613

`A048471(n)-1`
-/

namespace A206428.P15387719422813499613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048471 n - 1

end

end A206428.P15387719422813499613

namespace A206428

/-- `A048471(n)-1` -/
def P15387719422813499613.Spec : Prop :=
  ∀ n, P15387719422813499613.a n = A206428 n

end A206428

/-! ## A206428.P8963131418438240409

`floor(A048471(comp[∑[n]])/2)`
-/

namespace A206428.P8963131418438240409
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A048471 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) : ℚ) / 2⌋

end

end A206428.P8963131418438240409

namespace A206428

/-- `floor(A048471(comp[∑[n]])/2)` -/
def P8963131418438240409.Spec : Prop :=
  ∀ n, P8963131418438240409.a n = A206428 n

end A206428

/-! ## A206428.P13351120376198735757

`2^(n-C(∑[char[∑[n]]], 2))*A003462(C(comp[∑[n]]-n, 2)-(n+1))`
-/

namespace A206428.P13351120376198735757
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) : ℤ) * (A003462 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - (n + 1)) : ℚ)

end

end A206428.P13351120376198735757

namespace A206428

/-- `2^(n-C(∑[char[∑[n]]], 2))*A003462(C(comp[∑[n]]-n, 2)-(n+1))` -/
def P13351120376198735757.Spec : Prop :=
  ∀ n, P13351120376198735757.a n = (A206428 n : ℚ)

end A206428

/-! ## A206428.P14631751811212433129

`A023443(A048471(n))`
-/

namespace A206428.P14631751811212433129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A048471 n).toNat

end

end A206428.P14631751811212433129

namespace A206428

/-- `A023443(A048471(n))` -/
def P14631751811212433129.Spec : Prop :=
  ∀ n, P14631751811212433129.a n = A206428 n

end A206428

/-! ## A206428.P8392857834596242121

`A261393(A173787(n))`
-/

namespace A206428.P8392857834596242121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261393 (A173787 n).toNat

end

end A206428.P8392857834596242121

namespace A206428

/-- `A261393(A173787(n))` -/
def P8392857834596242121.Spec : Prop :=
  ∀ n, P8392857834596242121.a n = A206428 n

end A206428

/-! ## A206428.P11049713042040244683

`A023444(A048471(n)+1)`
-/

namespace A206428.P11049713042040244683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A048471 n + 1).toNat

end

end A206428.P11049713042040244683

namespace A206428

/-- `A023444(A048471(n)+1)` -/
def P11049713042040244683.Spec : Prop :=
  ∀ n, P11049713042040244683.a n = A206428 n

end A206428

/-! ## A206428.P6379057150753440297

`A289207(A048471(n)+1)`
-/

namespace A206428.P6379057150753440297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (A048471 n + 1).toNat

end

end A206428.P6379057150753440297

namespace A206428

/-- `A289207(A048471(n)+1)` -/
def P6379057150753440297.Spec : Prop :=
  ∀ n, P6379057150753440297.a n = A206428 n

end A206428

/-! ## A206428.P12153712048628269968

`A023451(A048471(n)+8)`
-/

namespace A206428.P12153712048628269968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023451 (A048471 n + 8).toNat

end

end A206428.P12153712048628269968

namespace A206428

/-- `A023451(A048471(n)+8)` -/
def P12153712048628269968.Spec : Prop :=
  ∀ n, P12153712048628269968.a n = A206428 n

end A206428

/-! ## A206428.P16299403771721964932

`A206427(n)-A059268(n)`
-/

namespace A206428.P16299403771721964932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206427 n - A059268 n

end

end A206428.P16299403771721964932

namespace A206428

/-- `A206427(n)-A059268(n)` -/
def P16299403771721964932.Spec : Prop :=
  ∀ n, P16299403771721964932.a n = A206428 n

end A206428

/-!
# A206429: Triangular array read by rows. T(n,k) is the number of rooted labeled trees on n nodes such that the root node has degree k. n>=2, 1<=k<=n-1.

The programs for A206429, the canonical program `A206429.P11720895958340008740` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206429 has offset 2).

The definition of A206429 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1275 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A206429.P2030661527029490997

`(row(n)+2)*A061356(n+2)`
-/

namespace A206429.P2030661527029490997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n + 2 : ℤ) * A061356 (n + 2)

end

end A206429.P2030661527029490997

namespace A206429

/-- `(row(n)+2)*A061356(n+2)` -/
def P2030661527029490997.Spec : Prop :=
  ∀ n, P2030661527029490997.a n = A206429 (n + 2)

end A206429

/-! ## A206429.P11720895958340008740

`(row(n)+2)*(row(n)+1-col(n))*A033842(n)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A206429

/-- `(row(n)+2)*(row(n)+1-col(n))*A033842(n)` -/
def P11720895958340008740.Spec : Prop :=
  ∀ n, P11720895958340008740.a n = A206429 (n + 2)

theorem P11720895958340008740.correct : P11720895958340008740.Spec := by
  intro n
  simp only [A206429, Nat.add_sub_cancel]

end A206429

/-! ## A206429.P10326796605283883246

`A033842(n)*A063929(n+1)`
-/

namespace A206429.P10326796605283883246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033842 n * A063929 (n + 1)

end

end A206429.P10326796605283883246

namespace A206429

/-- `A033842(n)*A063929(n+1)` -/
def P10326796605283883246.Spec : Prop :=
  ∀ n, P10326796605283883246.a n = A206429 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P10326796605283883246.correct : P10326796605283883246.Spec := by
  intro n
  simp only [A206429, Nat.add_sub_cancel, A206429.P10326796605283883246.a, A206429.P11720895958340008740.a, A033842, A033842.P8567086145318305332.a, A063929, A063929.P16215468638992499542.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A206429

/-! ## A206429.P13329034163071246304

`A003057(n+2)*A061356(n+2)`
-/

namespace A206429.P13329034163071246304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003057 (n + 2) * A061356 (n + 2)

end

end A206429.P13329034163071246304

namespace A206429

/-- `A003057(n+2)*A061356(n+2)` -/
def P13329034163071246304.Spec : Prop :=
  ∀ n, P13329034163071246304.a n = A206429 (n + 2)

end A206429

/-!
# A206432: Meandric numbers for a river crossing any number of parallel roads at n points.

The programs for A206432, there is no canonical definition to state claims against.
-/

/-! ## A206432.P3539449962148393677

`A380367(2*n²)`
-/

namespace A206432.P3539449962148393677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380367 (2 * n ^ 2)

end

end A206432.P3539449962148393677

/-! ## A206432.P11987082873134585570

`A210592(A055644(n))`
-/

namespace A206432.P11987082873134585570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210592 (A055644 n).toNat

end

end A206432.P11987082873134585570

/-! ## A206432.P17132575183307581782

`A209707(A055645(n))`
-/

namespace A206432.P17132575183307581782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209707 (A055645 n).toNat

end

end A206432.P17132575183307581782

/-! ## A206432.P11556294997832146672

`A209660(A055646(n))`
-/

namespace A206432.P11556294997832146672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209660 (A055646 n).toNat

end

end A206432.P11556294997832146672

/-! ## A206432.P4341991015126506455

`A209657(A055647(n))`
-/

namespace A206432.P4341991015126506455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209657 (A055647 n).toNat

end

end A206432.P4341991015126506455

/-!
# A206433: Total number of odd parts in the last section of the set of partitions of n.

The programs for A206433, there is no canonical definition to state claims against.
-/

/-! ## A206433.P17054927633556060409

`A138137(1+n)-A206434(n+1)`
-/

namespace A206433.P17054927633556060409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138137 (1 + n) - A206434 (n + 1)

end

end A206433.P17054927633556060409

/-! ## A206433.P4034399805089510530

`A000007(n)+Δ[A066897(A028310(n))]`
-/

namespace A206433.P4034399805089510530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066897 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A206433.P4034399805089510530

/-! ## A206433.P9999665992760453564

`Δ[A066897(A028310(n))+A040000(n)]`
-/

namespace A206433.P9999665992760453564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066897 (A028310 n).toNat + A040000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206433.P9999665992760453564

/-! ## A206433.P7141375358849739133

`A066897(n+1)+A000007(n)-A066897(A028310(n))`
-/

namespace A206433.P7141375358849739133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066897 (n + 1) + (A000007 n - A066897 (A028310 n).toNat)

end

end A206433.P7141375358849739133

/-! ## A206433.P8870764973197162283

`Δ[A006128(n)]-A206434(n+1)`
-/

namespace A206433.P8870764973197162283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006128 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A206434 (n + 1)

end

end A206433.P8870764973197162283

/-! ## A206433.P14225262308617066405

`A006128(n+1)-(A206434(n+1)+A006128(n))`
-/

namespace A206433.P14225262308617066405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006128 (n + 1) - (A206434 (n + 1) + A006128 n)

end

end A206433.P14225262308617066405

/-! ## A206433.P9267196109009145806

`Δ[A066897(A028310(n))%A000712(n)]`
-/

namespace A206433.P9267196109009145806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A066897 (A028310 n).toNat) (A000712 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206433.P9267196109009145806

/-! ## A206433.P2643788474578908027

`A066897(n+1)-A245842(A001844(n))`
-/

namespace A206433.P2643788474578908027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066897 (n + 1) - A245842 (A001844 n).toNat

end

end A206433.P2643788474578908027

/-! ## A206433.P16347454026095166872

`Δ[A245842(A001844(n))]`
-/

namespace A206433.P16347454026095166872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245842 (A001844 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206433.P16347454026095166872

/-! ## A206433.P2016863205229432064

`Δ[A245842(A000982(Δ[n²]))]`
-/

namespace A206433.P2016863205229432064
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245842 (A000982 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206433.P2016863205229432064

/-!
# A206434: Total number of even parts in the last section of the set of partitions of n.

The programs for A206434, there is no canonical definition to state claims against.
-/

/-! ## A206434.P4580617337398151614

`A138137(n+1)-A206433(n+1)`
-/

namespace A206434.P4580617337398151614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138137 (n + 1) - A206433 (n + 1)

end

end A206434.P4580617337398151614

/-! ## A206434.P14382518078026338467

`Δ[A066898(floor(1/(n+1)+n))]`
-/

namespace A206434.P14382518078026338467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066898 ⌊1 / (n + 1 : ℚ) + (n : ℚ)⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206434.P14382518078026338467

/-! ## A206434.P4867761077646902836

`Δ[A066898(A028310(n))-n]+1`
-/

namespace A206434.P4867761077646902836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066898 (A028310 n).toNat - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A206434.P4867761077646902836

/-! ## A206434.P16362679721830003856

`A066898(n+1)-A066898(A028310(n))`
-/

namespace A206434.P16362679721830003856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066898 (n + 1) - A066898 (A028310 n).toNat

end

end A206434.P16362679721830003856

/-! ## A206434.P18438177626464988144

`Δ[A006128(n)]-A206433(n+1)`
-/

namespace A206434.P18438177626464988144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006128 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A206433 (n + 1)

end

end A206434.P18438177626464988144

/-! ## A206434.P6794934384801078343

`A006128(n+1)-(A206433(n+1)+A006128(n))`
-/

namespace A206434.P6794934384801078343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006128 (n + 1) - (A206433 (n + 1) + A006128 n)

end

end A206434.P6794934384801078343

/-!
# A206435: Total sum of odd parts in the last section of the set of partitions of n.

The programs for A206435, there is no canonical definition to state claims against.
-/

/-! ## A206435.P5875834661070448891

`A206436(1+n)+Δ[A208477(n)]`
-/

namespace A206435.P5875834661070448891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208477 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206436 (1 + n) + (f1 (n + 1) - f1 n)

end

end A206435.P5875834661070448891

/-! ## A206435.P3624127071415177581

`A206436(n+1)+A208477(n+1)-A208477(n)`
-/

namespace A206435.P3624127071415177581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206436 (n + 1) + (A208477 (n + 1) - A208477 n)

end

end A206435.P3624127071415177581

/-! ## A206435.P13819053177704443445

`A138879(n+1)-A206436(n+1)`
-/

namespace A206435.P13819053177704443445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138879 (n + 1) - A206436 (n + 1)

end

end A206435.P13819053177704443445

/-! ## A206435.P1793086669506978339

`A138880(n+1)+A000041(n)-A206436(n+1)`
-/

namespace A206435.P1793086669506978339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138880 (n + 1) + A000041 n - A206436 (n + 1)

end

end A206435.P1793086669506978339

/-! ## A206435.P14364586590139485049

`Δ[A066186(n)]-A206436(n+1)`
-/

namespace A206435.P14364586590139485049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066186 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A206436 (n + 1)

end

end A206435.P14364586590139485049

/-! ## A206435.P9052085341457932846

`A066186(n+1)-(A206436(n+1)+A066186(n))`
-/

namespace A206435.P9052085341457932846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066186 (n + 1) - (A206436 (n + 1) + A066186 n)

end

end A206435.P9052085341457932846

/-! ## A206435.P1597504600384229785

`Δ[record[A208475(n+1)-A113047(n)]]`
-/

namespace A206435.P1597504600384229785
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208475 (n + 1) - A113047 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206435.P1597504600384229785

/-!
# A206436: Total sum of even parts in the last section of the set of partitions of n.

The programs for A206436, there is no canonical definition to state claims against.
-/

/-! ## A206436.P10569365525863925008

`A138879(1+n)-A206435(n+1)`
-/

namespace A206436.P10569365525863925008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138879 (1 + n) - A206435 (n + 1)

end

end A206436.P10569365525863925008

/-! ## A206436.P12844218276190336175

`2*Δ[A399078(n)]`
-/

namespace A206436.P12844218276190336175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399078 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n)

end

end A206436.P12844218276190336175

/-! ## A206436.P996214647083012144

`Δ[A066966(A000007(n)+n)]`
-/

namespace A206436.P996214647083012144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066966 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206436.P996214647083012144

/-! ## A206436.P10113983704574707884

`A066966(n+1)-2*A399078(n)`
-/

namespace A206436.P10113983704574707884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066966 (n + 1) - 2 * A399078 n

end

end A206436.P10113983704574707884

/-! ## A206436.P2831465646113281942

`A066966(n+1)-A066966(A000007(n)+n)`
-/

namespace A206436.P2831465646113281942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066966 (n + 1) - A066966 (A000007 n + (n : ℤ)).toNat

end

end A206436.P2831465646113281942

/-! ## A206436.P883466587324998238

`Δ[A066186(n)]-A206435(n+1)`
-/

namespace A206436.P883466587324998238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066186 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A206435 (n + 1)

end

end A206436.P883466587324998238

/-! ## A206436.P10413064926193717190

`A066186(n+1)-(A206435(n+1)+A066186(n))`
-/

namespace A206436.P10413064926193717190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066186 (n + 1) - (A206435 (n + 1) + A066186 n)

end

end A206436.P10413064926193717190

/-! ## A206436.P16729843282588238262

`Δ[A066966(A123108(2*n))]`
-/

namespace A206436.P16729843282588238262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066966 (A123108 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206436.P16729843282588238262

/-!
# A206437: Triangle read by rows: T(j,k) is the k-th part of the j-th region of the set of partitions of n, if 1 <= j <= A000041(n).

The programs for A206437, there is no canonical definition to state claims against.
-/

/-! ## A206437.P17897733827875961237

`filter[A193870(1+n), A168185(#)]`
-/

namespace A206437.P17897733827875961237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193870 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168185 (f1 j).toNat = 1) n)

end

end A206437.P17897733827875961237

/-! ## A206437.P13085343500160189548

`A193870(lt[0, A193870(n+1)]+1)`
-/

namespace A206437.P13085343500160189548
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193870 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193870 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1)

end

end A206437.P13085343500160189548

/-! ## A206437.P17158814373056516655

`Δ[A220487(A028310(n))%(n+1)²]`
-/

namespace A206437.P17158814373056516655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A220487 (A028310 n).toNat) ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206437.P17158814373056516655

/-! ## A206437.P432637194242918114

`A028310(Δ[A220487(A028310(n))])`
-/

namespace A206437.P432637194242918114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220487 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (f1 (n + 1) - f1 n).toNat

end

end A206437.P432637194242918114

/-! ## A206437.P8660975755049516390

`A220487(n+1)-∪[A256010(3*n), A220487(n+1)]`
-/

namespace A206437.P8660975755049516390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256010 (3 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220487 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220487 (n + 1) - (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n : ℤ)

end

end A206437.P8660975755049516390

/-! ## A206437.P12509212010784512432

`runs[fp[A220487(n+1)]]`
-/

namespace A206437.P12509212010784512432
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220487 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A206437.P12509212010784512432

/-!
# A206438: Triangle read by rows which lists the squares of the parts of A135010.

The programs for A206438, there is no canonical definition to state claims against.
-/

/-! ## A206438.P3477115942601689203

`A135010(n+1)²`
-/

namespace A206438.P3477115942601689203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135010 (n + 1) ^ 2

end

end A206438.P3477115942601689203

/-! ## A206438.P4703558078861830839

`A135010(1+n)^2`
-/

namespace A206438.P4703558078861830839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135010 (1 + n) ^ 2

end

end A206438.P4703558078861830839

/-! ## A206438.P2919046239913008097

`A000290(A135010(1+n))`
-/

namespace A206438.P2919046239913008097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A135010 (1 + n)).toNat

end

end A206438.P2919046239913008097

/-! ## A206438.P1945633143088112387

`A000463(2*A135010(n+1))`
-/

namespace A206438.P1945633143088112387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (2 * A135010 (n + 1)).toNat

end

end A206438.P1945633143088112387

/-! ## A206438.P4959537200048157441

`A002620(2*A135010(n+1))`
-/

namespace A206438.P4959537200048157441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (2 * A135010 (n + 1)).toNat

end

end A206438.P4959537200048157441

/-! ## A206438.P11532722502032119960

`A004652(2*A135010(n+1))`
-/

namespace A206438.P11532722502032119960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004652 (2 * A135010 (n + 1)).toNat

end

end A206438.P11532722502032119960

/-! ## A206438.P1685287071253207555

`A008794(2*A135010(n+1))`
-/

namespace A206438.P1685287071253207555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008794 (2 * A135010 (n + 1)).toNat

end

end A206438.P1685287071253207555

/-! ## A206438.P16287991480648778427

`A008130(3*A135010(n+1))`
-/

namespace A206438.P16287991480648778427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008130 (3 * A135010 (n + 1)).toNat

end

end A206438.P16287991480648778427

/-! ## A206438.P13631043717661450724

`A109594(3*A135010(n+1))`
-/

namespace A206438.P13631043717661450724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109594 (3 * A135010 (n + 1)).toNat

end

end A206438.P13631043717661450724

/-! ## A206438.P11844435184853823765

`A135010(A000027(n+1))*A135010(n+1)`
-/

namespace A206438.P11844435184853823765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135010 (A000027 (n + 1)).toNat * A135010 (n + 1)

end

end A206438.P11844435184853823765

/-! ## A206438.P17191217703240914711

`A194451(2*A135010(n+1)*A135010(n+1))`
-/

namespace A206438.P17191217703240914711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194451 (2 * A135010 (n + 1) * A135010 (n + 1)).toNat

end

end A206438.P17191217703240914711

/-! ## A206438.P18281418298716177745

`A323467(2*A135010(n+1)*A135010(n+1))`
-/

namespace A206438.P18281418298716177745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323467 (2 * A135010 (n + 1) * A135010 (n + 1)).toNat

end

end A206438.P18281418298716177745

/-! ## A206438.P14362482654106291346

`A135010(A008619(2*n+1))*A135010(n+1)`
-/

namespace A206438.P14362482654106291346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135010 (A008619 (2 * n + 1)).toNat * A135010 (n + 1)

end

end A206438.P14362482654106291346

/-!
# A206439: Partial sums of A064692.

The programs for A206439, the canonical program `A206439.P11690255037767737143` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206439 has offset 0).

The definition of A206439 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A206439.P11690255037767737143

`∑[A064692(n)]`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A206439

/-- `∑[A064692(n)]` -/
def P11690255037767737143.Spec : Prop :=
  ∀ n, P11690255037767737143.a n = A206439 n

theorem P11690255037767737143.correct : P11690255037767737143.Spec := by
  intro n
  simp only [A206439]

end A206439

/-! ## A206439.P5804022495266594668

`∑[A064693(n)-1]`
-/

namespace A206439.P5804022495266594668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064693 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206439.P5804022495266594668

namespace A206439

/-- `∑[A064693(n)-1]` -/
def P5804022495266594668.Spec : Prop :=
  ∀ n, P5804022495266594668.a n = A206439 n

/-- Found by the tactic `unfold_references`. -/
theorem P5804022495266594668.correct : P5804022495266594668.Spec := by
  intro n
  simp only [A206439, Nat.add_sub_cancel, A206439.P5804022495266594668.f1, A206439.P5804022495266594668.a, A206439.P11690255037767737143.f1, A206439.P11690255037767737143.a, A064692, A064692.P5168258694329805100.f1, A064692.P5168258694329805100.a, A064693, A064693.P14262218597709513042.a, A029352, A029352.P935358604536330210.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A206439

/-! ## A206439.P6359516939047635174

`∑[∑{digits}[n, A023895(#)]]`
-/

namespace A206439.P6359516939047635174
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => A023895 x).sum

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206439.P6359516939047635174

namespace A206439

/-- `∑[∑{digits}[n, A023895(#)]]` -/
def P6359516939047635174.Spec : Prop :=
  ∀ n, P6359516939047635174.a n = A206439 n

end A206439

/-! ## A206439.P4775862124217023818

`∑[∑{digits}[n, A029352(#)]]`
-/

namespace A206439.P4775862124217023818
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => A029352 x).sum

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206439.P4775862124217023818

namespace A206439

/-- `∑[∑{digits}[n, A029352(#)]]` -/
def P4775862124217023818.Spec : Prop :=
  ∀ n, P4775862124217023818.a n = A206439 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P4775862124217023818.correct : P4775862124217023818.Spec := by
  sequence_tactic Tactics.offset_window_closers [A206439] [A206439.P4775862124217023818.f2, A206439.P4775862124217023818.f1, A206439.P4775862124217023818.a, A206439.P11690255037767737143.f1, A206439.P11690255037767737143.a] []

end A206439

/-! ## A206439.P3907787137131051718

`∑[∑{digits}[n, A132456(#)]]`
-/

namespace A206439.P3907787137131051718
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => A132456 x).sum

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206439.P3907787137131051718

namespace A206439

/-- `∑[∑{digits}[n, A132456(#)]]` -/
def P3907787137131051718.Spec : Prop :=
  ∀ n, P3907787137131051718.a n = A206439 n

end A206439

/-! ## A206439.P11488374384269927778

`∑[∑{digits}[n, A147787(#)]]`
-/

namespace A206439.P11488374384269927778
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => A147787 x).sum

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206439.P11488374384269927778

namespace A206439

/-- `∑[∑{digits}[n, A147787(#)]]` -/
def P11488374384269927778.Spec : Prop :=
  ∀ n, P11488374384269927778.a n = A206439 n

end A206439

/-! ## A206439.P4796184299393681553

`∑[∑{digits}[n, A182270(#)]]`
-/

namespace A206439.P4796184299393681553
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => A182270 x).sum

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206439.P4796184299393681553

namespace A206439

/-- `∑[∑{digits}[n, A182270(#)]]` -/
def P4796184299393681553.Spec : Prop :=
  ∀ n, P4796184299393681553.a n = A206439 n

end A206439

/-! ## A206439.P2623657364788936775

`∑[∑{digits}[n, A280544(#)]]`
-/

namespace A206439.P2623657364788936775
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => A280544 x).sum

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206439.P2623657364788936775

namespace A206439

/-- `∑[∑{digits}[n, A280544(#)]]` -/
def P2623657364788936775.Spec : Prop :=
  ∀ n, P2623657364788936775.a n = A206439 n

end A206439

/-! ## A206439.P3966852749268045213

`A064692(A222231(n))+a(n-1)` with `a(0)=1`
-/

namespace A206439.P3966852749268045213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A064692 (A222231 n).toNat + a (n - 1)

end

end A206439.P3966852749268045213

namespace A206439

/-- `A064692(A222231(n))+a(n-1)` -/
def P3966852749268045213.Spec : Prop :=
  ∀ n, P3966852749268045213.a n = A206439 n

end A206439

/-!
# A206440: Volume of the last section of the set of partitions of n from the modular table of partitions version "Boxes".

The programs for A206440, there is no canonical definition to state claims against.
-/

/-! ## A206440.P13334728217130263173

`Δ[A066185(n)+A066184(n)]`
-/

namespace A206440.P13334728217130263173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066185 n + A066184 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206440.P13334728217130263173

/-! ## A206440.P3506268581033574813

`A000007(n)+Δ[A066183(A028310(n))]`
-/

namespace A206440.P3506268581033574813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066183 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A206440.P3506268581033574813

/-! ## A206440.P7809786761082991699

`Δ[A066183(A028310(n))+A040000(n)]`
-/

namespace A206440.P7809786761082991699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066183 (A028310 n).toNat + A040000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206440.P7809786761082991699

/-! ## A206440.P18257148021209437120

`Δ[A066183(A028310(n))-A054977(n)]`
-/

namespace A206440.P18257148021209437120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066183 (A028310 n).toNat - A054977 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206440.P18257148021209437120

/-! ## A206440.P12170030308984327482

`A066183(n+1)-(A066185(n)+A066184(n))`
-/

namespace A206440.P12170030308984327482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066183 (n + 1) - (A066185 n + A066184 n)

end

end A206440.P12170030308984327482

/-! ## A206440.P9430755024980301496

`A066183(n+1)+A000007(n)-A066183(A028310(n))`
-/

namespace A206440.P9430755024980301496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066183 (n + 1) + (A000007 n - A066183 (A028310 n).toNat)

end

end A206440.P9430755024980301496

/-! ## A206440.P3384990973745912846

`A054977(n)*A066183(n+1)-A066183(A028310(n))`
-/

namespace A206440.P3384990973745912846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n * A066183 (n + 1) - A066183 (A028310 n).toNat

end

end A206440.P3384990973745912846

/-! ## A206440.P6217317316496975997

`Δ[A066187(n)-A066188(n)]`
-/

namespace A206440.P6217317316496975997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066187 n - A066188 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206440.P6217317316496975997

/-! ## A206440.P10605866890679964940

`Δ[A213191(∑[n+3])]`
-/

namespace A206440.P10605866890679964940
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213191 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206440.P10605866890679964940

/-!
# A206441: Triangle read by rows. T(n,k) = number of distinct parts in the k-th region of the last section of the set of partitions of n.

The programs for A206441, there is no canonical definition to state claims against.
-/

/-! ## A206441.P5594793737040595067

`A070939(A194446(n+1)+char[A017462(n)])`
-/

namespace A206441.P5594793737040595067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017462 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A194446 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)).toNat

end

end A206441.P5594793737040595067

/-! ## A206441.P11007741580326285786

`A072769(n+1)+A070939(A194446(n+1))`
-/

namespace A206441.P11007741580326285786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072769 (n + 1) + A070939 (A194446 (n + 1)).toNat

end

end A206441.P11007741580326285786

/-! ## A206441.P13461108593285250775

`A322438(A028310(n))+A070939(A194446(n+1))`
-/

namespace A206441.P13461108593285250775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322438 (A028310 n).toNat + A070939 (A194446 (n + 1)).toNat

end

end A206441.P13461108593285250775

/-! ## A206441.P514227394707018050

`A185284(A006530(n+1))+A070939(A194446(n+1))`
-/

namespace A206441.P514227394707018050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 (A006530 (n + 1)).toNat + A070939 (A194446 (n + 1)).toNat

end

end A206441.P514227394707018050

/-!
# A206442: Number of distinct irreducible factors of the polynomial p(n,x) defined at A206284.

The programs for A206442, there is no canonical definition to state claims against.
-/

/-! ## A206442.P5749319518912815007

`floor(sqrt(∑{p}[A284010(1+n), #]))`
-/

namespace A206442.P5749319518912815007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284010 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.sqrt (∑ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A206442.P5749319518912815007

/-! ## A206442.P7034254714710764520

`floor(log2(1+∑{p}[A284010(n+1), #]))`
-/

namespace A206442.P7034254714710764520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284010 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (1 + ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A206442.P7034254714710764520

/-! ## A206442.P10593791364283725285

`A000194(∑{p}[A284010(n+1), #])`
-/

namespace A206442.P10593791364283725285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284010 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (∑ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A206442.P10593791364283725285

/-! ## A206442.P16341046920959046252

`∑{p}[A284010(1+n), A001221(#)]`
-/

namespace A206442.P16341046920959046252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284010 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A001221 p

end

end A206442.P16341046920959046252

/-! ## A206442.P13581276431822101347

`∑{p}[A284010(n+1), A001222(#)]`
-/

namespace A206442.P13581276431822101347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284010 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A001222 p

end

end A206442.P13581276431822101347

/-! ## A206442.P13907693275239679607

`∑{p}[A284010(n+1), A003415(#)]`
-/

namespace A206442.P13907693275239679607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284010 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A003415 p

end

end A206442.P13907693275239679607

/-! ## A206442.P2672572722649085814

`∑{p}[A284010(n+1), A007318(#)]`
-/

namespace A206442.P2672572722649085814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284010 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A007318 p

end

end A206442.P2672572722649085814

/-! ## A206442.P3194199083105385229

`∑{p}[A284010(n+1), A008518(#)]`
-/

namespace A206442.P3194199083105385229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284010 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A008518 p

end

end A206442.P3194199083105385229

/-! ## A206442.P8908796575971988704

`∑{p}[A284010(n+1), A085561(#)]`
-/

namespace A206442.P8908796575971988704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284010 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A085561 p

end

end A206442.P8908796575971988704

/-!
# A206443: Least n such that L(n)<-1 and L(n)>L(n-1), where L(k) means the least root of the polynomial p(k,x) defined at A206284, and a(1)=13.

The programs for A206443, there is no canonical definition to state claims against.
-/

/-! ## A206443.P9673697011540788214

`A161897(n+1)+A014452(A288876(n))`
-/

namespace A206443.P9673697011540788214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161897 (n + 1) + A014452 (A288876 n).toNat

end

end A206443.P9673697011540788214

/-!
# A206444: Least n such that L(n)<-1 and L(n)<L(n-1), where L(k) means the least root of the polynomial p(k,x) defined at A206284, and a(1)=13.

The programs for A206444, there is no canonical definition to state claims against.
-/

/-! ## A206444.P4377173230335574849

`record[4*T(n-2,k-1)+1]` with `a(0)=13`
-/

namespace A206444.P4377173230335574849
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [13] fun n f1 =>
  4 * SequenceMachineLib.triUp2Left f1 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206444.P4377173230335574849

/-! ## A206444.P12477401314105441865

`ogf((13-12x)/(1-5x+4x^2))`
-/

namespace A206444.P12477401314105441865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [13, -12] [1, -5, 4] n

end

end A206444.P12477401314105441865

/-! ## A206444.P929217227170474817

`3+∑[4^n*10]`
-/

namespace A206444.P929217227170474817
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n * 10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206444.P929217227170474817

/-! ## A206444.P8322649915593411318

`xor(7, ∑[10*4^n])`
-/

namespace A206444.P8322649915593411318
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * 4 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 7 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A206444.P8322649915593411318

/-! ## A206444.P9005667211468387013

`4*a(n-1)+1` with `a(0)=13`
-/

namespace A206444.P9005667211468387013
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [13] fun n a =>
  4 * a (n - 1) + 1

end

end A206444.P9005667211468387013

/-!
# A206445: Positions of 0 in A076478; complement of A206446.

The programs for A206445, there is no canonical definition to state claims against.
-/

/-! ## A206445.P10967252362159098713

`comp[A271728(n+1)]+1`
-/

namespace A206445.P10967252362159098713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271728 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A206445.P10967252362159098713

/-! ## A206445.P1156253340652933492

`comp[A206446(n+1)-1]+1`
-/

namespace A206445.P1156253340652933492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206446 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A206445.P1156253340652933492

/-! ## A206445.P552093748366780191

`eq[0, A076478(n)]+1`
-/

namespace A206445.P552093748366780191
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076478 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A206445.P552093748366780191

/-! ## A206445.P13932841451188535533

`lt[A076478(abs(1-n)), 1]`
-/

namespace A206445.P13932841451188535533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076478 |1 - (n : ℤ)|.toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A206445.P13932841451188535533

/-! ## A206445.P4332613389085306106

`A328399(2*eq[0, A076478(n)])`
-/

namespace A206445.P4332613389085306106
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076478 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328399 (2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A206445.P4332613389085306106

/-! ## A206445.P2600017310860692733

`record[or(-A076478(n), A000027(n+1))]`
-/

namespace A206445.P2600017310860692733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (-A076478 n) (A000027 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206445.P2600017310860692733

/-! ## A206445.P5506195766518030752

`eq[1, A392106(n)]+1`
-/

namespace A206445.P5506195766518030752
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392106 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A206445.P5506195766518030752

/-! ## A206445.P2362371566369708254

`1-A001489(eq[0, A076478(n)])`
-/

namespace A206445.P2362371566369708254
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076478 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A001489 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A206445.P2362371566369708254

/-! ## A206445.P14795098286974956930

`A003607(n+1)-A030530(A003607(n+1))`
-/

namespace A206445.P14795098286974956930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003607 (n + 1) - A030530 (A003607 (n + 1)).toNat

end

end A206445.P14795098286974956930

/-! ## A206445.P9714707701632862749

`A008619(2*eq[0, A076478(n)])`
-/

namespace A206445.P9714707701632862749
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076478 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A206445.P9714707701632862749

/-! ## A206445.P14029820491475417976

`A028242(2*eq[0, A076478(n)])`
-/

namespace A206445.P14029820491475417976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076478 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A206445.P14029820491475417976

/-! ## A206445.P1850411229408701115

`record[xor(-A076478(n), A008619(2*n))]`
-/

namespace A206445.P1850411229408701115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-A076478 n) (A008619 (2 * n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206445.P1850411229408701115

/-! ## A206445.P9331189365871121461

`A008611(3*eq[0, A076478(n)])`
-/

namespace A206445.P9331189365871121461
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076478 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (3 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A206445.P9331189365871121461

/-! ## A206445.P6649041674688984338

`eq[2, A233136(eq[2, A233136(n+1)])]`
-/

namespace A206445.P6649041674688984338
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233136 (SequenceMachineLib.nth (fun j => (f3 j : ℤ) = f4 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A206445.P6649041674688984338

/-! ## A206445.P9712407936971902070

`A008612(6*eq[0, A076478(n)])`
-/

namespace A206445.P9712407936971902070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076478 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008612 (6 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A206445.P9712407936971902070

/-!
# A206446: Positions of 1 in A076478; complement of A206445.

The programs for A206446, there is no canonical definition to state claims against.
-/

/-! ## A206446.P14307494947032364337

`A271728(n+1)+1`
-/

namespace A206446.P14307494947032364337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271728 (n + 1) + 1

end

end A206446.P14307494947032364337

/-! ## A206446.P1268373447019185374

`lt[0, A076478(n)]+1`
-/

namespace A206446.P1268373447019185374
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076478 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A206446.P1268373447019185374

/-! ## A206446.P8977023645896617836

`lt[1, A392106(n)]+1`
-/

namespace A206446.P8977023645896617836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392106 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A206446.P8977023645896617836

/-! ## A206446.P8914141861803403384

`eq[1, A076478(1+n)]+2`
-/

namespace A206446.P8914141861803403384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076478 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A206446.P8914141861803403384

/-! ## A206446.P5297277431936691079

`A020725(A271728(n+1))`
-/

namespace A206446.P5297277431936691079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A271728 (n + 1)).toNat

end

end A206446.P5297277431936691079

/-! ## A206446.P6948091372747003569

`1-A001489(eq[1, A076478(n)])`
-/

namespace A206446.P6948091372747003569
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076478 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A001489 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A206446.P6948091372747003569

/-! ## A206446.P11857836514411737850

`A328399(2*eq[1, A076478(n)])`
-/

namespace A206446.P11857836514411737850
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076478 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328399 (2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A206446.P11857836514411737850

/-! ## A206446.P9103446358249844072

`eq[1, A076478(A004277(n)-n-1)]`
-/

namespace A206446.P9103446358249844072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076478 (A004277 n - (n : ℤ) - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A206446.P9103446358249844072

/-! ## A206446.P16381625923785815943

`eq[A076478(n-A158388(n)), A158388(n)]`
-/

namespace A206446.P16381625923785815943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076478 ((n : ℤ) - A158388 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158388 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A206446.P16381625923785815943

/-! ## A206446.P7019425400783914707

`A008619(2*eq[1, A076478(n)])`
-/

namespace A206446.P7019425400783914707
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076478 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A206446.P7019425400783914707

/-! ## A206446.P4260272598702412701

`A028242(2*eq[1, A076478(n)])`
-/

namespace A206446.P4260272598702412701
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076478 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A206446.P4260272598702412701

/-! ## A206446.P9939645536273801793

`A008611(3*eq[1, A076478(n)])`
-/

namespace A206446.P9939645536273801793
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076478 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (3 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A206446.P9939645536273801793

/-! ## A206446.P1610918271606537424

`A008620(3*eq[1, A076478(n)])`
-/

namespace A206446.P1610918271606537424
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076478 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (3 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A206446.P1610918271606537424

/-! ## A206446.P18368284969994487252

`A008624(4*eq[1, A076478(n)])`
-/

namespace A206446.P18368284969994487252
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076478 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008624 (4 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A206446.P18368284969994487252

/-! ## A206446.P15510271394187277828

`eq[1, A233136(n+2)]-n`
-/

namespace A206446.P15510271394187277828
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233136 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - (n : ℤ)

end

end A206446.P15510271394187277828

/-!
# A206447: Composite numbers n such that sigma(n) = sigma(d) has solution for some other composite number d.

The programs for A206447, there is no canonical definition to state claims against.
-/

/-! ## A206447.P2391809046519279515

`A171165(n+2)+A095049(A075460(n+5))`
-/

namespace A206447.P2391809046519279515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171165 (n + 2) + A095049 (A075460 (n + 5)).toNat

end

end A206447.P2391809046519279515

/-! ## A206447.P4320152899119101389

`lt[A054296(n+1), A006530(A146163(n+2))]`
-/

namespace A206447.P4320152899119101389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054296 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A146163 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A206447.P4320152899119101389

/-! ## A206447.P5153285568073820086

`lt[A177763(n+3), A006530(A146163(n+2))]`
-/

namespace A206447.P5153285568073820086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177763 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A146163 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A206447.P5153285568073820086

/-! ## A206447.P5403842180290640526

`A018252(lt[A350843(3*n+1), A350788(n)])`
-/

namespace A206447.P5403842180290640526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350843 (3 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350788 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A206447.P5403842180290640526

/-! ## A206447.P5149762613228888889

`lt[A157049(2*n+5), A006530(A146163(n+2))]`
-/

namespace A206447.P5149762613228888889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157049 (2 * n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A146163 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A206447.P5149762613228888889

/-!
# A206448: Values of sigma(n) of composite numbers n such that sigma(n) = sigma(d) has solution for any other composite number d in increasing order.

The programs for A206448, there is no canonical definition to state claims against.
-/

/-! ## A206448.P6170518207434116893

`A206588(A017437(n))+A007528(n+4)`
-/

namespace A206448.P6170518207434116893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206588 (A017437 n).toNat + A007528 (n + 4)

end

end A206448.P6170518207434116893

/-! ## A206448.P2458755478276386032

`A265575(A321539(n))+A007528(n+4)`
-/

namespace A206448.P2458755478276386032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265575 (A321539 n).toNat + A007528 (n + 4)

end

end A206448.P2458755478276386032

/-! ## A206448.P2463051589988460105

`A350333(A292113(n+1))+A007528(n+4)`
-/

namespace A206448.P2463051589988460105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350333 (A292113 (n + 1)).toNat + A007528 (n + 4)

end

end A206448.P2463051589988460105

/-! ## A206448.P6162230579469137885

`A138618(A049488(n+1))+A003627(n+5)`
-/

namespace A206448.P6162230579469137885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138618 (A049488 (n + 1)).toNat + A003627 (n + 5)

end

end A206448.P6162230579469137885

/-! ## A206448.P2395066463684373065

`A092782(A000581(n+8))+A003627(n+5)`
-/

namespace A206448.P2395066463684373065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092782 (A000581 (n + 8)).toNat + A003627 (n + 5)

end

end A206448.P2395066463684373065

/-!
# A206449: Values of sigma(p) of primes p such that sigma(p) = sigma(c) has a solution for some composite number c.

The programs for A206449, there is no canonical definition to state claims against.
-/

/-! ## A206449.P6060635876976230237

`A158913(n+1)+1`
-/

namespace A206449.P6060635876976230237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158913 (n + 1) + 1

end

end A206449.P6060635876976230237

/-! ## A206449.P9032969613404365296

`p?[A241646(n+1)-1]+1`
-/

namespace A206449.P9032969613404365296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241646 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1

end

end A206449.P9032969613404365296

/-! ## A206449.P2534166325279419963

`p?[A258914(n+1)-1]+1`
-/

namespace A206449.P2534166325279419963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258914 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1

end

end A206449.P2534166325279419963

/-! ## A206449.P14408142840732010554

`∩[A055670(n+1), A258914(n+1)]`
-/

namespace A206449.P14408142840732010554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055670 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258914 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206449.P14408142840732010554

/-! ## A206449.P11815006549211094650

`p?[A159886(n+1)-1]+1`
-/

namespace A206449.P11815006549211094650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159886 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1

end

end A206449.P11815006549211094650

/-! ## A206449.P13692793712206292275

`∩[A055670(n+1), A159886(n+1)]`
-/

namespace A206449.P13692793712206292275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055670 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159886 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206449.P13692793712206292275

/-! ## A206449.P7633007086308876714

`∩[A159886(n+1), A028815(n)]`
-/

namespace A206449.P7633007086308876714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159886 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028815 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206449.P7633007086308876714

/-! ## A206449.P779402213539952962

`∩[A241646(n+1), A028815(n)]`
-/

namespace A206449.P779402213539952962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241646 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028815 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206449.P779402213539952962

/-! ## A206449.P13083783619705423837

`∩[A258914(n+1), A028815(n)]`
-/

namespace A206449.P13083783619705423837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258914 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028815 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206449.P13083783619705423837

/-! ## A206449.P6704018474436890324

`∩[A008864(n+1), A159886(n+1)]`
-/

namespace A206449.P6704018474436890324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159886 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206449.P6704018474436890324

/-! ## A206449.P17414310527582721160

`∩[A008864(n+1), A241646(n+1)]`
-/

namespace A206449.P17414310527582721160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241646 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206449.P17414310527582721160

/-! ## A206449.P3281655758645474746

`∩[A008864(n+1), A258914(n+1)]`
-/

namespace A206449.P3281655758645474746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258914 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206449.P3281655758645474746

/-! ## A206449.P17124779163491603973

`∩[A135731(n+1), A159886(n+1)]`
-/

namespace A206449.P17124779163491603973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135731 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159886 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206449.P17124779163491603973

/-! ## A206449.P6762661887540309808

`∩[A135731(n+1), A241646(n+1)]`
-/

namespace A206449.P6762661887540309808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135731 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241646 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206449.P6762661887540309808

/-! ## A206449.P7213770515757272608

`∩[A135731(n+1), A258914(n+1)]`
-/

namespace A206449.P7213770515757272608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135731 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258914 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206449.P7213770515757272608

/-! ## A206449.P16833239140730715753

`∩[A159886(n+1), A299763(n+1)]`
-/

namespace A206449.P16833239140730715753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159886 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299763 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206449.P16833239140730715753

/-! ## A206449.P18425570446804975598

`∩[A258914(n+1), A299763(n+1)]`
-/

namespace A206449.P18425570446804975598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258914 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299763 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206449.P18425570446804975598

/-! ## A206449.P13261366104526534169

`A000203(A158913(n+1))`
-/

namespace A206449.P13261366104526534169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A158913 (n + 1)).toNat

end

end A206449.P13261366104526534169

/-! ## A206449.P7427851436631733680

`∩[A159886(n+1), A351863(n+1)]`
-/

namespace A206449.P7427851436631733680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159886 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351863 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206449.P7427851436631733680

/-! ## A206449.P12045726719884191431

`∩[A241646(n+1), A351863(n+1)]`
-/

namespace A206449.P12045726719884191431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241646 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351863 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A206449.P12045726719884191431

/-!
# A206450: Number of 0..3 arrays of length n avoiding the consecutive pattern 0..3.

The programs for A206450, the canonical program `A206450.P3234489450423655920` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206450 has offset 0).

The definition of A206450 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206450.P3142177461891381827

`ogf(1/(1-4x+x^4))`
-/

namespace A206450.P3142177461891381827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -4, 0, 0, 1] n

end

end A206450.P3142177461891381827

namespace A206450

/-- `ogf(1/(1-4x+x^4))` -/
def P3142177461891381827.Spec : Prop :=
  ∀ n, P3142177461891381827.a n = A206450 n

/-- Found by the tactic `generating_function`. -/
theorem P3142177461891381827.correct : P3142177461891381827.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206450, Nat.add_sub_cancel, A206450.P3142177461891381827.a, A206450.P3234489450423655920.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A206450

/-! ## A206450.P3234489450423655920

`4*a(n-1)-a(n-4)` with `a(0)=1, a(1)=4, a(2)=16, a(3)=64`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206450

/-- `4*a(n-1)-a(n-4)` -/
def P3234489450423655920.Spec : Prop :=
  ∀ n, P3234489450423655920.a n = A206450 n

theorem P3234489450423655920.correct : P3234489450423655920.Spec := by
  intro n
  simp only [A206450]

end A206450

/-! ## A206450.P5737533155510884680

`∑{#}[floor(n/4), (-1)^#*4^(n-4*#)*C(n-3*#, #)]`
-/

namespace A206450.P5737533155510884680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((-1) ^ k : ℚ) * (4 : ℚ) ^ ((n : ℤ) - (4 * k : ℤ) : ℤ) * (Nat.choose ((n : ℤ) - (3 * k : ℤ)).toNat k : ℚ)

end

end A206450.P5737533155510884680

namespace A206450

/-- `∑{#}[floor(n/4), (-1)^#*4^(n-4*#)*C(n-3*#, #)]` -/
def P5737533155510884680.Spec : Prop :=
  ∀ n, P5737533155510884680.a n = (A206450 n : ℚ)

end A206450

/-! ## A206450.P3846642177438731368

`filter[A079262(2*n), A096270(#)]`
-/

namespace A206450.P3846642177438731368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079262 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A096270 (f1 j).toNat = 1) n)

end

end A206450.P3846642177438731368

namespace A206450

/-- `filter[A079262(2*n), A096270(#)]` -/
def P3846642177438731368.Spec : Prop :=
  ∀ n, P3846642177438731368.a n = A206450 n

end A206450

/-!
# A206451: Number of 0..4 arrays of length n avoiding the consecutive pattern 0..4.

The programs for A206451, the canonical program `A206451.P16617050698974375500` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206451 has offset 0).

The definition of A206451 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206451.P11076216718672153277

`ogf(1/(1-5x+x^5))`
-/

namespace A206451.P11076216718672153277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -5, 0, 0, 0, 1] n

end

end A206451.P11076216718672153277

namespace A206451

/-- `ogf(1/(1-5x+x^5))` -/
def P11076216718672153277.Spec : Prop :=
  ∀ n, P11076216718672153277.a n = A206451 n

/-- Found by the tactic `generating_function`. -/
theorem P11076216718672153277.correct : P11076216718672153277.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206451, Nat.add_sub_cancel, A206451.P11076216718672153277.a, A206451.P16617050698974375500.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A206451

/-! ## A206451.P16617050698974375500

`5*a(n-1)-a(n-5)` with `a(0)=1, a(1)=5, a(2)=25, a(3)=125, a(4)=625`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206451

/-- `5*a(n-1)-a(n-5)` -/
def P16617050698974375500.Spec : Prop :=
  ∀ n, P16617050698974375500.a n = A206451 n

theorem P16617050698974375500.correct : P16617050698974375500.Spec := by
  intro n
  simp only [A206451]

end A206451

/-! ## A206451.P1140402345423117506

`∑{#}[floor(n/5), (-1)^#*5^(n-5*#)*C(n-4*#, #)]`
-/

namespace A206451.P1140402345423117506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 5⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((-1) ^ k : ℚ) * (5 : ℚ) ^ ((n : ℤ) - (5 * k : ℤ) : ℤ) * (Nat.choose ((n : ℤ) - (4 * k : ℤ)).toNat k : ℚ)

end

end A206451.P1140402345423117506

namespace A206451

/-- `∑{#}[floor(n/5), (-1)^#*5^(n-5*#)*C(n-4*#, #)]` -/
def P1140402345423117506.Spec : Prop :=
  ∀ n, P1140402345423117506.a n = (A206451 n : ℚ)

end A206451

/-!
# A206452: Number of 0..5 arrays of length n avoiding the consecutive pattern 0..5.

The programs for A206452, the canonical program `A206452.P17301534871152016220` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206452 has offset 0).

The definition of A206452 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206452.P17301534871152016220

`ogf(1/(1-6x+x^6))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206452

/-- `ogf(1/(1-6x+x^6))` -/
def P17301534871152016220.Spec : Prop :=
  ∀ n, P17301534871152016220.a n = A206452 n

theorem P17301534871152016220.correct : P17301534871152016220.Spec := by
  intro n
  simp only [A206452]

end A206452

/-! ## A206452.P988451640857364132

`∑{#}[floor(n/6), (-1)^#*6^(n-6*#)*C(n-5*#, #)]`
-/

namespace A206452.P988451640857364132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 6⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((-1) ^ k : ℚ) * (6 : ℚ) ^ ((n : ℤ) - (6 * k : ℤ) : ℤ) * (Nat.choose ((n : ℤ) - (5 * k : ℤ)).toNat k : ℚ)

end

end A206452.P988451640857364132

namespace A206452

/-- `∑{#}[floor(n/6), (-1)^#*6^(n-6*#)*C(n-5*#, #)]` -/
def P988451640857364132.Spec : Prop :=
  ∀ n, P988451640857364132.a n = (A206452 n : ℚ)

end A206452

/-! ## A206452.P17712743612487493734

`A008588(a(n-1))-floor(n/6)²` with `a(0)=1`
-/

namespace A206452.P17712743612487493734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A008588 (a (n - 1)).toNat - ⌊(n : ℚ) / 6⌋ ^ 2

end

end A206452.P17712743612487493734

namespace A206452

/-- `A008588(a(n-1))-floor(n/6)²` -/
def P17712743612487493734.Spec : Prop :=
  ∀ n, P17712743612487493734.a n = A206452 n

end A206452

/-!
# A206453: Number of 0..6 arrays of length n avoiding the consecutive pattern 0..6.

The programs for A206453, the canonical program `A206453.P14205570122382401000` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206453 has offset 0).

The definition of A206453 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206453.P14205570122382401000

`ogf(1/(1-7x+x^7))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206453

/-- `ogf(1/(1-7x+x^7))` -/
def P14205570122382401000.Spec : Prop :=
  ∀ n, P14205570122382401000.a n = A206453 n

theorem P14205570122382401000.correct : P14205570122382401000.Spec := by
  intro n
  simp only [A206453]

end A206453

/-! ## A206453.P3256211621921979833

`∑{#}[floor(n/7), (-1)^#*7^(n-7*#)*C(n-6*#, #)]`
-/

namespace A206453.P3256211621921979833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 7⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((-1) ^ k : ℚ) * (7 : ℚ) ^ ((n : ℤ) - (7 * k : ℤ) : ℤ) * (Nat.choose ((n : ℤ) - (6 * k : ℤ)).toNat k : ℚ)

end

end A206453.P3256211621921979833

namespace A206453

/-- `∑{#}[floor(n/7), (-1)^#*7^(n-7*#)*C(n-6*#, #)]` -/
def P3256211621921979833.Spec : Prop :=
  ∀ n, P3256211621921979833.a n = (A206453 n : ℚ)

end A206453

/-! ## A206453.P4042034506670026984

`7^n-A083891(A113622(n+1))`
-/

namespace A206453.P4042034506670026984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 ^ n : ℤ) - A083891 (A113622 (n + 1)).toNat

end

end A206453.P4042034506670026984

namespace A206453

/-- `7^n-A083891(A113622(n+1))` -/
def P4042034506670026984.Spec : Prop :=
  ∀ n, P4042034506670026984.a n = A206453 n

end A206453

/-! ## A206453.P17834947103524727045

`7^n-A133178(A007021(n+3))`
-/

namespace A206453.P17834947103524727045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 ^ n : ℤ) - A133178 (A007021 (n + 3)).toNat

end

end A206453.P17834947103524727045

namespace A206453

/-- `7^n-A133178(A007021(n+3))` -/
def P17834947103524727045.Spec : Prop :=
  ∀ n, P17834947103524727045.a n = A206453 n

end A206453

/-!
# A206454: Number of 0..7 arrays of length n avoiding the consecutive pattern 0..7.

The programs for A206454, the canonical program `A206454.P8764511767278525978` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206454 has offset 0).

The definition of A206454 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206454.P8764511767278525978

`ogf(1/(1-8x+x^8))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206454

/-- `ogf(1/(1-8x+x^8))` -/
def P8764511767278525978.Spec : Prop :=
  ∀ n, P8764511767278525978.a n = A206454 n

theorem P8764511767278525978.correct : P8764511767278525978.Spec := by
  intro n
  simp only [A206454]

end A206454

/-! ## A206454.P803978398952005620

`∑{#}[floor(n/8), (-1)^#*8^(n-8*#)*C(n-7*#, #)]`
-/

namespace A206454.P803978398952005620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 8⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((-1) ^ k : ℚ) * (8 : ℚ) ^ ((n : ℤ) - (8 * k : ℤ) : ℤ) * (Nat.choose ((n : ℤ) - (7 * k : ℤ)).toNat k : ℚ)

end

end A206454.P803978398952005620

namespace A206454

/-- `∑{#}[floor(n/8), (-1)^#*8^(n-8*#)*C(n-7*#, #)]` -/
def P803978398952005620.Spec : Prop :=
  ∀ n, P803978398952005620.a n = (A206454 n : ℚ)

end A206454

/-! ## A206454.P13644156190130528587

`8^n-A107078(A164651(n))`
-/

namespace A206454.P13644156190130528587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 ^ n : ℤ) - A107078 (A164651 n).toNat

end

end A206454.P13644156190130528587

namespace A206454

/-- `8^n-A107078(A164651(n))` -/
def P13644156190130528587.Spec : Prop :=
  ∀ n, P13644156190130528587.a n = A206454 n

end A206454

/-! ## A206454.P6264375047933610329

`8^n-val(A051801(A045769(n+1)), 5)`
-/

namespace A206454.P6264375047933610329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 ^ n : ℤ) - (SequenceMachineLib.valuation (A051801 (A045769 (n + 1)).toNat).toNat 5 : ℤ)

end

end A206454.P6264375047933610329

namespace A206454

/-- `8^n-val(A051801(A045769(n+1)), 5)` -/
def P6264375047933610329.Spec : Prop :=
  ∀ n, P6264375047933610329.a n = A206454 n

end A206454

/-! ## A206454.P7202739534162338981

`A001018(n)-A185284(A000124(n))`
-/

namespace A206454.P7202739534162338981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001018 n - A185284 (A000124 n).toNat

end

end A206454.P7202739534162338981

namespace A206454

/-- `A001018(n)-A185284(A000124(n))` -/
def P7202739534162338981.Spec : Prop :=
  ∀ n, P7202739534162338981.a n = A206454 n

end A206454

/-!
# A206456: Number of 0..n arrays of length n+2 avoiding the consecutive pattern 0..n.

The programs for A206456, there is no canonical definition to state claims against.
-/

/-! ## A206456.P13699908934943766753

`(n+2)*((n+2)^(n+2)-2)`
-/

namespace A206456.P13699908934943766753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * (((n + 2) ^ (n + 2) : ℤ) - 2)

end

end A206456.P13699908934943766753

/-! ## A206456.P4015050324988449779

`(n+2)^(n+3)-Δ[lcm(n+1, n+2)]`
-/

namespace A206456.P4015050324988449779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (n + 1) (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ (n + 3) : ℤ) - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A206456.P4015050324988449779

/-! ## A206456.P15294408668877320428

`A345360(n+2)-(n+2)`
-/

namespace A206456.P15294408668877320428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345360 (n + 2) - (n + 2 : ℤ)

end

end A206456.P15294408668877320428

/-! ## A206456.P7984326929366993649

`A014293(n+2)-(n+3)`
-/

namespace A206456.P7984326929366993649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014293 (n + 2) - (n + 3 : ℤ)

end

end A206456.P7984326929366993649

/-! ## A206456.P6450003597783195838

`A007778(n+2)-2*(n+2)`
-/

namespace A206456.P6450003597783195838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007778 (n + 2) - (2 * (n + 2) : ℤ)

end

end A206456.P6450003597783195838

/-! ## A206456.P11223054512852137009

`(n+2)^(n+3)-A103517(n+1)`
-/

namespace A206456.P11223054512852137009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ (n + 3) : ℤ) - A103517 (n + 1)

end

end A206456.P11223054512852137009

/-! ## A206456.P3379304208030563481

`(n+2)^(n+3)-A004277(n+2)`
-/

namespace A206456.P3379304208030563481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ (n + 3) : ℤ) - A004277 (n + 2)

end

end A206456.P3379304208030563481

/-! ## A206456.P8423573605366089126

`(n+2)^(n+3)-A005843(n+2)`
-/

namespace A206456.P8423573605366089126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ (n + 3) : ℤ) - A005843 (n + 2)

end

end A206456.P8423573605366089126

/-! ## A206456.P17689274810746754574

`(n+2)^(n+3)-A122080(n+2)`
-/

namespace A206456.P17689274810746754574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ (n + 3) : ℤ) - A122080 (n + 2)

end

end A206456.P17689274810746754574

/-! ## A206456.P17557284488299562588

`(n+2)^(n+3)-A163300(n+2)`
-/

namespace A206456.P17557284488299562588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ (n + 3) : ℤ) - A163300 (n + 2)

end

end A206456.P17557284488299562588

/-!
# A206457: Number of 0..n arrays of length n+3 avoiding the consecutive pattern 0..n.

The programs for A206457, there is no canonical definition to state claims against.
-/

/-! ## A206457.P1428716400969841606

`floor(A206459(n+1)/A206461(n+1)*A206459(n+1))`
-/

namespace A206457.P1428716400969841606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A206459 (n + 1) : ℚ) / (A206461 (n + 1) : ℚ) * (A206459 (n + 1) : ℚ)⌋

end

end A206457.P1428716400969841606

/-! ## A206457.P3518804204693170399

`A206455((n+1)²+(n+3)²)`
-/

namespace A206457.P3518804204693170399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206455 ((n + 1) ^ 2 + (n + 3) ^ 2)

end

end A206457.P3518804204693170399

/-! ## A206457.P463811227470734350

`floor(A206458(n+1)²/A206459(n+1))`
-/

namespace A206457.P463811227470734350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A206458 (n + 1) ^ 2 : ℚ) / (A206459 (n + 1) : ℚ)⌋

end

end A206457.P463811227470734350

/-! ## A206457.P11215604455702977116

`floor(A206459(n+1)²/A206461(n+1))`
-/

namespace A206457.P11215604455702977116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A206459 (n + 1) ^ 2 : ℚ) / (A206461 (n + 1) : ℚ)⌋

end

end A206457.P11215604455702977116

/-!
# A206458: Number of 0..n arrays of length n+4 avoiding the consecutive pattern 0..n.

The programs for A206458, there is no canonical definition to state claims against.
-/

/-! ## A206458.P1603306379861634604

`floor(A206457(n+1)/A206456(n+1)*A206457(n+1))`
-/

namespace A206458.P1603306379861634604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A206457 (n + 1) : ℚ) / (A206456 (n + 1) : ℚ) * (A206457 (n + 1) : ℚ)⌋

end

end A206458.P1603306379861634604

/-! ## A206458.P6807253460942692378

`floor(A206459(n+1)/A206460(n+1)*A206459(n+1))`
-/

namespace A206458.P6807253460942692378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A206459 (n + 1) : ℚ) / (A206460 (n + 1) : ℚ) * (A206459 (n + 1) : ℚ)⌋

end

end A206458.P6807253460942692378

/-! ## A206458.P14328031774534099437

`A206455(A152813(n)+12)`
-/

namespace A206458.P14328031774534099437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206455 (A152813 n + 12).toNat

end

end A206458.P14328031774534099437

/-! ## A206458.P15808082096471209022

`floor(A206457(n+1)²/A206456(n+1))`
-/

namespace A206458.P15808082096471209022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A206457 (n + 1) ^ 2 : ℚ) / (A206456 (n + 1) : ℚ)⌋

end

end A206458.P15808082096471209022

/-! ## A206458.P4331343104593496148

`floor(A206459(n+1)²/A206460(n+1))`
-/

namespace A206458.P4331343104593496148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A206459 (n + 1) ^ 2 : ℚ) / (A206460 (n + 1) : ℚ)⌋

end

end A206458.P4331343104593496148

/-!
# A206459: Number of 0..n arrays of length n+5 avoiding the consecutive pattern 0..n.

The programs for A206459, there is no canonical definition to state claims against.
-/

/-! ## A206459.P13570938635386122392

`floor(A206458(n+1)/A206457(n+1)*A206458(n+1))`
-/

namespace A206459.P13570938635386122392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A206458 (n + 1) : ℚ) / (A206457 (n + 1) : ℚ) * (A206458 (n + 1) : ℚ)⌋

end

end A206459.P13570938635386122392

/-! ## A206459.P11169174867809996028

`A206455(A005893(n+3)+1)`
-/

namespace A206459.P11169174867809996028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206455 (A005893 (n + 3) + 1).toNat

end

end A206459.P11169174867809996028

/-! ## A206459.P5996116275016574674

`floor(A206458(n+1)²/A206457(n+1))`
-/

namespace A206459.P5996116275016574674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A206458 (n + 1) ^ 2 : ℚ) / (A206457 (n + 1) : ℚ)⌋

end

end A206459.P5996116275016574674

/-!
# A206460: Number of 0..n arrays of length n+6 avoiding the consecutive pattern 0..n.

The programs for A206460, there is no canonical definition to state claims against.
-/

/-! ## A206460.P6322226005102497548

`floor(A206459(n+1)/A206458(n+1)*A206459(n+1))`
-/

namespace A206460.P6322226005102497548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A206459 (n + 1) : ℚ) / (A206458 (n + 1) : ℚ) * (A206459 (n + 1) : ℚ)⌋

end

end A206460.P6322226005102497548

/-! ## A206460.P12467869503969538058

`A206455(A027379(2*(n+2))+n+10)`
-/

namespace A206460.P12467869503969538058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206455 (A027379 (2 * (n + 2)) + (n + 10 : ℤ)).toNat

end

end A206460.P12467869503969538058

/-! ## A206460.P12787152621769332765

`floor(A206459(n+1)²/A206458(n+1))`
-/

namespace A206460.P12787152621769332765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A206459 (n + 1) ^ 2 : ℚ) / (A206458 (n + 1) : ℚ)⌋

end

end A206460.P12787152621769332765

/-!
# A206461: Number of 0..n arrays of length n+7 avoiding the consecutive pattern 0..n.

The programs for A206461, there is no canonical definition to state claims against.
-/

/-! ## A206461.P15151403480401535994

`floor(A206460(n+1)/A206459(n+1)*A206460(n+1))`
-/

namespace A206461.P15151403480401535994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A206460 (n + 1) : ℚ) / (A206459 (n + 1) : ℚ) * (A206460 (n + 1) : ℚ)⌋

end

end A206461.P15151403480401535994

/-! ## A206461.P12155149768581699633

`A206455(A014105(n+4)-n)`
-/

namespace A206461.P12155149768581699633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206455 (A014105 (n + 4) - (n : ℤ)).toNat

end

end A206461.P12155149768581699633

/-!
# A206462: Primes p such that p + nextprime(p) is a squarefree number (A005117).

The programs for A206462, the canonical program `A206462.P3532272431253020228` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206462 has offset 1).

The definition of A206462 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1413 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A206462.P3532272431253020228

`record[A000040(n+1)*A008966(A001043(n+1))]`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A206462

/-- `record[A000040(n+1)*A008966(A001043(n+1))]` -/
def P3532272431253020228.Spec : Prop :=
  ∀ n, P3532272431253020228.a n = A206462 (n + 1)

theorem P3532272431253020228.correct : P3532272431253020228.Spec := by
  intro n
  simp only [A206462, Nat.add_sub_cancel]

end A206462

/-! ## A206462.P2200593729736465225

`p?[A080323(A001043(n+1))+A006093(n+1)]`
-/

namespace A206462.P2200593729736465225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080323 (A001043 (n + 1)).toNat + A006093 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A206462.P2200593729736465225

namespace A206462

/-- `p?[A080323(A001043(n+1))+A006093(n+1)]` -/
def P2200593729736465225.Spec : Prop :=
  ∀ n, P2200593729736465225.a n = A206462 (n + 1)

end A206462

/-! ## A206462.P17237304732211857091

`A055377(A206329(n+1))`
-/

namespace A206462.P17237304732211857091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055377 (A206329 (n + 1)).toNat

end

end A206462.P17237304732211857091

namespace A206462

/-- `A055377(A206329(n+1))` -/
def P17237304732211857091.Spec : Prop :=
  ∀ n, P17237304732211857091.a n = A206462 (n + 1)

end A206462

/-! ## A206462.P11785510295690851374

`A076272(A206329(n+1)-2)`
-/

namespace A206462.P11785510295690851374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076272 (A206329 (n + 1) - 2).toNat

end

end A206462.P11785510295690851374

namespace A206462

/-- `A076272(A206329(n+1)-2)` -/
def P11785510295690851374.Spec : Prop :=
  ∀ n, P11785510295690851374.a n = A206462 (n + 1)

end A206462

/-! ## A206462.P12711530090045648309

`A064989(A206626(n+1))`
-/

namespace A206462.P12711530090045648309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (A206626 (n + 1)).toNat

end

end A206462.P12711530090045648309

namespace A206462

/-- `A064989(A206626(n+1))` -/
def P12711530090045648309.Spec : Prop :=
  ∀ n, P12711530090045648309.a n = A206462 (n + 1)

end A206462

/-! ## A206462.P15230843816918391618

`A206329(n+1)-A206626(n+1)`
-/

namespace A206462.P15230843816918391618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206329 (n + 1) - A206626 (n + 1)

end

end A206462.P15230843816918391618

namespace A206462

/-- `A206329(n+1)-A206626(n+1)` -/
def P15230843816918391618.Spec : Prop :=
  ∀ n, P15230843816918391618.a n = A206462 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15230843816918391618.correct : P15230843816918391618.Spec := by
  intro n
  simp only [A206462, Nat.add_sub_cancel, A206462.P15230843816918391618.a, A206462.P3532272431253020228.f1, A206462.P3532272431253020228.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001043, A001043.P18269783162673735460.a, A008966, A008966.P18444031257857153223.f1, A008966.P18444031257857153223.a, A206329, A206329.P15733388909450764307.a, A206626, A206626.P17427154198684155407.a, A151800, A151800.P4570031678714564115.a, A007918, A007918.P9623913995348804173.f2, A007918.P9623913995348804173.f1, A007918.P9623913995348804173.a, A008864, A008864.P9177617808325052279.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A206462

/-!
# A206463: G.f. satisfies: A(x*D(-x)) = x where D(x) = g.f. of A014577, the dragon curve sequence.

The programs for A206463, there is no canonical definition to state claims against.
-/

/-! ## A206463.P7057664034424029109

`floor((A032615(A234006(n+2))+2)/2)`
-/

namespace A206463.P7057664034424029109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A032615 (A234006 (n + 2)).toNat + 2 : ℚ) / 2⌋

end

end A206463.P7057664034424029109

/-! ## A206463.P17157354032215765422

`A071969(n)+A050924(A304976(n))`
-/

namespace A206463.P17157354032215765422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071969 n + A050924 (A304976 n).toNat

end

end A206463.P17157354032215765422

/-! ## A206463.P14286513485265019240

`A372531(n+1)+A095190(A074089(n))`
-/

namespace A206463.P14286513485265019240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372531 (n + 1) + A095190 (A074089 n).toNat

end

end A206463.P14286513485265019240

/-! ## A206463.P1233935323425075546

`A372531(n+1)+A282317(A001003(n))`
-/

namespace A206463.P1233935323425075546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372531 (n + 1) + A282317 (A001003 n).toNat

end

end A206463.P1233935323425075546

/-!
# A206464: Number of length-n Catalan-RGS (restricted growth strings) such that the RGS is a valid mixed-radix number in falling factorial basis.

The programs for A206464, there is no canonical definition to state claims against.
-/

/-! ## A206464.P14968405099653612937

`A291680(∑[n+2])`
-/

namespace A206464.P14968405099653612937
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291680 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A206464.P14968405099653612937

/-! ## A206464.P3536657859728522456

`A264869(∑[n]+2)`
-/

namespace A206464.P3536657859728522456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264869 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A206464.P3536657859728522456

/-! ## A206464.P9252388437768519035

`A023190(A227373(n))`
-/

namespace A206464.P9252388437768519035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023190 (A227373 n).toNat

end

end A206464.P9252388437768519035

/-!
# A206465: Number of (n+1)X(n+1) 0..2 arrays with every 2X2 subblock having zero permanent.

The programs for A206465, there is no canonical definition to state claims against.
-/

/-! ## A206465.P9931917518643282032

`A206472(∑[4*n]+1)`
-/

namespace A206465.P9931917518643282032
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206472 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A206465.P9931917518643282032

/-!
# A206466: Number of (n+1) X 3 0..2 arrays with every 2 X 2 subblock having zero permanent.

The programs for A206466, there is no canonical definition to state claims against.
-/

/-! ## A206466.P16129343122869326953

`A225021(n+1)-A204834(n+1)`
-/

namespace A206466.P16129343122869326953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225021 (n + 1) - A204834 (n + 1)

end

end A206466.P16129343122869326953

/-! ## A206466.P12587114745413922824

`A206472(∑[n+1]+2)`
-/

namespace A206466.P12587114745413922824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206472 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A206466.P12587114745413922824

/-!
# A206467: Number of (n+1) X 4 0..2 arrays with every 2 X 2 subblock having zero permanent.

The programs for A206467, there is no canonical definition to state claims against.
-/

/-! ## A206467.P1865354982924267025

`A225022(n+1)-A204835(n+1)`
-/

namespace A206467.P1865354982924267025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225022 (n + 1) - A204835 (n + 1)

end

end A206467.P1865354982924267025

/-! ## A206467.P9606234330723885988

`A206472(∑[n+2]+4)`
-/

namespace A206467.P9606234330723885988
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206472 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A206467.P9606234330723885988

/-!
# A206468: Number of (n+1)X5 0..2 arrays with every 2X2 subblock having zero permanent.

The programs for A206468, there is no canonical definition to state claims against.
-/

/-! ## A206468.P16010142523362017045

`A206472(A055999(n)+10)`
-/

namespace A206468.P16010142523362017045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206472 (A055999 n + 10).toNat

end

end A206468.P16010142523362017045

/-!
# A206469: Number of (n+1)X6 0..2 arrays with every 2X2 subblock having zero permanent.

The programs for A206469, there is no canonical definition to state claims against.
-/

/-! ## A206469.P11652311622003726933

`A206472(A167499(n+3))`
-/

namespace A206469.P11652311622003726933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206472 (A167499 (n + 3)).toNat

end

end A206469.P11652311622003726933

/-! ## A206469.P3300045690363106432

`A206472(A374005(n+1))`
-/

namespace A206469.P3300045690363106432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206472 (A374005 (n + 1)).toNat

end

end A206469.P3300045690363106432

/-!
# A206470: Number of (n+1)X7 0..2 arrays with every 2X2 subblock having zero permanent.

The programs for A206470, there is no canonical definition to state claims against.
-/

/-! ## A206470.P8220540177700599520

`A206472(A056115(n)+21)`
-/

namespace A206470.P8220540177700599520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206472 (A056115 n + 21).toNat

end

end A206470.P8220540177700599520

/-! ## A206470.P892907320929056008

`A206472(A374007(n+1))`
-/

namespace A206470.P892907320929056008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206472 (A374007 (n + 1)).toNat

end

end A206470.P892907320929056008

/-!
# A206471: Number of (n+1)X8 0..2 arrays with every 2X2 subblock having zero permanent.

The programs for A206471, there is no canonical definition to state claims against.
-/

/-! ## A206471.P17772397223436420356

`A206472(A056119(n)+28)`
-/

namespace A206471.P17772397223436420356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206472 (A056119 n + 28).toNat

end

end A206471.P17772397223436420356

/-! ## A206471.P5854839889120897496

`A206472(A374008(n+1))`
-/

namespace A206471.P5854839889120897496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206472 (A374008 (n + 1)).toNat

end

end A206471.P5854839889120897496

/-!
# A206472: T(n,k)=Number of (n+1)X(k+1) 0..2 arrays with every 2X2 subblock having zero permanent.

The programs for A206472, there is no canonical definition to state claims against.
-/

/-! ## A206472.P6595445681258683027

`A225027(n+1)-A204840(n+1)`
-/

namespace A206472.P6595445681258683027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225027 (n + 1) - A204840 (n + 1)

end

end A206472.P6595445681258683027

/-!
# A206474: Riordan array ((1+x-x^2)/(1-x^2), x/(1-x^2)).

The programs for A206474, the canonical program `A206474.P7594587179205729304` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206474 has offset 0).

The definition of A206474 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206474.P7594587179205729304

`T(n-1,k-1)+T(n-2,k)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=0`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206474

/-- `T(n-1,k-1)+T(n-2,k)` -/
def P7594587179205729304.Spec : Prop :=
  ∀ n, (P7594587179205729304.a n : ℤ) = A206474 n

theorem P7594587179205729304.correct : P7594587179205729304.Spec := by
  intro n
  simp only [A206474]

end A206474

/-! ## A206474.P13697624405343297829

`gcd(Δ[T(n-1,k-1)-T(n-2,k)], C(2, n))` with `a(0)=-1, a(1)=0, a(2)=1, a(3)=0`
-/

namespace A206474.P13697624405343297829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1, 0, 1, 0] fun n f1 =>
  SequenceMachineLib.triUpLeft f1 n - SequenceMachineLib.triUp2 f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (Nat.choose 2 n : ℤ)

end

end A206474.P13697624405343297829

namespace A206474

/-- `gcd(Δ[T(n-1,k-1)-T(n-2,k)], C(2, n))` -/
def P13697624405343297829.Spec : Prop :=
  ∀ n, (P13697624405343297829.a n : ℤ) = A206474 n

end A206474

/-! ## A206474.P8402992463042945898

`abs(A185331(n))`
-/

namespace A206474.P8402992463042945898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A185331 n|

end

end A206474.P8402992463042945898

namespace A206474

/-- `abs(A185331(n))` -/
def P8402992463042945898.Spec : Prop :=
  ∀ n, P8402992463042945898.a n = A206474 n

end A206474

/-! ## A206474.P6177206307592366967

`A134513(n)-T(n-1,k+1)` with `a(0)=1`
-/

namespace A206474.P6177206307592366967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A134513 n - SequenceMachineLib.triUpRight a n

end

end A206474.P6177206307592366967

namespace A206474

/-- `A134513(n)-T(n-1,k+1)` -/
def P6177206307592366967.Spec : Prop :=
  ∀ n, P6177206307592366967.a n = A206474 n

end A206474

/-! ## A206474.P5948616319015865377

`gcd(A000038(n), A185331(n))`
-/

namespace A206474.P5948616319015865377
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A185331 n)

end

end A206474.P5948616319015865377

namespace A206474

/-- `gcd(A000038(n), A185331(n))` -/
def P5948616319015865377.Spec : Prop :=
  ∀ n, (P5948616319015865377.a n : ℤ) = A206474 n

end A206474

/-! ## A206474.P3137240739341262959

`lcm(A020985(n), A185331(n))`
-/

namespace A206474.P3137240739341262959
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A185331 n)

end

end A206474.P3137240739341262959

namespace A206474

/-- `lcm(A020985(n), A185331(n))` -/
def P3137240739341262959.Spec : Prop :=
  ∀ n, (P3137240739341262959.a n : ℤ) = A206474 n

end A206474

/-! ## A206474.P9447457414559787177

`lcm(A185331(n)*A209615(n+1), A209615(n+1))`
-/

namespace A206474.P9447457414559787177
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A185331 n * A209615 (n + 1)) (A209615 (n + 1))

end

end A206474.P9447457414559787177

namespace A206474

/-- `lcm(A185331(n)*A209615(n+1), A209615(n+1))` -/
def P9447457414559787177.Spec : Prop :=
  ∀ n, (P9447457414559787177.a n : ℤ) = A206474 n

end A206474

/-! ## A206474.P8276178685922016821

`∑{d}[A185331(n), A000010(#)]`
-/

namespace A206474.P8276178685922016821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185331 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000010 d

end

end A206474.P8276178685922016821

namespace A206474

/-- `∑{d}[A185331(n), A000010(#)]` -/
def P8276178685922016821.Spec : Prop :=
  ∀ n, P8276178685922016821.a n = A206474 n

end A206474

/-! ## A206474.P992683611922475561

`A056926(A185331(n)²)`
-/

namespace A206474.P992683611922475561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (A185331 n ^ 2).toNat

end

end A206474.P992683611922475561

namespace A206474

/-- `A056926(A185331(n)²)` -/
def P992683611922475561.Spec : Prop :=
  ∀ n, P992683611922475561.a n = A206474 n

end A206474

/-! ## A206474.P11116146822463936733

`A018851(A185331(n)²)`
-/

namespace A206474.P11116146822463936733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018851 (A185331 n ^ 2).toNat

end

end A206474.P11116146822463936733

namespace A206474

/-- `A018851(A185331(n)²)` -/
def P11116146822463936733.Spec : Prop :=
  ∀ n, P11116146822463936733.a n = A206474 n

end A206474

/-! ## A206474.P14323148379830722622

`A000196(A185331(n)²)`
-/

namespace A206474.P14323148379830722622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A185331 n ^ 2).toNat

end

end A206474.P14323148379830722622

namespace A206474

/-- `A000196(A185331(n)²)` -/
def P14323148379830722622.Spec : Prop :=
  ∀ n, P14323148379830722622.a n = A206474 n

end A206474

/-! ## A206474.P274862871052180764

`A037213(A185331(n)²)`
-/

namespace A206474.P274862871052180764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037213 (A185331 n ^ 2).toNat

end

end A206474.P274862871052180764

namespace A206474

/-- `A037213(A185331(n)²)` -/
def P274862871052180764.Spec : Prop :=
  ∀ n, P274862871052180764.a n = A206474 n

end A206474

/-! ## A206474.P2613078242713486276

`A038690(A185331(n)²)`
-/

namespace A206474.P2613078242713486276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038690 (A185331 n ^ 2).toNat

end

end A206474.P2613078242713486276

namespace A206474

/-- `A038690(A185331(n)²)` -/
def P2613078242713486276.Spec : Prop :=
  ∀ n, P2613078242713486276.a n = A206474 n

end A206474

/-!
# A206475: First differences of A206369.

The programs for A206475, the canonical program `A206475.P1877464860005906929` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206475 has offset 1).

The definition of A206475 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206475.P1877464860005906929

`A206369(n+2)-A206369(n+1)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A206475

/-- `A206369(n+2)-A206369(n+1)` -/
def P1877464860005906929.Spec : Prop :=
  ∀ n, P1877464860005906929.a n = A206475 (n + 1)

theorem P1877464860005906929.correct : P1877464860005906929.Spec := by
  intro n
  simp only [A206475, Nat.add_sub_cancel]

end A206475

/-! ## A206475.P16538755991043773722

`Δ[abs(∑{d}[n+1, A061019(#)])]`
-/

namespace A206475.P16538755991043773722
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ d ∈ Nat.divisors (f2 n), A061019 d|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206475.P16538755991043773722

namespace A206475

/-- `Δ[abs(∑{d}[n+1, A061019(#)])]` -/
def P16538755991043773722.Spec : Prop :=
  ∀ n, P16538755991043773722.a n = A206475 (n + 1)

end A206475

/-! ## A206475.P1478807867159213357

`Δ[abs(A344440(n+1)-1-n)]`
-/

namespace A206475.P1478807867159213357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A344440 (n + 1) - 1 - (n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206475.P1478807867159213357

namespace A206475

/-- `Δ[abs(A344440(n+1)-1-n)]` -/
def P1478807867159213357.Spec : Prop :=
  ∀ n, P1478807867159213357.a n = A206475 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1478807867159213357.correct : P1478807867159213357.Spec := by
  intro n
  simp only [A206475, Nat.add_sub_cancel, A206475.P1478807867159213357.f1, A206475.P1478807867159213357.a, A206475.P1877464860005906929.a, A206369, A206369.P2534442500048428716.a, A344440, A344440.P3915427148233125311.a, A061020, A061020.P12638060660583157143.f1, A061020.P12638060660583157143.a, A007913, A007913.P8131970495124731496.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A206475

/-! ## A206475.P4265596703684998267

`Δ[A345061(n+1)*A345063(n+1)]`
-/

namespace A206475.P4265596703684998267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345061 (n + 1) * A345063 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206475.P4265596703684998267

namespace A206475

/-- `Δ[A345061(n+1)*A345063(n+1)]` -/
def P4265596703684998267.Spec : Prop :=
  ∀ n, P4265596703684998267.a n = A206475 (n + 1)

end A206475

/-! ## A206475.P3810432155544752117

`Δ[abs(A318676(n+1)-A318677(n+1))]`
-/

namespace A206475.P3810432155544752117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A318676 (n + 1) - A318677 (n + 1)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206475.P3810432155544752117

namespace A206475

/-- `Δ[abs(A318676(n+1)-A318677(n+1))]` -/
def P3810432155544752117.Spec : Prop :=
  ∀ n, P3810432155544752117.a n = A206475 (n + 1)

end A206475

/-! ## A206475.P9098582303005950299

`1-Δ[∑{d}[n+1, A000010(#)*A049240((n+1)/#)]]`
-/

namespace A206475.P9098582303005950299
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A000010 d * A049240 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f1 (n + 1) - f1 n)

end

end A206475.P9098582303005950299

namespace A206475

/-- `1-Δ[∑{d}[n+1, A000010(#)*A049240((n+1)/#)]]` -/
def P9098582303005950299.Spec : Prop :=
  ∀ n, P9098582303005950299.a n = A206475 (n + 1)

end A206475

/-! ## A206475.P9232433721705641888

`Δ[A345061(n+1)*A345062(n+1)-A345060(n+1)]`
-/

namespace A206475.P9232433721705641888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345061 (n + 1) * A345062 (n + 1) - A345060 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206475.P9232433721705641888

namespace A206475

/-- `Δ[A345061(n+1)*A345062(n+1)-A345060(n+1)]` -/
def P9232433721705641888.Spec : Prop :=
  ∀ n, P9232433721705641888.a n = A206475 (n + 1)

end A206475

/-! ## A206475.P10284714956966451406

`Δ[A206369(1+n)]`
-/

namespace A206475.P10284714956966451406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206369 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206475.P10284714956966451406

namespace A206475

/-- `Δ[A206369(1+n)]` -/
def P10284714956966451406.Spec : Prop :=
  ∀ n, P10284714956966451406.a n = A206475 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P10284714956966451406.correct : P10284714956966451406.Spec := by
  intro n
  simp only [A206475, Nat.add_sub_cancel, A206475.P10284714956966451406.f1, A206475.P10284714956966451406.a, A206475.P1877464860005906929.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A206475

/-! ## A206475.P537882883298868324

`Δ[abs(A061020(1+n))]`
-/

namespace A206475.P537882883298868324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A061020 (1 + n)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206475.P537882883298868324

namespace A206475

/-- `Δ[abs(A061020(1+n))]` -/
def P537882883298868324.Spec : Prop :=
  ∀ n, P537882883298868324.a n = A206475 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P537882883298868324.correct : P537882883298868324.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206475] [A206475.P537882883298868324.f1, A206475.P537882883298868324.a, A206475.P1877464860005906929.a] [A061020, A061020.P12638060660583157143.f1, A061020.P12638060660583157143.a, A206369, A206369.P2534442500048428716.a, A007913, A007913.P8131970495124731496.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A206475

/-! ## A206475.P12247076601010175065

`1-Δ[A344439(n+1)]`
-/

namespace A206475.P12247076601010175065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344439 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f1 (n + 1) - f1 n)

end

end A206475.P12247076601010175065

namespace A206475

/-- `1-Δ[A344439(n+1)]` -/
def P12247076601010175065.Spec : Prop :=
  ∀ n, P12247076601010175065.a n = A206475 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12247076601010175065.correct : P12247076601010175065.Spec := by
  intro n
  simp only [A206475, Nat.add_sub_cancel, A206475.P12247076601010175065.f1, A206475.P12247076601010175065.a, A206475.P1877464860005906929.a, A206369, A206369.P2534442500048428716.a, A344439, A344439.P15144765631107196480.a, A061020, A061020.P12638060660583157143.f1, A061020.P12638060660583157143.a, A007913, A007913.P8131970495124731496.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A206475

/-! ## A206475.P232537652411073912

`Δ[abs(∑{d}[n+1, #*A008836(#)])]`
-/

namespace A206475.P232537652411073912
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ d ∈ Nat.divisors (f2 n), (d : ℤ) * A008836 d|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206475.P232537652411073912

namespace A206475

/-- `Δ[abs(∑{d}[n+1, #*A008836(#)])]` -/
def P232537652411073912.Spec : Prop :=
  ∀ n, P232537652411073912.a n = A206475 (n + 1)

end A206475

/-! ## A206475.P299835259147508446

`Δ[A071324(n+1)-A345060(n+1)]`
-/

namespace A206475.P299835259147508446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071324 (n + 1) - A345060 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206475.P299835259147508446

namespace A206475

/-- `Δ[A071324(n+1)-A345060(n+1)]` -/
def P299835259147508446.Spec : Prop :=
  ∀ n, P299835259147508446.a n = A206475 (n + 1)

end A206475

/-! ## A206475.P1874667108667911734

`Δ[A008836(n+1)*A061020(n+1)]`
-/

namespace A206475.P1874667108667911734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (n + 1) * A061020 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206475.P1874667108667911734

namespace A206475

/-- `Δ[A008836(n+1)*A061020(n+1)]` -/
def P1874667108667911734.Spec : Prop :=
  ∀ n, P1874667108667911734.a n = A206475 (n + 1)

end A206475

/-!
# A206479: Number of terms common to the binary expansions of m and n; a matrix by antidiagonals.

The programs for A206479, the canonical program `A206479.P7605621118920158083` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206479 has offset 1).

The definition of A206479 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A206479.P7605621118920158083

`A000120(and(1-C(∑[char[∑[n]]], 2)+n, C(comp[∑[n]]-n, 2)-n))`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A206479

/-- `A000120(and(1-C(∑[char[∑[n]]], 2)+n, C(comp[∑[n]]-n, 2)-n))` -/
def P7605621118920158083.Spec : Prop :=
  ∀ n, P7605621118920158083.a n = A206479 (n + 1)

theorem P7605621118920158083.correct : P7605621118920158083.Spec := by
  intro n
  simp only [A206479, Nat.add_sub_cancel]

end A206479

/-! ## A206479.P8985429762589438784

`A086342(A003985(n+1)^A129344(n+1))`
-/

namespace A206479.P8985429762589438784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086342 (SequenceMachineLib.roundAway ((A003985 (n + 1) : ℚ) ^ (A129344 (n + 1) : ℤ))).toNat

end

end A206479.P8985429762589438784

namespace A206479

/-- `A086342(A003985(n+1)^A129344(n+1))` -/
def P8985429762589438784.Spec : Prop :=
  ∀ n, P8985429762589438784.a n = A206479 (n + 1)

end A206479

/-! ## A206479.P4324436505854886646

`A086342(A003985(n+1)^A066099(n+1))`
-/

namespace A206479.P4324436505854886646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086342 (SequenceMachineLib.roundAway ((A003985 (n + 1) : ℚ) ^ (A066099 (n + 1) : ℤ))).toNat

end

end A206479.P4324436505854886646

namespace A206479

/-- `A086342(A003985(n+1)^A066099(n+1))` -/
def P4324436505854886646.Spec : Prop :=
  ∀ n, P4324436505854886646.a n = A206479 (n + 1)

end A206479

/-! ## A206479.P6339050552420969803

`A086342(A003985(n+1)^A334297(n))`
-/

namespace A206479.P6339050552420969803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086342 (SequenceMachineLib.roundAway ((A003985 (n + 1) : ℚ) ^ (A334297 n : ℤ))).toNat

end

end A206479.P6339050552420969803

namespace A206479

/-- `A086342(A003985(n+1)^A334297(n))` -/
def P6339050552420969803.Spec : Prop :=
  ∀ n, P6339050552420969803.a n = A206479 (n + 1)

end A206479

/-! ## A206479.P9912708212453475286

`A034178(A208322(n+1))`
-/

namespace A206479.P9912708212453475286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034178 (A208322 (n + 1)).toNat

end

end A206479.P9912708212453475286

namespace A206479

/-- `A034178(A208322(n+1))` -/
def P9912708212453475286.Spec : Prop :=
  ∀ n, P9912708212453475286.a n = A206479 (n + 1)

end A206479

/-!
# A206481: a(n) + a(n+2) = n^3.

The programs for A206481, the canonical program `A206481.P17054981964839191` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206481 has offset 1).

The definition of A206481 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206481.P17054981964839191

`(n-1)^3-a(n-2)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206481

/-- `(n-1)^3-a(n-2)` -/
def P17054981964839191.Spec : Prop :=
  ∀ n, P17054981964839191.a n = A206481 (n + 1)

theorem P17054981964839191.correct : P17054981964839191.Spec := by
  intro n
  simp only [A206481, Nat.add_sub_cancel]

end A206481

/-! ## A206481.P13623119706315335834

`ogf((x-3x^2+10x^3-3x^4+x^5)/(1-4x+7x^2-8x^3+7x^4-4x^5+x^6))`
-/

namespace A206481.P13623119706315335834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -3, 10, -3, 1] [1, -4, 7, -8, 7, -4, 1] n

end

end A206481.P13623119706315335834

namespace A206481

/-- `ogf((x-3x^2+10x^3-3x^4+x^5)/(1-4x+7x^2-8x^3+7x^4-4x^5+x^6))` -/
def P13623119706315335834.Spec : Prop :=
  ∀ n, P13623119706315335834.a n = A206481 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13623119706315335834.correct : P13623119706315335834.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206481, Nat.add_sub_cancel, A206481.P13623119706315335834.a, A206481.P17054981964839191.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A206481

/-! ## A206481.P836670040201882862

`1/2*((n-2)*(n+1)²-4*cos(π*(n+1)/2)+2)`
-/

namespace A206481.P836670040201882862
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((1 : ℚ) / 2 : ℝ) * ((((n : ℤ) - 2) * ((n + 1) ^ 2 : ℤ) : ℝ) - 4 * Real.cos (Real.pi * (n + 1 : ℝ) / 2) + 2)

end

end A206481.P836670040201882862

namespace A206481

/-- `1/2*((n-2)*(n+1)²-4*cos(π*(n+1)/2)+2)` -/
def P836670040201882862.Spec : Prop :=
  ∀ n, P836670040201882862.a n = (A206481 (n + 1) : ℝ)

end A206481

/-! ## A206481.P12406517097804663229

`floor((n-1)*(1-n)²-a(n-2))` with `a(0)=0, a(1)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A206481.P12406517097804663229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  ((n : ℤ) - 1) * (1 - (n : ℤ)) ^ 2 - a (n - 2)

end

end A206481.P12406517097804663229

namespace A206481

/-- `floor((n-1)*(1-n)²-a(n-2))` -/
def P12406517097804663229.Spec : Prop :=
  ∀ n, P12406517097804663229.a n = A206481 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P12406517097804663229.correct : P12406517097804663229.Spec := by
  intro n
  simp only [A206481, Nat.add_sub_cancel, A206481.P12406517097804663229.a, A206481.P17054981964839191.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A206481

/-! ## A206481.P9941089464156646666

`A006003(n)-∑[and(2, n)²]`
-/

namespace A206481.P9941089464156646666
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006003 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A206481.P9941089464156646666

namespace A206481

/-- `A006003(n)-∑[and(2, n)²]` -/
def P9941089464156646666.Spec : Prop :=
  ∀ n, P9941089464156646666.a n = A206481 (n + 1)

end A206481

/-! ## A206481.P3711723999410441651

`n-1+A007531(n)-a(n-2)` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A206481.P3711723999410441651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  (n : ℤ) - 1 + (A007531 n - a (n - 2))

end

end A206481.P3711723999410441651

namespace A206481

/-- `n-1+A007531(n)-a(n-2)` -/
def P3711723999410441651.Spec : Prop :=
  ∀ n, P3711723999410441651.a n = A206481 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3711723999410441651.correct : P3711723999410441651.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206481] [A206481.P3711723999410441651.a, A206481.P17054981964839191.a] [A007531, A007531.P15538264737483534371.a]

end A206481

/-! ## A206481.P7580112654232105020

`A004525(n)+∑[6*A011848(n)]`
-/

namespace A206481.P7580112654232105020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A011848 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206481.P7580112654232105020

namespace A206481

/-- `A004525(n)+∑[6*A011848(n)]` -/
def P7580112654232105020.Spec : Prop :=
  ∀ n, P7580112654232105020.a n = A206481 (n + 1)

end A206481

/-! ## A206481.P15663788537123078256

`Δ[A107386(C(n, 2))]`
-/

namespace A206481.P15663788537123078256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107386 (Nat.choose n 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206481.P15663788537123078256

namespace A206481

/-- `Δ[A107386(C(n, 2))]` -/
def P15663788537123078256.Spec : Prop :=
  ∀ n, P15663788537123078256.a n = A206481 (n + 1)

end A206481

/-! ## A206481.P7816912263713347083

`Δ[A107386(∑[n]-n)]`
-/

namespace A206481.P7816912263713347083
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107386 (∑ j ∈ Finset.range (n + 1), f2 j - n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206481.P7816912263713347083

namespace A206481

/-- `Δ[A107386(∑[n]-n)]` -/
def P7816912263713347083.Spec : Prop :=
  ∀ n, P7816912263713347083.a n = A206481 (n + 1)

end A206481

/-!
# A206482: Primes prime(k) such that prime(k) <= 2^(prime(k+1)-prime(k)) < prime(k+1).

The programs for A206482, there is no canonical definition to state claims against.
-/

/-! ## A206482.P17372606294091389662

`A000040(A208456(n+1))`
-/

namespace A206482.P17372606294091389662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A208456 (n + 1)).toNat

end

end A206482.P17372606294091389662

/-! ## A206482.P11231284170532717870

`filter[A104080(n)-n, A010051(#)]`
-/

namespace A206482.P11231284170532717870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104080 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A206482.P11231284170532717870

/-!
# A206483: The matching number of the rooted tree having Matula-Goebel number n.

The programs for A206483, there is no canonical definition to state claims against.
-/

/-! ## A206483.P9731519805136352164

`A061775(n+1)-A212625(n+1)`
-/

namespace A206483.P9731519805136352164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061775 (n + 1) - A212625 (n + 1)

end

end A206483.P9731519805136352164

/-! ## A206483.P17977538316053580678

`Δ[A325544(n)]+1-A212625(n+1)`
-/

namespace A206483.P17977538316053580678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325544 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1 - A212625 (n + 1)

end

end A206483.P17977538316053580678

/-! ## A206483.P16991258184843786986

`A196050(n+1)+1-A212625(n+1)`
-/

namespace A206483.P16991258184843786986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196050 (n + 1) + (1 - A212625 (n + 1))

end

end A206483.P16991258184843786986

/-! ## A206483.P8393337690051360898

`A061775(2*(n+1))%(A212625(n+1)+1)`
-/

namespace A206483.P8393337690051360898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A061775 (2 * (n + 1))) (A212625 (n + 1) + 1)

end

end A206483.P8393337690051360898

/-! ## A206483.P18411276932995503620

`∑{e}[A324922(n+1), #]+1-A212625(n+1)`
-/

namespace A206483.P18411276932995503620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324922 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p + 1 : ℕ) : ℤ) - A212625 (n + 1)

end

end A206483.P18411276932995503620

/-! ## A206483.P7680057879880905111

`A196050(Δ[A007504(n)])-A212625(n+1)`
-/

namespace A206483.P7680057879880905111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196050 (f1 (n + 1) - f1 n).toNat - A212625 (n + 1)

end

end A206483.P7680057879880905111

/-! ## A206483.P9688633149154652183

`A196050(A000040(n+1))-A212625(n+1)`
-/

namespace A206483.P9688633149154652183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196050 (A000040 (n + 1)).toNat - A212625 (n + 1)

end

end A206483.P9688633149154652183

/-! ## A206483.P5280486015588546974

`A005496(A196050(n+1))-A212625(n+1)`
-/

namespace A206483.P5280486015588546974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005496 (A196050 (n + 1)).toNat - A212625 (n + 1)

end

end A206483.P5280486015588546974

/-! ## A206483.P1541539727195367731

`A196050(A317440(n+1))-A212625(n+1)`
-/

namespace A206483.P1541539727195367731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196050 (A317440 (n + 1)).toNat - A212625 (n + 1)

end

end A206483.P1541539727195367731

/-! ## A206483.P10658669114881604658

`A001222(A324922(n+1))+1-A212625(n+1)`
-/

namespace A206483.P10658669114881604658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A324922 (n + 1)).toNat + (1 - A212625 (n + 1))

end

end A206483.P10658669114881604658

/-!
# A206484: Numerator of the complexity index B of the path graph on n vertices (n>=2).

The programs for A206484, there is no canonical definition to state claims against.
-/

/-! ## A206484.P9897559927412906794

`A268674(A268668(n)*A268670(2*(n+1)))`
-/

namespace A206484.P9897559927412906794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268674 (A268668 n * A268670 (2 * (n + 1))).toNat

end

end A206484.P9897559927412906794

/-!
# A206485: Denominator of the complexity index B of the path graph on n vertices (n>=2).

The programs for A206485, there is no canonical definition to state claims against.
-/

/-! ## A206485.P5194986871639740894

`A165342(A107868(n)*A107884(n))`
-/

namespace A206485.P5194986871639740894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165342 (A107868 n * A107884 n).toNat

end

end A206485.P5194986871639740894

/-!
# A206487: Number of ordered trees isomorphic (as rooted trees) to the rooted tree having Matula number n.

The programs for A206487, the canonical program `A206487.P3818851937478815670` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206487 has offset 1).

The definition of A206487 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 160 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A206487.P3818851937478815670

`a(A252735(n+1))*A008480(n+1)` with `a(0)=1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A206487

/-- `a(A252735(n+1))*A008480(n+1)` -/
def P3818851937478815670.Spec : Prop :=
  ∀ n, P3818851937478815670.a n = A206487 (n + 1)

theorem P3818851937478815670.correct : P3818851937478815670.Spec := by
  intro n
  simp only [A206487, Nat.add_sub_cancel]

end A206487

/-! ## A206487.P14512819146474451296

`floor(sqrt(A321649(3*n+4)))*A008480(n+1)`
-/

namespace A206487.P14512819146474451296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A321649 (3 * n + 4)) * A008480 (n + 1)

end

end A206487.P14512819146474451296

namespace A206487

/-- `floor(sqrt(A321649(3*n+4)))*A008480(n+1)` -/
def P14512819146474451296.Spec : Prop :=
  ∀ n, P14512819146474451296.a n = A206487 (n + 1)

end A206487

/-! ## A206487.P15636965168591704637

`A179926(n+1)+A025465(A236405(n))`
-/

namespace A206487.P15636965168591704637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179926 (n + 1) + A025465 (A236405 n).toNat

end

end A206487.P15636965168591704637

namespace A206487

/-- `A179926(n+1)+A025465(A236405(n))` -/
def P15636965168591704637.Spec : Prop :=
  ∀ n, P15636965168591704637.a n = A206487 (n + 1)

end A206487

/-! ## A206487.P7549380482559420410

`A008480(A363487(3*(n+1)))*A008480(n+1)`
-/

namespace A206487.P7549380482559420410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (A363487 (3 * (n + 1))).toNat * A008480 (n + 1)

end

end A206487.P7549380482559420410

namespace A206487

/-- `A008480(A363487(3*(n+1)))*A008480(n+1)` -/
def P7549380482559420410.Spec : Prop :=
  ∀ n, P7549380482559420410.a n = A206487 (n + 1)

end A206487

/-! ## A206487.P12333792605207008037

`A008480(A367587(3*(n+1)))*A008480(n+1)`
-/

namespace A206487.P12333792605207008037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008480 (A367587 (3 * (n + 1))).toNat * A008480 (n + 1)

end

end A206487.P12333792605207008037

namespace A206487

/-- `A008480(A367587(3*(n+1)))*A008480(n+1)` -/
def P12333792605207008037.Spec : Prop :=
  ∀ n, P12333792605207008037.a n = A206487 (n + 1)

end A206487

/-!
# A206488: The determinant of the distance matrix of the rooted tree having Matula number n.

The programs for A206488, there is no canonical definition to state claims against.
-/

/-! ## A206488.P9867978712855264155

`A085750(A061775(n+1))`
-/

namespace A206488.P9867978712855264155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085750 (A061775 (n + 1)).toNat

end

end A206488.P9867978712855264155

/-! ## A206488.P13837312352558088917

`A085750(A227568(2*(n+2)))%A360622(2*n)`
-/

namespace A206488.P13837312352558088917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A085750 (A227568 (2 * (n + 2))).toNat) (A360622 (2 * n))

end

end A206488.P13837312352558088917

/-!
# A206493: Product, over all vertices v of the rooted tree with Matula-Goebel number n, of the number of vertices in the subtree with root v.

The programs for A206493, there is no canonical definition to state claims against.
-/

/-! ## A206493.P10662878882632649473

`A061775(1+n)!/A206494(n+1)`
-/

namespace A206493.P10662878882632649473
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A061775 (1 + n)).toNat : ℚ) / (A206494 (n + 1) : ℚ)

end

end A206493.P10662878882632649473

/-! ## A206493.P15732862604054714821

`(Δ[A325544(n)]+1)!/A206494(n+1)`
-/

namespace A206493.P15732862604054714821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325544 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (f1 (n + 1) - f1 n + 1).toNat : ℚ) / (A206494 (n + 1) : ℚ)

end

end A206493.P15732862604054714821

/-! ## A206493.P7522575275191822466

`(A196050(n+1)+1)!/A206494(n+1)`
-/

namespace A206493.P7522575275191822466
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A196050 (n + 1) + 1).toNat : ℚ) / (A206494 (n + 1) : ℚ)

end

end A206493.P7522575275191822466

/-! ## A206493.P6148200965399261473

`∑{e}[A324922(2*(n+1)), #]!/A206494(n+1)`
-/

namespace A206493.P6148200965399261473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324922 (2 * (n + 1))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p) : ℚ) / (A206494 (n + 1) : ℚ)

end

end A206493.P6148200965399261473

/-! ## A206493.P3602415880560675095

`A196050(A103517(n))!/A206494(n+1)`
-/

namespace A206493.P3602415880560675095
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A196050 (A103517 n).toNat).toNat : ℚ) / (A206494 (n + 1) : ℚ)

end

end A206493.P3602415880560675095

/-! ## A206493.P18384431958664643089

`A005496(A196050(n+1))!/A206494(n+1)`
-/

namespace A206493.P18384431958664643089
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A005496 (A196050 (n + 1)).toNat).toNat : ℚ) / (A206494 (n + 1) : ℚ)

end

end A206493.P18384431958664643089

/-! ## A206493.P9823696605883424972

`A196050(A317440(n+1))!/A206494(n+1)`
-/

namespace A206493.P9823696605883424972
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A196050 (A317440 (n + 1)).toNat).toNat : ℚ) / (A206494 (n + 1) : ℚ)

end

end A206493.P9823696605883424972

/-! ## A206493.P14074222148331423203

`(A001222(A324922(n+1))+1)!/A206494(n+1)`
-/

namespace A206493.P14074222148331423203
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A001222 (A324922 (n + 1)).toNat + 1).toNat : ℚ) / (A206494 (n + 1) : ℚ)

end

end A206493.P14074222148331423203

/-! ## A206493.P637526635208248518

`A061775(n+1)!/(A206496(n+1)*A206497(n+1))`
-/

namespace A206493.P637526635208248518
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A061775 (n + 1)).toNat : ℚ) / (A206496 (n + 1) * A206497 (n + 1) : ℚ)

end

end A206493.P637526635208248518

/-! ## A206493.P9838617861820498710

`A196050(A317440(n+1))!/(A206496(n+1)*A206497(n+1))`
-/

namespace A206493.P9838617861820498710
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A196050 (A317440 (n + 1)).toNat).toNat : ℚ) / (A206496 (n + 1) * A206497 (n + 1) : ℚ)

end

end A206493.P9838617861820498710

/-!
# A206494: Number of ways to take apart the rooted tree corresponding to the Matula-Goebel number n by sequentially removing terminal edges.

The programs for A206494, there is no canonical definition to state claims against.
-/

/-! ## A206494.P16476675867726106256

`A206496(n+1)*A206497(n+1)`
-/

namespace A206494.P16476675867726106256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206496 (n + 1) * A206497 (n + 1)

end

end A206494.P16476675867726106256

/-! ## A206494.P11115157156133917125

`A061775(1+n)!/A206493(n+1)`
-/

namespace A206494.P11115157156133917125
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A061775 (1 + n)).toNat : ℚ) / (A206493 (n + 1) : ℚ)

end

end A206494.P11115157156133917125

/-! ## A206494.P15583915364933080559

`(A196050(n+1)+1)!/A206493(n+1)`
-/

namespace A206494.P15583915364933080559
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A196050 (n + 1) + 1).toNat : ℚ) / (A206493 (n + 1) : ℚ)

end

end A206494.P15583915364933080559

/-! ## A206494.P12074129611818745391

`∑{e}[A324922(2*(n+1)), #]!/A206493(n+1)`
-/

namespace A206494.P12074129611818745391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324922 (2 * (n + 1))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p) : ℚ) / (A206493 (n + 1) : ℚ)

end

end A206494.P12074129611818745391

/-! ## A206494.P6211249571373026127

`A196050(A103517(n))!/A206493(n+1)`
-/

namespace A206494.P6211249571373026127
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A196050 (A103517 n).toNat).toNat : ℚ) / (A206493 (n + 1) : ℚ)

end

end A206494.P6211249571373026127

/-! ## A206494.P4139532240520068942

`A005496(A196050(n+1))!/A206493(n+1)`
-/

namespace A206494.P4139532240520068942
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A005496 (A196050 (n + 1)).toNat).toNat : ℚ) / (A206493 (n + 1) : ℚ)

end

end A206494.P4139532240520068942

/-! ## A206494.P11392684578660146756

`A196050(A317440(n+1))!/A206493(n+1)`
-/

namespace A206494.P11392684578660146756
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A196050 (A317440 (n + 1)).toNat).toNat : ℚ) / (A206493 (n + 1) : ℚ)

end

end A206494.P11392684578660146756

/-! ## A206494.P15566554940533701924

`(A001222(A324922(n+1))+1)!/A206493(n+1)`
-/

namespace A206494.P15566554940533701924
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A001222 (A324922 (n + 1)).toNat + 1).toNat : ℚ) / (A206493 (n + 1) : ℚ)

end

end A206494.P15566554940533701924

/-!
# A206496: The Connes-Moscovici weight of the rooted tree with Matula-Goebel number n. It is defined as the number of ways to build up the rooted tree from the one-vertex tree by adding successively edges to the existing vertices.

The programs for A206496, there is no canonical definition to state claims against.
-/

/-! ## A206496.P5896330061030402032

`A206494(n+1)/A206497(n+1)`
-/

namespace A206496.P5896330061030402032
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A206494 (n + 1) : ℚ) / (A206497 (n + 1) : ℚ)

end

end A206496.P5896330061030402032

/-! ## A206496.P534005263574249176

`floor(A061775(n+1)!/A206493(n+1))/A206497(n+1)`
-/

namespace A206496.P534005263574249176
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊(Nat.factorial (A061775 (n + 1)).toNat : ℚ) / (A206493 (n + 1) : ℚ)⌋ : ℚ) / (A206497 (n + 1) : ℚ)

end

end A206496.P534005263574249176

/-! ## A206496.P2369816609746568089

`floor((A196050(n+1)+1)!/A206493(n+1))/A206497(n+1)`
-/

namespace A206496.P2369816609746568089
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊(Nat.factorial (A196050 (n + 1) + 1).toNat : ℚ) / (A206493 (n + 1) : ℚ)⌋ : ℚ) / (A206497 (n + 1) : ℚ)

end

end A206496.P2369816609746568089

/-! ## A206496.P16485221075414880854

`A028310(A061775(n+1)!/A206493(n+1))/A206497(n+1)`
-/

namespace A206496.P16485221075414880854
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028310 (SequenceMachineLib.roundAway ((Nat.factorial (A061775 (n + 1)).toNat : ℚ) / (A206493 (n + 1) : ℚ))).toNat : ℚ) / (A206497 (n + 1) : ℚ)

end

end A206496.P16485221075414880854

/-! ## A206496.P3621088131452472415

`1/A206497(n+1)*A196050(A103517(n))!/A206493(n+1)`
-/

namespace A206496.P3621088131452472415
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A206497 (n + 1) : ℚ) * ((Nat.factorial (A196050 (A103517 n).toNat).toNat : ℚ) / (A206493 (n + 1) : ℚ))

end

end A206496.P3621088131452472415

/-! ## A206496.P2946290533952342286

`1/A206497(n+1)*A196050(A317440(n+1))!/A206493(n+1)`
-/

namespace A206496.P2946290533952342286
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A206497 (n + 1) : ℚ) * ((Nat.factorial (A196050 (A317440 (n + 1)).toNat).toNat : ℚ) / (A206493 (n + 1) : ℚ))

end

end A206496.P2946290533952342286

/-!
# A206497: The symmetry factor of the rooted tree with Matula-Goebel number n.

The programs for A206497, there is no canonical definition to state claims against.
-/

/-! ## A206497.P11243918831018024736

`A206494(n+1)/A206496(n+1)`
-/

namespace A206497.P11243918831018024736
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A206494 (n + 1) : ℚ) / (A206496 (n + 1) : ℚ)

end

end A206497.P11243918831018024736

/-! ## A206497.P6637656348499490824

`A061775(n+1)!/(A206493(n+1)*A206496(n+1))`
-/

namespace A206497.P6637656348499490824
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A061775 (n + 1)).toNat : ℚ) / (A206493 (n + 1) * A206496 (n + 1) : ℚ)

end

end A206497.P6637656348499490824

/-! ## A206497.P13729312726152891218

`floor((A196050(n+1)+1)!/A206493(n+1))/A206496(n+1)`
-/

namespace A206497.P13729312726152891218
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊(Nat.factorial (A196050 (n + 1) + 1).toNat : ℚ) / (A206493 (n + 1) : ℚ)⌋ : ℚ) / (A206496 (n + 1) : ℚ)

end

end A206497.P13729312726152891218

/-! ## A206497.P13739403729721657449

`A028310(A061775(n+1)!/A206493(n+1))/A206496(n+1)`
-/

namespace A206497.P13739403729721657449
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028310 (SequenceMachineLib.roundAway ((Nat.factorial (A061775 (n + 1)).toNat : ℚ) / (A206493 (n + 1) : ℚ))).toNat : ℚ) / (A206496 (n + 1) : ℚ)

end

end A206497.P13739403729721657449

/-! ## A206497.P9750179144449400986

`1/A206496(n+1)*A196050(A103517(n))!/A206493(n+1)`
-/

namespace A206497.P9750179144449400986
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A206496 (n + 1) : ℚ) * ((Nat.factorial (A196050 (A103517 n).toNat).toNat : ℚ) / (A206493 (n + 1) : ℚ))

end

end A206497.P9750179144449400986

/-! ## A206497.P16318187313022958412

`1/A206496(n+1)*A196050(A317440(n+1))!/A206493(n+1)`
-/

namespace A206497.P16318187313022958412
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A206496 (n + 1) : ℚ) * ((Nat.factorial (A196050 (A317440 (n + 1)).toNat).toNat : ℚ) / (A206493 (n + 1) : ℚ))

end

end A206497.P16318187313022958412

/-!
# A206498: Number of quasipendant vertices in the rooted tree with Matula-Goebel number n.

The programs for A206498, there is no canonical definition to state claims against.
-/

/-! ## A206498.P8286137530605051557

`A196062(n+1)+and(1, A049084(n+1))`
-/

namespace A206498.P8286137530605051557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196062 (n + 1) + Int.land 1 (A049084 (n + 1))

end

end A206498.P8286137530605051557

/-! ## A206498.P17519719774329739342

`A196062(n+1)+A000035(A049084(n+1))`
-/

namespace A206498.P17519719774329739342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196062 (n + 1) + A000035 (A049084 (n + 1)).toNat

end

end A206498.P17519719774329739342

/-! ## A206498.P1777495082034716419

`A196062(n+1)+A049084(n+1)%A007978(n+1)`
-/

namespace A206498.P1777495082034716419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196062 (n + 1) + Int.tmod (A049084 (n + 1)) (A007978 (n + 1))

end

end A206498.P1777495082034716419

/-! ## A206498.P9961722076811173761

`A196062(n+1)+and(A000720(n+1), A010051(n+1))`
-/

namespace A206498.P9961722076811173761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196062 (n + 1) + Int.land (A000720 (n + 1)) (A010051 (n + 1))

end

end A206498.P9961722076811173761

/-! ## A206498.P12293431465096060797

`A196062(n+1)+and(A003963(n+1), A010051(n+1))`
-/

namespace A206498.P12293431465096060797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196062 (n + 1) + Int.land (A003963 (n + 1)) (A010051 (n + 1))

end

end A206498.P12293431465096060797

/-! ## A206498.P1129317782854709127

`A196062(n+1)+and(A010051(n+1), A026233(n+1))`
-/

namespace A206498.P1129317782854709127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196062 (n + 1) + Int.land (A010051 (n + 1)) (A026233 (n + 1))

end

end A206498.P1129317782854709127

/-! ## A206498.P3208385760726306964

`A196062(n+1)+and(A010051(n+1), A055396(n+1))`
-/

namespace A206498.P3208385760726306964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196062 (n + 1) + Int.land (A010051 (n + 1)) (A055396 (n + 1))

end

end A206498.P3208385760726306964

/-! ## A206498.P18422669118044084334

`A196062(n+1)+and(A010051(n+1), A065770(n+1))`
-/

namespace A206498.P18422669118044084334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196062 (n + 1) + Int.land (A010051 (n + 1)) (A065770 (n + 1))

end

end A206498.P18422669118044084334

/-! ## A206498.P2098286340421595095

`A196062(n+1)+and(A055396(n+1), A080339(n+1))`
-/

namespace A206498.P2098286340421595095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196062 (n + 1) + Int.land (A055396 (n + 1)) (A080339 (n + 1))

end

end A206498.P2098286340421595095

/-! ## A206498.P18149361487244668408

`A196062(n+1)+and(A065770(n+1), A080339(n+1))`
-/

namespace A206498.P18149361487244668408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196062 (n + 1) + Int.land (A065770 (n + 1)) (A080339 (n + 1))

end

end A206498.P18149361487244668408

/-!
# A206499: The sum of the distances between all unordered pairs of branch vertices in the rooted tree with Matula-Goebel number n. A branch vertex is a vertex of degree >=3.

The programs for A206499, there is no canonical definition to state claims against.
-/

/-! ## A206499.P15604030734221959880

`A212619(n+1)+a(A322007(n+2)-1)` with `a(0)=0, a(1)=0, a(2)=0`
-/

namespace A206499.P15604030734221959880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0] fun n a =>
  A212619 (n + 1) + a (A322007 (n + 2) - 1).toNat

end

end A206499.P15604030734221959880

/-! ## A206499.P7627261692894146184

`A212619(n+1)+A212619(A322007(n+2))`
-/

namespace A206499.P7627261692894146184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212619 (n + 1) + A212619 (A322007 (n + 2)).toNat

end

end A206499.P7627261692894146184

/-! ## A206499.P3119795873409093357

`A212619(1+n)+A025439(A336898(n))`
-/

namespace A206499.P3119795873409093357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212619 (1 + n) + A025439 (A336898 n).toNat

end

end A206499.P3119795873409093357

/-! ## A206499.P15014138061418982643

`∑{d}[A143052(n), A212619(#)]`
-/

namespace A206499.P15014138061418982643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143052 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A212619 d

end

end A206499.P15014138061418982643

/-! ## A206499.P10685553360584216749

`A212619(n+1)+val(A212624(n+1), 18)`
-/

namespace A206499.P10685553360584216749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212619 (n + 1) + (SequenceMachineLib.valuation (A212624 (n + 1)).toNat 18 : ℤ)

end

end A206499.P10685553360584216749

/-! ## A206499.P6145254360399532043

`∑{d}[A257539(n+1), A212619(#)]`
-/

namespace A206499.P6145254360399532043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257539 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A212619 d

end

end A206499.P6145254360399532043

