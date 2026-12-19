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
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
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
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C047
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
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A118100: Number of commutative semigroups of order <= n.

The programs for A118100, there is no canonical definition to state claims against.
-/

/-! ## A118100.P16040910717187409057

`∑[A001426(n)]`
-/

namespace A118100.P16040910717187409057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001426 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118100.P16040910717187409057

/-! ## A118100.P1415507694910687918

`A001426(round(acot(n)+n))+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A118100.P1415507694910687918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A001426 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat + a (n - 1)

end

end A118100.P1415507694910687918

/-! ## A118100.P7656553877940639112

`∑[A001425(n)-A079196(n)]`
-/

namespace A118100.P7656553877940639112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001425 n - A079196 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118100.P7656553877940639112

/-! ## A118100.P17332447110810579371

`A001426(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A118100.P17332447110810579371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001426 n + a (A023443 n).toNat

end

end A118100.P17332447110810579371

/-! ## A118100.P14998216627060566545

`A001426(n)+a(n-A057427(n))` with `a(0)=1`
-/

namespace A118100.P14998216627060566545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001426 n + a ((n : ℤ) - A057427 n).toNat

end

end A118100.P14998216627060566545

/-!
# A118101: Decimal representation of n-th iteration of the Rule 94 elementary cellular automaton starting with a single ON cell.

The programs for A118101, the canonical program `A118101.P15527124533025347252` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118101 has offset 0).

The definition of A118101 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118101.P15527124533025347252

`ogf((1+7x+10x^2-16x^4-32x^5)/(1-17x^2+16x^4))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118101

/-- `ogf((1+7x+10x^2-16x^4-32x^5)/(1-17x^2+16x^4))` -/
def P15527124533025347252.Spec : Prop :=
  ∀ n, P15527124533025347252.a n = A118101 n

theorem P15527124533025347252.correct : P15527124533025347252.Spec := by
  intro n
  simp only [A118101]

end A118101

/-! ## A118101.P1759989177669245940

`A048700(A277954(n))`
-/

namespace A118101.P1759989177669245940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048700 (A277954 n).toNat

end

end A118101.P1759989177669245940

namespace A118101

/-- `A048700(A277954(n))` -/
def P1759989177669245940.Spec : Prop :=
  ∀ n, P1759989177669245940.a n = A118101 n

end A118101

/-! ## A118101.P8930561351057425390

`A175918(4*a(n-1))` with `a(0)=1`
-/

namespace A118101.P8930561351057425390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A175918 (4 * a (n - 1)).toNat

end

end A118101.P8930561351057425390

namespace A118101

/-- `A175918(4*a(n-1))` -/
def P8930561351057425390.Spec : Prop :=
  ∀ n, P8930561351057425390.a n = A118101 n

end A118101

/-!
# A118102: Triangle read by rows giving successive states of cellular automaton generated by "Rule 94" initiated with a single ON (black) cell.

The programs for A118102, the canonical program `A118102.P13188105087576742498` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118102 has offset 0).

The definition of A118102 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A118102.P3116321971024041535

`C(2, n*A267423(n))`
-/

namespace A118102.P3116321971024041535
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 ((n : ℤ) * A267423 n).toNat

end

end A118102.P3116321971024041535

namespace A118102

/-- `C(2, n*A267423(n))` -/
def P3116321971024041535.Spec : Prop :=
  ∀ n, (P3116321971024041535.a n : ℤ) = A118102 n

end A118102

/-! ## A118102.P12021043041088892881

`(n%2)^log2(A231147(n+1))`
-/

namespace A118102.P12021043041088892881
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((n % 2 : ℕ) : ℝ) ^ (Real.logb 2 (A231147 (n + 1) : ℝ))

end

end A118102.P12021043041088892881

namespace A118102

/-- `(n%2)^log2(A231147(n+1))` -/
def P12021043041088892881.Spec : Prop :=
  ∀ n, P12021043041088892881.a n = (A118102 n : ℝ)

end A118102

/-! ## A118102.P6205936676537804925

`char[comp[2*A278818(A278818(n))]]`
-/

namespace A118102.P6205936676537804925
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A278818 (A278818 n).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A118102.P6205936676537804925

namespace A118102

/-- `char[comp[2*A278818(A278818(n))]]` -/
def P6205936676537804925.Spec : Prop :=
  ∀ n, (P6205936676537804925.a n : ℤ) = A118102 n

end A118102

/-! ## A118102.P18427578421716446349

`A028242(n%(n-A267423(n)))`
-/

namespace A118102.P18427578421716446349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (Int.tmod (n : ℤ) ((n : ℤ) - A267423 n)).toNat

end

end A118102.P18427578421716446349

namespace A118102

/-- `A028242(n%(n-A267423(n)))` -/
def P18427578421716446349.Spec : Prop :=
  ∀ n, P18427578421716446349.a n = A118102 n

end A118102

/-! ## A118102.P15831105406192867505

`A032310((n+1)%(n-A267423(n)))`
-/

namespace A118102.P15831105406192867505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032310 (Int.tmod (n + 1 : ℤ) ((n : ℤ) - A267423 n)).toNat

end

end A118102.P15831105406192867505

namespace A118102

/-- `A032310((n+1)%(n-A267423(n)))` -/
def P15831105406192867505.Spec : Prop :=
  ∀ n, P15831105406192867505.a n = A118102 n

end A118102

/-! ## A118102.P12242894994357818163

`A271423((n+2)%(n-A267423(n)))`
-/

namespace A118102.P12242894994357818163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271423 (Int.tmod (n + 2 : ℤ) ((n : ℤ) - A267423 n)).toNat

end

end A118102.P12242894994357818163

namespace A118102

/-- `A271423((n+2)%(n-A267423(n)))` -/
def P12242894994357818163.Spec : Prop :=
  ∀ n, P12242894994357818163.a n = A118102 n

end A118102

/-! ## A118102.P13188105087576742498

`C(A249095(A093178(n)), A249095(n))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A118102

/-- `C(A249095(A093178(n)), A249095(n))` -/
def P13188105087576742498.Spec : Prop :=
  ∀ n, (P13188105087576742498.a n : ℤ) = A118102 n

theorem P13188105087576742498.correct : P13188105087576742498.Spec := by
  intro n
  simp only [A118102]

end A118102

/-! ## A118102.P1752062298341078631

`A000007(A199920(n+1)*A267423(n))`
-/

namespace A118102.P1752062298341078631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A199920 (n + 1) * A267423 n).toNat

end

end A118102.P1752062298341078631

namespace A118102

/-- `A000007(A199920(n+1)*A267423(n))` -/
def P1752062298341078631.Spec : Prop :=
  ∀ n, P1752062298341078631.a n = A118102 n

end A118102

/-! ## A118102.P17164348750205912587

`A267423((A199920(n+1)*A267423(n))²)`
-/

namespace A118102.P17164348750205912587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267423 ((A199920 (n + 1) * A267423 n) ^ 2).toNat

end

end A118102.P17164348750205912587

namespace A118102

/-- `A267423((A199920(n+1)*A267423(n))²)` -/
def P17164348750205912587.Spec : Prop :=
  ∀ n, P17164348750205912587.a n = A118102 n

end A118102

/-! ## A118102.P10137052615911011572

`A010054(A000015(n+1)*A267423(n))`
-/

namespace A118102.P10137052615911011572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (A000015 (n + 1) * A267423 n).toNat

end

end A118102.P10137052615911011572

namespace A118102

/-- `A010054(A000015(n+1)*A267423(n))` -/
def P10137052615911011572.Spec : Prop :=
  ∀ n, P10137052615911011572.a n = A118102 n

end A118102

/-! ## A118102.P15373706832728233158

`A025177(A073184(xor(n, n+1)+1)%A027023(n+1))`
-/

namespace A118102.P15373706832728233158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025177 (Int.tmod (A073184 (Nat.xor n (n + 1) + 1)) (A027023 (n + 1))).toNat

end

end A118102.P15373706832728233158

namespace A118102

/-- `A025177(A073184(xor(n, n+1)+1)%A027023(n+1))` -/
def P15373706832728233158.Spec : Prop :=
  ∀ n, P15373706832728233158.a n = A118102 n

end A118102

/-! ## A118102.P3275754287462086133

`floor(A010892(3*n+1)/A249095(n))²`
-/

namespace A118102.P3275754287462086133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A010892 (3 * n + 1) : ℚ) / (A249095 n : ℚ)⌋ ^ 2

end

end A118102.P3275754287462086133

namespace A118102

/-- `floor(A010892(3*n+1)/A249095(n))²` -/
def P3275754287462086133.Spec : Prop :=
  ∀ n, P3275754287462086133.a n = A118102 n

end A118102

/-! ## A118102.P17895578156650885158

`A000007(A309687(n*A267423(n)))`
-/

namespace A118102.P17895578156650885158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A309687 ((n : ℤ) * A267423 n).toNat).toNat

end

end A118102.P17895578156650885158

namespace A118102

/-- `A000007(A309687(n*A267423(n)))` -/
def P17895578156650885158.Spec : Prop :=
  ∀ n, P17895578156650885158.a n = A118102 n

end A118102

/-! ## A118102.P10619269200088553105

`A239303(val(Δ[A304973(n+2)], 3)+1)%2`
-/

namespace A118102.P10619269200088553105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304973 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A239303 (SequenceMachineLib.valuation (f1 (n + 1) - f1 n).toNat 3 + 1)) 2

end

end A118102.P10619269200088553105

namespace A118102

/-- `A239303(val(Δ[A304973(n+2)], 3)+1)%2` -/
def P10619269200088553105.Spec : Prop :=
  ∀ n, P10619269200088553105.a n = A118102 n

end A118102

/-! ## A118102.P10092366933813833155

`and(1, A130321(A004859(n+1)*A267423(n)))`
-/

namespace A118102.P10092366933813833155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A130321 (A004859 (n + 1) * A267423 n).toNat)

end

end A118102.P10092366933813833155

namespace A118102

/-- `and(1, A130321(A004859(n+1)*A267423(n)))` -/
def P10092366933813833155.Spec : Prop :=
  ∀ n, P10092366933813833155.a n = A118102 n

end A118102

/-! ## A118102.P17540242326885711495

`C(A258445(A093178(n)+1), A258445(n+1))`
-/

namespace A118102.P17540242326885711495
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A258445 (A093178 n + 1).toNat).toNat (A258445 (n + 1)).toNat

end

end A118102.P17540242326885711495

namespace A118102

/-- `C(A258445(A093178(n)+1), A258445(n+1))` -/
def P17540242326885711495.Spec : Prop :=
  ∀ n, (P17540242326885711495.a n : ℤ) = A118102 n

end A118102

/-!
# A118103: First differences contain a(n) n's, in order, starting with a(0)=1.

The programs for A118103, there is no canonical definition to state claims against.
-/

/-! ## A118103.P15430508372168373127

`∑[A110591(A007518(n+1))]-n`
-/

namespace A118103.P15430508372168373127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110591 (A007518 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A118103.P15430508372168373127

/-! ## A118103.P6553833109131905193

`A001489(n)+∑[A110591(A007518(n+1))]`
-/

namespace A118103.P6553833109131905193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110591 (A007518 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118103.P6553833109131905193

/-! ## A118103.P609047909499114732

`∑[A110591(A007518(n+1))+A057428(n)]`
-/

namespace A118103.P609047909499114732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110591 (A007518 (n + 1)).toNat + A057428 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118103.P609047909499114732

/-! ## A118103.P6523288335107715928

`∑[A235224(A322369(2*n))]`
-/

namespace A118103.P6523288335107715928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235224 (A322369 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118103.P6523288335107715928

/-! ## A118103.P12277200610635422752

`∑[A111972(A320835(n+1)+A304792(n))]`
-/

namespace A118103.P12277200610635422752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111972 (A320835 (n + 1) + A304792 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118103.P12277200610635422752

/-!
# A118104: Primes in A118103.

The programs for A118104, there is no canonical definition to state claims against.
-/

/-! ## A118104.P3423159316879750947

`p?[A118103(n)]`
-/

namespace A118104.P3423159316879750947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118103 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A118104.P3423159316879750947

/-! ## A118104.P9654745703459470660

`filter[A118103(n), A010051(#)]`
-/

namespace A118104.P9654745703459470660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118103 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A118104.P9654745703459470660

/-! ## A118104.P175172350723032363

`record[A020639(A118103(n+8))]`
-/

namespace A118104.P175172350723032363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A118103 (n + 8)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118104.P175172350723032363

/-! ## A118104.P15595210527285146991

`∩[A118103(n+1), Δ[A007504(n)]]`
-/

namespace A118104.P15595210527285146991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118103 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118104.P15595210527285146991

/-! ## A118104.P10244058156734261022

`∩[A008578(n+1), A118103(n+2)]`
-/

namespace A118104.P10244058156734261022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118103 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118104.P10244058156734261022

/-! ## A118104.P5872840389094282108

`∩[A014237(n+1)+A018252(n+1), A118103(n+2)]`
-/

namespace A118104.P5872840389094282108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014237 (n + 1) + A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118103 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118104.P5872840389094282108

/-! ## A118104.P8012909014374562046

`record[A014973(A118103(n+2))]`
-/

namespace A118104.P8012909014374562046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014973 (A118103 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118104.P8012909014374562046

/-! ## A118104.P11336973132267279066

`filter[A118103(n+2), A080339(#)]`
-/

namespace A118104.P11336973132267279066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118103 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A118104.P11336973132267279066

/-!
# A118105: Greatest common divisor of n and the terms in A118103 whose difference is n.

The programs for A118105, there is no canonical definition to state claims against.
-/

/-! ## A118105.P10904416700711164219

`gcd(n, A118103(∑[A118103(n)]))`
-/

namespace A118105.P10904416700711164219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118103 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A118103 (∑ j ∈ Finset.range (n + 1), f1 j).toNat)

end

end A118105.P10904416700711164219

/-! ## A118105.P14348002188696834051

`gcd(n, A014684(A054058(n)))`
-/

namespace A118105.P14348002188696834051
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A014684 (A054058 n).toNat)

end

end A118105.P14348002188696834051

/-! ## A118105.P4388467142432411883

`gcd(A009004(A006504(n+1)), A028310(n))`
-/

namespace A118105.P4388467142432411883
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A009004 (A006504 (n + 1)).toNat) (A028310 n)

end

end A118105.P4388467142432411883

/-! ## A118105.P10664854579538754845

`gcd(∑{d}[A288129(n+2)+1, #]+n, A002326(n))`
-/

namespace A118105.P10664854579538754845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288129 (n + 2) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ d ∈ Nat.divisors (f1 n).natAbs, d + n : ℕ) : ℤ) (A002326 n)

end

end A118105.P10664854579538754845

/-! ## A118105.P7537717390139133489

`gcd(A161631(n), A351290(A272919(n+1)))`
-/

namespace A118105.P7537717390139133489
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A161631 n) (A351290 (A272919 (n + 1)).toNat)

end

end A118105.P7537717390139133489

/-!
# A118106: Period of the vector sequence d(n)^k mod n for k=1,2,3,..., where d(n) is the vector of divisors of n.

The programs for A118106, there is no canonical definition to state claims against.
-/

/-! ## A118106.P8910429666959919569

`A002322(n+1)/A328925(n+1)`
-/

namespace A118106.P8910429666959919569
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002322 (n + 1) : ℚ) / (A328925 (n + 1) : ℚ)

end

end A118106.P8910429666959919569

/-! ## A118106.P11078088908523930469

`(A263027(n+1)-1)/A328925(n+1)`
-/

namespace A118106.P11078088908523930469
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A263027 (n + 1) - 1 : ℚ) / (A328925 (n + 1) : ℚ)

end

end A118106.P11078088908523930469

/-! ## A118106.P15695190097937642760

`(1-A277127(n+1)+n)/A328925(n+1)`
-/

namespace A118106.P15695190097937642760
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 - A277127 (n + 1) + (n : ℤ) : ℚ) / (A328925 (n + 1) : ℚ)

end

end A118106.P15695190097937642760

/-! ## A118106.P10392066625176536062

`A023443(A263027(n+1))/A328925(n+1)`
-/

namespace A118106.P10392066625176536062
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A023443 (A263027 (n + 1)).toNat : ℚ) / (A328925 (n + 1) : ℚ)

end

end A118106.P10392066625176536062

/-! ## A118106.P15490554605717627775

`A004736(A289622(n+1))/A328925(n+1)`
-/

namespace A118106.P15490554605717627775
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004736 (A289622 (n + 1)).toNat : ℚ) / (A328925 (n + 1) : ℚ)

end

end A118106.P15490554605717627775

/-! ## A118106.P6410646891492899831

`(A000010(n+1)-A104194(n+1))/A328925(n+1)`
-/

namespace A118106.P6410646891492899831
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) - A104194 (n + 1) : ℚ) / (A328925 (n + 1) : ℚ)

end

end A118106.P6410646891492899831

/-! ## A118106.P4983233538499260190

`(A000040(n+1)-A104193(n+1))/A328925(n+1)`
-/

namespace A118106.P4983233538499260190
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (n + 1) - A104193 (n + 1) : ℚ) / (A328925 (n + 1) : ℚ)

end

end A118106.P4983233538499260190

/-! ## A118106.P5302351644496051291

`(A134198(n+1)-A051903(n+1))/A328925(n+1)`
-/

namespace A118106.P5302351644496051291
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134198 (n + 1) - A051903 (n + 1) : ℚ) / (A328925 (n + 1) : ℚ)

end

end A118106.P5302351644496051291

/-! ## A118106.P15629423875000471294

`A000010(n+1)/(A034380(n+1)*A328925(n+1))`
-/

namespace A118106.P15629423875000471294
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) : ℚ) / (A034380 (n + 1) * A328925 (n + 1) : ℚ)

end

end A118106.P15629423875000471294

/-! ## A118106.P12032040030023578481

`A007434(n+1)/(A220345(n+1)*A328925(n+1))`
-/

namespace A118106.P12032040030023578481
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007434 (n + 1) : ℚ) / (A220345 (n + 1) * A328925 (n + 1) : ℚ)

end

end A118106.P12032040030023578481

/-!
# A118107: Period of the vector sequence d(n)^2^k mod n for k=1,2,3,..., where d(n) is the vector of divisors of n.

The programs for A118107, there is no canonical definition to state claims against.
-/

/-! ## A118107.P3034970663134241118

`A007733(A118106(1+n))`
-/

namespace A118107.P3034970663134241118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007733 (A118106 (1 + n)).toNat

end

end A118107.P3034970663134241118

/-! ## A118107.P11263431176146179593

`A256607(A290480(n+1))`
-/

namespace A118107.P11263431176146179593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256607 (A290480 (n + 1)).toNat

end

end A118107.P11263431176146179593

/-! ## A118107.P18294394343052383254

`A157343(A318029(n+1))`
-/

namespace A118107.P18294394343052383254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157343 (A318029 (n + 1)).toNat

end

end A118107.P18294394343052383254

/-!
# A118108: Decimal representation of n-th iteration of the Rule 54 elementary cellular automaton starting with a single black cell.

The programs for A118108, the canonical program `A118108.P7232379812669987455` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118108 has offset 0).

The definition of A118108 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118108.P7432040651891129820

`ogf((1+7x)/(1-17x^2+16x^4))`
-/

namespace A118108.P7432040651891129820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 7] [1, 0, -17, 0, 16] n

end

end A118108.P7432040651891129820

namespace A118108

/-- `ogf((1+7x)/(1-17x^2+16x^4))` -/
def P7432040651891129820.Spec : Prop :=
  ∀ n, P7432040651891129820.a n = A118108 n

/-- Found by the tactic `generating_function`. -/
theorem P7432040651891129820.correct : P7432040651891129820.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A118108, Nat.add_sub_cancel, A118108.P7432040651891129820.a, A118108.P7232379812669987455.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A118108

/-! ## A118108.P7232379812669987455

`17*a(n-2)-16*a(n-4)` with `a(0)=1, a(1)=7, a(2)=17, a(3)=119`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118108

/-- `17*a(n-2)-16*a(n-4)` -/
def P7232379812669987455.Spec : Prop :=
  ∀ n, P7232379812669987455.a n = A118108 n

theorem P7232379812669987455.correct : P7232379812669987455.Spec := by
  intro n
  simp only [A118108]

end A118108

/-! ## A118108.P5185550409863293581

`floor((16+12*n%2)*4^n/15)`
-/

namespace A118108.P5185550409863293581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(((16 + 12 * (n % 2)) * 4 ^ n : ℕ) : ℚ) / 15⌋

end

end A118108.P5185550409863293581

namespace A118108

/-- `floor((16+12*n%2)*4^n/15)` -/
def P5185550409863293581.Spec : Prop :=
  ∀ n, P5185550409863293581.a n = A118108 n

end A118108

/-! ## A118108.P4173440531203196962

`A281217(comp[or(2, n)-1])`
-/

namespace A118108.P4173440531203196962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 2 n : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281217 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A118108.P4173440531203196962

namespace A118108

/-- `A281217(comp[or(2, n)-1])` -/
def P4173440531203196962.Spec : Prop :=
  ∀ n, P4173440531203196962.a n = A118108 n

end A118108

/-! ## A118108.P3172373928861184907

`or(A000079(n)*A281216(n), A281217(n))`
-/

namespace A118108.P3172373928861184907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000079 n * A281216 n) (A281217 n)

end

end A118108.P3172373928861184907

namespace A118108

/-- `or(A000079(n)*A281216(n), A281217(n))` -/
def P3172373928861184907.Spec : Prop :=
  ∀ n, P3172373928861184907.a n = A118108 n

end A118108

/-! ## A118108.P7035398206578889814

`A033114(n+1)+A000035(n)*A015521(n+1)`
-/

namespace A118108.P7035398206578889814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033114 (n + 1) + A000035 n * A015521 (n + 1)

end

end A118108.P7035398206578889814

namespace A118108

/-- `A033114(n+1)+A000035(n)*A015521(n+1)` -/
def P7035398206578889814.Spec : Prop :=
  ∀ n, P7035398206578889814.a n = A118108 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7035398206578889814.correct : P7035398206578889814.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118108] [A118108.P7035398206578889814.a, A118108.P7232379812669987455.a] [A000035, A000035.P2023072528413494694.a, A015521, A015521.P14492886075719711219.a, A033114, A033114.P15710734722098624949.a]

end A118108

/-! ## A118108.P9407096031277242115

`A281216(2*n)+A281216(2*n)-A281217(2*n)`
-/

namespace A118108.P9407096031277242115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281216 (2 * n) + (A281216 (2 * n) - A281217 (2 * n))

end

end A118108.P9407096031277242115

namespace A118108

/-- `A281216(2*n)+A281216(2*n)-A281217(2*n)` -/
def P9407096031277242115.Spec : Prop :=
  ∀ n, P9407096031277242115.a n = A118108 n

end A118108

/-! ## A118108.P1491715732691757394

`A281217(record[or(2, n)])`
-/

namespace A118108.P1491715732691757394
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281217 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A118108.P1491715732691757394

namespace A118108

/-- `A281217(record[or(2, n)])` -/
def P1491715732691757394.Spec : Prop :=
  ∀ n, P1491715732691757394.a n = A118108 n

end A118108

/-! ## A118108.P15854991620758756103

`min(A281217(2*n+1), A281217(2*(n+1)))`
-/

namespace A118108.P15854991620758756103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A281217 (2 * n + 1)) (A281217 (2 * (n + 1)))

end

end A118108.P15854991620758756103

namespace A118108

/-- `min(A281217(2*n+1), A281217(2*(n+1)))` -/
def P15854991620758756103.Spec : Prop :=
  ∀ n, P15854991620758756103.a n = A118108 n

end A118108

/-!
# A118109: Binary representation of n-th iteration of the Rule 54 elementary cellular automaton starting with a single black cell.

The programs for A118109, there is no canonical definition to state claims against.
-/

/-! ## A118109.P13344484305577598695

`A281215(record[or(2, n)])`
-/

namespace A118109.P13344484305577598695
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281215 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A118109.P13344484305577598695

/-! ## A118109.P2692102992283798290

`A007088(A118108(n))`
-/

namespace A118109.P2692102992283798290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A118108 n).toNat

end

end A118109.P2692102992283798290

/-! ## A118109.P14751443891570228399

`A188548(A033114(n+1))`
-/

namespace A118109.P14751443891570228399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188548 (A033114 (n + 1)).toNat

end

end A118109.P14751443891570228399

/-!
# A118110: State of one-dimensional cellular automaton 'sigma' (Rule 150): 000,001,010,011,100,101,110,111 -> 0,1,1,0,1,0,0,1 at generation n, when started with a single ON cell, regarded as a binary number.

The programs for A118110, there is no canonical definition to state claims against.
-/

/-! ## A118110.P14717424368852647403

`A342040(A038185(n))`
-/

namespace A118110.P14717424368852647403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342040 (A038185 n).toNat

end

end A118110.P14717424368852647403

/-! ## A118110.P7081458387087297738

`A007088(A038184(n))`
-/

namespace A118110.P7081458387087297738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A038184 n).toNat

end

end A118110.P7081458387087297738

/-!
# A118111: Binary representation of n-th iteration of the Rule 190 elementary cellular automaton starting with a single black cell.

The programs for A118111, the canonical program `A118111.P14132032256210772678` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118111 has offset 0).

The definition of A118111 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A118111.P8279694275971491996

`(A027023(n)%4)%3`
-/

namespace A118111.P8279694275971491996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (A027023 n) 4) 3

end

end A118111.P8279694275971491996

namespace A118111

/-- `(A027023(n)%4)%3` -/
def P8279694275971491996.Spec : Prop :=
  ∀ n, P8279694275971491996.a n = A118111 n

end A118111

/-! ## A118111.P2767257915161358874

`char[A071030(n)-1+n]`
-/

namespace A118111.P2767257915161358874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071030 n - 1 + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A118111.P2767257915161358874

namespace A118111

/-- `char[A071030(n)-1+n]` -/
def P2767257915161358874.Spec : Prop :=
  ∀ n, (P2767257915161358874.a n : ℤ) = A118111 n

end A118111

/-! ## A118111.P8834846897465729304

`char[1-A071037(n)+n]`
-/

namespace A118111.P8834846897465729304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A071037 n + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A118111.P8834846897465729304

namespace A118111

/-- `char[1-A071037(n)+n]` -/
def P8834846897465729304.Spec : Prop :=
  ∀ n, (P8834846897465729304.a n : ℤ) = A118111 n

end A118111

/-! ## A118111.P14132032256210772678

`A071037(a(n-1)*n)` with `a(0)=1`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A118111

/-- `A071037(a(n-1)*n)` -/
def P14132032256210772678.Spec : Prop :=
  ∀ n, P14132032256210772678.a n = A118111 n

theorem P14132032256210772678.correct : P14132032256210772678.Spec := by
  intro n
  simp only [A118111]

end A118111

/-! ## A118111.P4869482404994264229

`A071041(A159966(n))`
-/

namespace A118111.P4869482404994264229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071041 (A159966 n).toNat

end

end A118111.P4869482404994264229

namespace A118111

/-- `A071041(A159966(n))` -/
def P4869482404994264229.Spec : Prop :=
  ∀ n, P4869482404994264229.a n = A118111 n

end A118111

/-! ## A118111.P6292695507268052743

`A166486(A165776(n))`
-/

namespace A118111.P6292695507268052743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166486 (A165776 n).toNat

end

end A118111.P6292695507268052743

namespace A118111

/-- `A166486(A165776(n))` -/
def P6292695507268052743.Spec : Prop :=
  ∀ n, P6292695507268052743.a n = A118111 n

end A118111

/-! ## A118111.P8536166250103217498

`A114697(A053186(n))%2`
-/

namespace A118111.P8536166250103217498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A114697 (A053186 n).toNat) 2

end

end A118111.P8536166250103217498

namespace A118111

/-- `A114697(A053186(n))%2` -/
def P8536166250103217498.Spec : Prop :=
  ∀ n, P8536166250103217498.a n = A118111 n

end A118111

/-! ## A118111.P3460450830197328329

`A071017(Δ[A071030(n)]+1)`
-/

namespace A118111.P3460450830197328329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071030 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071017 (f1 (n + 1) - f1 n + 1).toNat

end

end A118111.P3460450830197328329

namespace A118111

/-- `A071017(Δ[A071030(n)]+1)` -/
def P3460450830197328329.Spec : Prop :=
  ∀ n, P3460450830197328329.a n = A118111 n

end A118111

/-! ## A118111.P2639833058523550370

`A071028(Δ[A071030(n)]+1)`
-/

namespace A118111.P2639833058523550370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071030 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071028 (f1 (n + 1) - f1 n + 1).toNat

end

end A118111.P2639833058523550370

namespace A118111

/-- `A071028(Δ[A071030(n)]+1)` -/
def P2639833058523550370.Spec : Prop :=
  ∀ n, P2639833058523550370.a n = A118111 n

end A118111

/-! ## A118111.P1979163702214573754

`A071773(A071797(n+1))%2`
-/

namespace A118111.P1979163702214573754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A071773 (A071797 (n + 1)).toNat) 2

end

end A118111.P1979163702214573754

namespace A118111

/-- `A071773(A071797(n+1))%2` -/
def P1979163702214573754.Spec : Prop :=
  ∀ n, P1979163702214573754.a n = A118111 n

end A118111

/-! ## A118111.P2391326475266931153

`A071030(n*A071030(n+1))`
-/

namespace A118111.P2391326475266931153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071030 ((n : ℤ) * A071030 (n + 1)).toNat

end

end A118111.P2391326475266931153

namespace A118111

/-- `A071030(n*A071030(n+1))` -/
def P2391326475266931153.Spec : Prop :=
  ∀ n, P2391326475266931153.a n = A118111 n

end A118111

/-! ## A118111.P14724611240204944726

`A000035(gcd(A000217(n), A004737(n+1)))`
-/

namespace A118111.P14724611240204944726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (Int.gcd (A000217 n) (A004737 (n + 1)))

end

end A118111.P14724611240204944726

namespace A118111

/-- `A000035(gcd(A000217(n), A004737(n+1)))` -/
def P14724611240204944726.Spec : Prop :=
  ∀ n, P14724611240204944726.a n = A118111 n

end A118111

/-! ## A118111.P10534621351375499422

`A046978(ceil(sqrt(n+1))²+n)²`
-/

namespace A118111.P10534621351375499422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046978 (⌈Real.sqrt (n + 1 : ℝ)⌉ ^ 2 + (n : ℤ)).toNat ^ 2

end

end A118111.P10534621351375499422

namespace A118111

/-- `A046978(ceil(sqrt(n+1))²+n)²` -/
def P10534621351375499422.Spec : Prop :=
  ∀ n, P10534621351375499422.a n = A118111 n

end A118111

/-! ## A118111.P7462315887037406544

`A135528(A329708(n+1))`
-/

namespace A118111.P7462315887037406544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135528 (A329708 (n + 1)).toNat

end

end A118111.P7462315887037406544

namespace A118111

/-- `A135528(A329708(n+1))` -/
def P7462315887037406544.Spec : Prop :=
  ∀ n, P7462315887037406544.a n = A118111 n

end A118111

/-! ## A118111.P5577644141123189829

`A003815(A027023(n))`
-/

namespace A118111.P5577644141123189829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003815 (A027023 n).toNat

end

end A118111.P5577644141123189829

namespace A118111

/-- `A003815(A027023(n))` -/
def P5577644141123189829.Spec : Prop :=
  ∀ n, P5577644141123189829.a n = A118111 n

end A118111

/-! ## A118111.P17810224241606652104

`A121262(A027023(n)-1)`
-/

namespace A118111.P17810224241606652104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121262 (A027023 n - 1).toNat

end

end A118111.P17810224241606652104

namespace A118111

/-- `A121262(A027023(n)-1)` -/
def P17810224241606652104.Spec : Prop :=
  ∀ n, P17810224241606652104.a n = A118111 n

end A118111

/-!
# A118112: a(n) = binomial(3n,n) mod (n+1).

The programs for A118112, the canonical program `A118112.P1167534817988603833` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118112 has offset 1).

The definition of A118112 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A118112.P15284983387252140380

`C(and(n+2, -(2*n+1)), n+1)/2`
-/

namespace A118112.P15284983387252140380
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (Int.land (n + 2 : ℤ) (-(2 * n + 1 : ℤ))).toNat (n + 1) : ℚ) / 2

end

end A118112.P15284983387252140380

namespace A118112

/-- `C(and(n+2, -(2*n+1)), n+1)/2` -/
def P15284983387252140380.Spec : Prop :=
  ∀ n, P15284983387252140380.a n = (A118112 (n + 1) : ℚ)

end A118112

/-! ## A118112.P12721616962329545557

`(n+2)*C(2, and(2*n+1, n+2))/2`
-/

namespace A118112.P12721616962329545557
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) * ((Nat.choose 2 (Nat.land (2 * n + 1) (n + 2)) : ℚ) / 2)

end

end A118112.P12721616962329545557

namespace A118112

/-- `(n+2)*C(2, and(2*n+1, n+2))/2` -/
def P12721616962329545557.Spec : Prop :=
  ∀ n, P12721616962329545557.a n = (A118112 (n + 1) : ℚ)

end A118112

/-! ## A118112.P1167534817988603833

`A118114(1+n)%(n+2)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A118112

/-- `A118114(1+n)%(n+2)` -/
def P1167534817988603833.Spec : Prop :=
  ∀ n, P1167534817988603833.a n = A118112 (n + 1)

theorem P1167534817988603833.correct : P1167534817988603833.Spec := by
  intro n
  simp only [A118112, Nat.add_sub_cancel]

end A118112

/-! ## A118112.P4693643781998777820

`(n+2)/2*A324964(n+1)`
-/

namespace A118112.P4693643781998777820
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / 2 * (A324964 (n + 1) : ℚ)

end

end A118112.P4693643781998777820

namespace A118112

/-- `(n+2)/2*A324964(n+1)` -/
def P4693643781998777820.Spec : Prop :=
  ∀ n, P4693643781998777820.a n = (A118112 (n + 1) : ℚ)

end A118112

/-! ## A118112.P15692320544269394714

`(1+n/2)*char[A178729(2*n)]`
-/

namespace A118112.P15692320544269394714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178729 (2 * n)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + (n : ℚ) / 2) * ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℚ)

end

end A118112.P15692320544269394714

namespace A118112

/-- `(1+n/2)*char[A178729(2*n)]` -/
def P15692320544269394714.Spec : Prop :=
  ∀ n, P15692320544269394714.a n = (A118112 (n + 1) : ℚ)

end A118112

/-! ## A118112.P16346742629854381150

`A029906(A078750(n+1))`
-/

namespace A118112.P16346742629854381150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029906 (A078750 (n + 1)).toNat

end

end A118112.P16346742629854381150

namespace A118112

/-- `A029906(A078750(n+1))` -/
def P16346742629854381150.Spec : Prop :=
  ∀ n, P16346742629854381150.a n = A118112 (n + 1)

end A118112

/-! ## A118112.P13285479071455093033

`A327853(A198392(n)+1)`
-/

namespace A118112.P13285479071455093033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327853 (A198392 n + 1).toNat

end

end A118112.P13285479071455093033

namespace A118112

/-- `A327853(A198392(n)+1)` -/
def P13285479071455093033.Spec : Prop :=
  ∀ n, P13285479071455093033.a n = A118112 (n + 1)

end A118112

/-! ## A118112.P5685852638587992448

`A065942(n+1)%(n+2)`
-/

namespace A118112.P5685852638587992448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065942 (n + 1)) (n + 2 : ℤ)

end

end A118112.P5685852638587992448

namespace A118112

/-- `A065942(n+1)%(n+2)` -/
def P5685852638587992448.Spec : Prop :=
  ∀ n, P5685852638587992448.a n = A118112 (n + 1)

end A118112

/-! ## A118112.P14898169217747732027

`A276368(n+1)%(n+2)`
-/

namespace A118112.P14898169217747732027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A276368 (n + 1)) (n + 2 : ℤ)

end

end A118112.P14898169217747732027

namespace A118112

/-- `A276368(n+1)%(n+2)` -/
def P14898169217747732027.Spec : Prop :=
  ∀ n, P14898169217747732027.a n = A118112 (n + 1)

end A118112

/-! ## A118112.P6929029904591071053

`A378079(n+1)%(n+2)`
-/

namespace A118112.P6929029904591071053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A378079 (n + 1)) (n + 2 : ℤ)

end

end A118112.P6929029904591071053

namespace A118112

/-- `A378079(n+1)%(n+2)` -/
def P6929029904591071053.Spec : Prop :=
  ∀ n, P6929029904591071053.a n = A118112 (n + 1)

end A118112

/-! ## A118112.P7047351285706207754

`A001764(n+1)%(n+2)`
-/

namespace A118112.P7047351285706207754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001764 (n + 1)) (n + 2 : ℤ)

end

end A118112.P7047351285706207754

namespace A118112

/-- `A001764(n+1)%(n+2)` -/
def P7047351285706207754.Spec : Prop :=
  ∀ n, P7047351285706207754.a n = A118112 (n + 1)

end A118112

/-! ## A118112.P13594160583025967776

`A179848(n+1)%(n+2)`
-/

namespace A118112.P13594160583025967776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A179848 (n + 1)) (n + 2 : ℤ)

end

end A118112.P13594160583025967776

namespace A118112

/-- `A179848(n+1)%(n+2)` -/
def P13594160583025967776.Spec : Prop :=
  ∀ n, P13594160583025967776.a n = A118112 (n + 1)

end A118112

/-! ## A118112.P5483737607199719044

`A047761(2*n+1)%(n+2)`
-/

namespace A118112.P5483737607199719044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A047761 (2 * n + 1)) (n + 2 : ℤ)

end

end A118112.P5483737607199719044

namespace A118112

/-- `A047761(2*n+1)%(n+2)` -/
def P5483737607199719044.Spec : Prop :=
  ∀ n, P5483737607199719044.a n = A118112 (n + 1)

end A118112

/-! ## A118112.P2539028050347902926

`A000846(n+1)%(n+2)`
-/

namespace A118112.P2539028050347902926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000846 (n + 1)) (n + 2 : ℤ)

end

end A118112.P2539028050347902926

namespace A118112

/-- `A000846(n+1)%(n+2)` -/
def P2539028050347902926.Spec : Prop :=
  ∀ n, P2539028050347902926.a n = A118112 (n + 1)

end A118112

/-! ## A118112.P15043716846030187025

`A005809(n+1)%(n+2)`
-/

namespace A118112.P15043716846030187025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005809 (n + 1)) (n + 2 : ℤ)

end

end A118112.P15043716846030187025

namespace A118112

/-- `A005809(n+1)%(n+2)` -/
def P15043716846030187025.Spec : Prop :=
  ∀ n, P15043716846030187025.a n = A118112 (n + 1)

end A118112

/-! ## A118112.P3712179563229753429

`A127040(2*n+1)%(n+2)`
-/

namespace A118112.P3712179563229753429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A127040 (2 * n + 1)) (n + 2 : ℤ)

end

end A118112.P3712179563229753429

namespace A118112

/-- `A127040(2*n+1)%(n+2)` -/
def P3712179563229753429.Spec : Prop :=
  ∀ n, P3712179563229753429.a n = A118112 (n + 1)

end A118112

/-! ## A118112.P15827576989617630847

`A052227(n+1)%(n+2)`
-/

namespace A118112.P15827576989617630847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A052227 (n + 1)) (n + 2 : ℤ)

end

end A118112.P15827576989617630847

namespace A118112

/-- `A052227(n+1)%(n+2)` -/
def P15827576989617630847.Spec : Prop :=
  ∀ n, P15827576989617630847.a n = A118112 (n + 1)

end A118112

/-! ## A118112.P3217104538828749343

`A249691(n+1)%(n+2)`
-/

namespace A118112.P3217104538828749343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A249691 (n + 1)) (n + 2 : ℤ)

end

end A118112.P3217104538828749343

namespace A118112

/-- `A249691(n+1)%(n+2)` -/
def P3217104538828749343.Spec : Prop :=
  ∀ n, P3217104538828749343.a n = A118112 (n + 1)

end A118112

/-! ## A118112.P14162476461462950278

`C(3*(n+1), n)%(n+2)`
-/

namespace A118112.P14162476461462950278
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (3 * (n + 1)) n % (n + 2)

end

end A118112.P14162476461462950278

namespace A118112

/-- `C(3*(n+1), n)%(n+2)` -/
def P14162476461462950278.Spec : Prop :=
  ∀ n, (P14162476461462950278.a n : ℤ) = A118112 (n + 1)

end A118112

/-!
# A118113: Even Fibbinary numbers + 1; also 2*Fibbinary(n) + 1.

The programs for A118113, the canonical program `A118113.P10341986219208380266` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118113 has offset 0).

The definition of A118113 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A022340, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A118113.P10341986219208380266

`A022340(n)+1`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A118113

/-- `A022340(n)+1` -/
def P10341986219208380266.Spec : Prop :=
  ∀ n, P10341986219208380266.a n = A118113 n

theorem P10341986219208380266.correct : P10341986219208380266.Spec := by
  intro n
  simp only [A118113]

end A118113

/-! ## A118113.P8450053037070467879

`2*A003714(n)+1`
-/

namespace A118113.P8450053037070467879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A003714 n + 1

end

end A118113.P8450053037070467879

namespace A118113

/-- `2*A003714(n)+1` -/
def P8450053037070467879.Spec : Prop :=
  ∀ n, P8450053037070467879.a n = A118113 n

end A118113

/-! ## A118113.P10714739867060696266

`round(A022341(n)/2)`
-/

namespace A118113.P10714739867060696266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A022341 n : ℚ) / 2)

end

end A118113.P10714739867060696266

namespace A118113

/-- `round(A022341(n)/2)` -/
def P10714739867060696266.Spec : Prop :=
  ∀ n, P10714739867060696266.a n = A118113 n

end A118113

/-! ## A118113.P15437405023020061519

`(A213540(n+1)+1)/4`
-/

namespace A118113.P15437405023020061519
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213540 (n + 1) + 1 : ℚ) / 4

end

end A118113.P15437405023020061519

namespace A118113

/-- `(A213540(n+1)+1)/4` -/
def P15437405023020061519.Spec : Prop :=
  ∀ n, P15437405023020061519.a n = (A118113 n : ℚ)

end A118113

/-! ## A118113.P7157070426185499179

`A022341(n)-A022340(n)`
-/

namespace A118113.P7157070426185499179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022341 n - A022340 n

end

end A118113.P7157070426185499179

namespace A118113

/-- `A022341(n)-A022340(n)` -/
def P7157070426185499179.Spec : Prop :=
  ∀ n, P7157070426185499179.a n = A118113 n

end A118113

/-! ## A118113.P1979923162255182215

`A048297(n)-A003714(n)`
-/

namespace A118113.P1979923162255182215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048297 n - A003714 n

end

end A118113.P1979923162255182215

namespace A118113

/-- `A048297(n)-A003714(n)` -/
def P1979923162255182215.Spec : Prop :=
  ∀ n, P1979923162255182215.a n = A118113 n

end A118113

/-! ## A118113.P4023087087557897630

`A022341(n)-2*A003714(n)`
-/

namespace A118113.P4023087087557897630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022341 n - 2 * A003714 n

end

end A118113.P4023087087557897630

namespace A118113

/-- `A022341(n)-2*A003714(n)` -/
def P4023087087557897630.Spec : Prop :=
  ∀ n, P4023087087557897630.a n = A118113 n

end A118113

/-! ## A118113.P3628303527437888449

`∪[A213540(n+1), A022341(n)]`
-/

namespace A118113.P3628303527437888449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213540 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022341 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A118113.P3628303527437888449

namespace A118113

/-- `∪[A213540(n+1), A022341(n)]` -/
def P3628303527437888449.Spec : Prop :=
  ∀ n, (P3628303527437888449.a n : ℤ) = A118113 n

end A118113

/-! ## A118113.P8936020114679083750

`A105425(A195121(n))+1`
-/

namespace A118113.P8936020114679083750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105425 (A195121 n).toNat + 1

end

end A118113.P8936020114679083750

namespace A118113

/-- `A105425(A195121(n))+1` -/
def P8936020114679083750.Spec : Prop :=
  ∀ n, P8936020114679083750.a n = A118113 n

end A118113

/-! ## A118113.P7350033960414491132

`A003714(A022342(n+1))+1`
-/

namespace A118113.P7350033960414491132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003714 (A022342 (n + 1)).toNat + 1

end

end A118113.P7350033960414491132

namespace A118113

/-- `A003714(A022342(n+1))+1` -/
def P7350033960414491132.Spec : Prop :=
  ∀ n, P7350033960414491132.a n = A118113 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P7350033960414491132.correct : P7350033960414491132.Spec := by
  sequence_tactic Tactics.offset_window_closers [A118113] [A118113.P7350033960414491132.a, A118113.P10341986219208380266.a] []

end A118113

/-! ## A118113.P14472061271548336413

`record[and(2*n, -n)+1]`
-/

namespace A118113.P14472061271548336413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (2 * n : ℤ) (-(n : ℤ)) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118113.P14472061271548336413

namespace A118113

/-- `record[and(2*n, -n)+1]` -/
def P14472061271548336413.Spec : Prop :=
  ∀ n, P14472061271548336413.a n = A118113 n

end A118113

/-! ## A118113.P5426995765225734210

`record[or(1, and(2*n, -n))]`
-/

namespace A118113.P5426995765225734210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (Int.land (2 * n : ℤ) (-(n : ℤ)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118113.P5426995765225734210

namespace A118113

/-- `record[or(1, and(2*n, -n))]` -/
def P5426995765225734210.Spec : Prop :=
  ∀ n, P5426995765225734210.a n = A118113 n

end A118113

/-! ## A118113.P15691098959185397405

`record[xor(1, and(2*n, -n))]`
-/

namespace A118113.P15691098959185397405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (Int.land (2 * n : ℤ) (-(n : ℤ)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118113.P15691098959185397405

namespace A118113

/-- `record[xor(1, and(2*n, -n))]` -/
def P15691098959185397405.Spec : Prop :=
  ∀ n, P15691098959185397405.a n = A118113 n

end A118113

/-! ## A118113.P2856946002540089390

`record[and(2*n, 3*n)]+1`
-/

namespace A118113.P2856946002540089390
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land (2 * n) (3 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1

end

end A118113.P2856946002540089390

namespace A118113

/-- `record[and(2*n, 3*n)]+1` -/
def P2856946002540089390.Spec : Prop :=
  ∀ n, (P2856946002540089390.a n : ℤ) = A118113 n

end A118113

/-! ## A118113.P16526116815260493745

`record[or(n, 2*n)+1-n]`
-/

namespace A118113.P16526116815260493745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor n (2 * n) : ℤ) + (1 - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118113.P16526116815260493745

namespace A118113

/-- `record[or(n, 2*n)+1-n]` -/
def P16526116815260493745.Spec : Prop :=
  ∀ n, P16526116815260493745.a n = A118113 n

end A118113

/-! ## A118113.P2529267527018806166

`record[1-(n-or(n, 2*n))]`
-/

namespace A118113.P2529267527018806166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((n : ℤ) - (Nat.lor n (2 * n) : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118113.P2529267527018806166

namespace A118113

/-- `record[1-(n-or(n, 2*n))]` -/
def P2529267527018806166.Spec : Prop :=
  ∀ n, P2529267527018806166.a n = A118113 n

end A118113

/-! ## A118113.P2168297331575930861

`record[xor(n, 2*n)+1-n]`
-/

namespace A118113.P2168297331575930861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor n (2 * n) : ℤ) + (1 - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118113.P2168297331575930861

namespace A118113

/-- `record[xor(n, 2*n)+1-n]` -/
def P2168297331575930861.Spec : Prop :=
  ∀ n, P2168297331575930861.a n = A118113 n

end A118113

/-! ## A118113.P14827695894694618064

`record[1-(n-xor(n, 2*n))]`
-/

namespace A118113.P14827695894694618064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((n : ℤ) - (Nat.xor n (2 * n) : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118113.P14827695894694618064

namespace A118113

/-- `record[1-(n-xor(n, 2*n))]` -/
def P14827695894694618064.Spec : Prop :=
  ∀ n, P14827695894694618064.a n = A118113 n

end A118113

/-! ## A118113.P11843995187639556034

`record[abs(or(n, -(2*n+1)))]`
-/

namespace A118113.P11843995187639556034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor (n : ℤ) (-(2 * n + 1 : ℤ))|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118113.P11843995187639556034

namespace A118113

/-- `record[abs(or(n, -(2*n+1)))]` -/
def P11843995187639556034.Spec : Prop :=
  ∀ n, P11843995187639556034.a n = A118113 n

end A118113

/-! ## A118113.P10137099831366258181

`record[-or(n, -(2*n+1))]`
-/

namespace A118113.P10137099831366258181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor (n : ℤ) (-(2 * n + 1 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118113.P10137099831366258181

namespace A118113

/-- `record[-or(n, -(2*n+1))]` -/
def P10137099831366258181.Spec : Prop :=
  ∀ n, P10137099831366258181.a n = A118113 n

end A118113

/-!
# A118114: a(n) = binomial(3n,n) mod((n+1)(n+2)).

The programs for A118114, the canonical program `A118114.P13781720791104605517` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118114 has offset 1).

The definition of A118114 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(3*(n+1), n+1)%((n+2)*(n+3))` (program `A118114.P13781720791104605517`, by `A118114.P13781720791104605517.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A118114.P13781720791104605517

`C(3*(n+1), n+1)%((n+2)*(n+3))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118114

/-- `C(3*(n+1), n+1)%((n+2)*(n+3))` -/
def P13781720791104605517.Spec : Prop :=
  ∀ n, (P13781720791104605517.a n : ℤ) = A118114 (n + 1)

theorem P13781720791104605517.correct : P13781720791104605517.Spec := by
  intro n
  simp only [A118114, Nat.add_sub_cancel]

end A118114

/-! ## A118114.P15009263647752041763

`Δ[A188675(n)]%A180291(n+3)`
-/

namespace A118114.P15009263647752041763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188675 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A180291 (n + 3))

end

end A118114.P15009263647752041763

namespace A118114

/-- `Δ[A188675(n)]%A180291(n+3)` -/
def P15009263647752041763.Spec : Prop :=
  ∀ n, P15009263647752041763.a n = A118114 (n + 1)

end A118114

/-! ## A118114.P17803072872865847372

`A005809(n+1)%A002378(n+2)`
-/

namespace A118114.P17803072872865847372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005809 (n + 1)) (A002378 (n + 2))

end

end A118114.P17803072872865847372

namespace A118114

/-- `A005809(n+1)%A002378(n+2)` -/
def P17803072872865847372.Spec : Prop :=
  ∀ n, P17803072872865847372.a n = A118114 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17803072872865847372.correct : P17803072872865847372.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118114] [A118114.P17803072872865847372.a, A118114.P13781720791104605517.a] [A002378, A002378.P6342434596694243671.a, A005809, A005809.P15087077436016713419.a]

end A118114

/-! ## A118114.P11415859897165711926

`A065942(2*(n+1))%A002378(n+2)`
-/

namespace A118114.P11415859897165711926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065942 (2 * (n + 1))) (A002378 (n + 2))

end

end A118114.P11415859897165711926

namespace A118114

/-- `A065942(2*(n+1))%A002378(n+2)` -/
def P11415859897165711926.Spec : Prop :=
  ∀ n, P11415859897165711926.a n = A118114 (n + 1)

end A118114

/-! ## A118114.P16326500388555391274

`A005809(A014682(2*(n+1)))%A182531(2*n+5)`
-/

namespace A118114.P16326500388555391274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005809 (A014682 (2 * (n + 1))).toNat) (A182531 (2 * n + 5))

end

end A118114.P16326500388555391274

namespace A118114

/-- `A005809(A014682(2*(n+1)))%A182531(2*n+5)` -/
def P16326500388555391274.Spec : Prop :=
  ∀ n, P16326500388555391274.a n = A118114 (n + 1)

end A118114

/-! ## A118114.P4846703228676885900

`A092392(A046092(n+1))%A002378(n+2)`
-/

namespace A118114.P4846703228676885900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A092392 (A046092 (n + 1)).toNat) (A002378 (n + 2))

end

end A118114.P4846703228676885900

namespace A118114

/-- `A092392(A046092(n+1))%A002378(n+2)` -/
def P4846703228676885900.Spec : Prop :=
  ∀ n, P4846703228676885900.a n = A118114 (n + 1)

end A118114

/-!
# A118115: Partial sums of n concatenated n times.

The programs for A118115, there is no canonical definition to state claims against.
-/

/-! ## A118115.P6333856886010307285

`∑[A000461(1+n)]`
-/

namespace A118115.P6333856886010307285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000461 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118115.P6333856886010307285

/-! ## A118115.P3187734485560555828

`∑[(1+n)*A078191(n+1)]`
-/

namespace A118115.P3187734485560555828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A078191 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118115.P3187734485560555828

/-! ## A118115.P1821450638413378341

`∑[record[A000461(A126759(n))]]`
-/

namespace A118115.P1821450638413378341
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000461 (A126759 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118115.P1821450638413378341

/-! ## A118115.P9731627906104578135

`∑[record[A000461(A158416(n))]]`
-/

namespace A118115.P9731627906104578135
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000461 (A158416 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118115.P9731627906104578135

/-! ## A118115.P6980027103715996405

`∑[record[A000461(A195663(n))]]`
-/

namespace A118115.P6980027103715996405
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000461 (A195663 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118115.P6980027103715996405

/-!
# A118116: a(n) = n concatenated n^2 times.

The programs for A118116, there is no canonical definition to state claims against.
-/

/-! ## A118116.P17264604036599582734

`(n+1)*A000042((n+1)²)`
-/

namespace A118116.P17264604036599582734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000042 ((n + 1) ^ 2)

end

end A118116.P17264604036599582734

/-! ## A118116.P427160333447673453

`(n+1)*A002275((n+1)²)`
-/

namespace A118116.P427160333447673453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A002275 ((n + 1) ^ 2)

end

end A118116.P427160333447673453

/-! ## A118116.P7673612030183465506

`A053422((n+1)²)/(n+1)`
-/

namespace A118116.P7673612030183465506
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053422 ((n + 1) ^ 2) : ℚ) / (n + 1 : ℚ)

end

end A118116.P7673612030183465506

/-!
# A118117: Concatenate n F(n) times.

The programs for A118117, there is no canonical definition to state claims against.
-/

/-! ## A118117.P6519145304992208322

`(1+n)*A108047(1+n)`
-/

namespace A118117.P6519145304992208322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A108047 (1 + n)

end

end A118117.P6519145304992208322

/-! ## A118117.P4901389760055241646

`(n+1)*A131293(n+1)`
-/

namespace A118117.P4901389760055241646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A131293 (n + 1)

end

end A118117.P4901389760055241646

/-! ## A118117.P3230915054791091671

`lcm(n+1, A108047(n+1))`
-/

namespace A118117.P3230915054791091671
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 1 : ℤ) (A108047 (n + 1))

end

end A118117.P3230915054791091671

/-! ## A118117.P17346479669842474139

`(n+1)*A214326(∑[n+1])`
-/

namespace A118117.P17346479669842474139
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A214326 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A118117.P17346479669842474139

/-! ## A118117.P9125424897946651751

`A214679(∑[1+n])*(n+1)`
-/

namespace A118117.P9125424897946651751
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214679 (∑ j ∈ Finset.range (n + 1), f1 j) * (n + 1 : ℤ)

end

end A118117.P9125424897946651751

/-!
# A118118: Composite numbers that always remain composite when a single decimal digit of the number is changed.

The programs for A118118, there is no canonical definition to state claims against.
-/

/-! ## A118118.P14746924093154407601

`eq[0, A209252(n)]`
-/

namespace A118118.P14746924093154407601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209252 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A118118.P14746924093154407601

/-! ## A118118.P7601939706717906071

`A192545(2*n+3-A233583(n+1))`
-/

namespace A118118.P7601939706717906071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192545 ((2 * n + 3 : ℤ) - A233583 (n + 1)).toNat

end

end A118118.P7601939706717906071

/-! ## A118118.P3840864906830248244

`record[A192545(n+1)%A050662(2*n+1)²]`
-/

namespace A118118.P3840864906830248244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A192545 (n + 1)) (A050662 (2 * n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118118.P3840864906830248244

/-!
# A118120: Nonnegative values x of solutions (x, y) to the Diophantine equation x^2+(x+17)^2 = y^2.

The programs for A118120, the canonical program `A118120.P13724231124771855263` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118120 has offset 0).

The definition of A118120 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118120.P13724231124771855263

`6*a(n-3)-a(n-6)+34` with `a(0)=0, a(1)=7, a(2)=28, a(3)=51, a(4)=88, a(5)=207`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118120

/-- `6*a(n-3)-a(n-6)+34` -/
def P13724231124771855263.Spec : Prop :=
  ∀ n, P13724231124771855263.a n = A118120 n

theorem P13724231124771855263.correct : P13724231124771855263.Spec := by
  intro n
  simp only [A118120]

end A118120

/-! ## A118120.P4015593279942526607

`ogf((7x+21x^2+23x^3-5x^4-7x^5-5x^6)/(1-x-6x^3+6x^4+x^6-x^7))`
-/

namespace A118120.P4015593279942526607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 7, 21, 23, -5, -7, -5] [1, -1, 0, -6, 6, 0, 1, -1] n

end

end A118120.P4015593279942526607

namespace A118120

/-- `ogf((7x+21x^2+23x^3-5x^4-7x^5-5x^6)/(1-x-6x^3+6x^4+x^6-x^7))` -/
def P4015593279942526607.Spec : Prop :=
  ∀ n, P4015593279942526607.a n = A118120 n

/-- Found by the tactic `generating_function`. -/
theorem P4015593279942526607.correct : P4015593279942526607.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A118120, Nat.add_sub_cancel, A118120.P4015593279942526607.a, A118120.P13724231124771855263.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A118120

/-! ## A118120.P801681552357721479

`A129289(n+1)+A129544(n+1)-A185394(n+1)`
-/

namespace A118120.P801681552357721479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129289 (n + 1) + (A129544 (n + 1) - A185394 (n + 1))

end

end A118120.P801681552357721479

namespace A118120

/-- `A129289(n+1)+A129544(n+1)-A185394(n+1)` -/
def P801681552357721479.Spec : Prop :=
  ∀ n, P801681552357721479.a n = A118120 n

end A118120

/-! ## A118120.P13671401714035854995

`A130608(n+1)+A130005(n+1)-A130646(n+1)`
-/

namespace A118120.P13671401714035854995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130608 (n + 1) + A130005 (n + 1) - A130646 (n + 1)

end

end A118120.P13671401714035854995

namespace A118120

/-- `A130608(n+1)+A130005(n+1)-A130646(n+1)` -/
def P13671401714035854995.Spec : Prop :=
  ∀ n, P13671401714035854995.a n = A118120 n

end A118120

/-! ## A118120.P4550776631348735523

`eq[A076600(n), A171891(A171891(n+1))]`
-/

namespace A118120.P4550776631348735523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076600 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171891 (A171891 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A118120.P4550776631348735523

namespace A118120

/-- `eq[A076600(n), A171891(A171891(n+1))]` -/
def P4550776631348735523.Spec : Prop :=
  ∀ n, (P4550776631348735523.a n : ℤ) = A118120 n

end A118120

/-!
# A118121: Roman numeral complexity of n.

The programs for A118121, there is no canonical definition to state claims against.
-/

/-! ## A118121.P4426551884222915934

`A006968(gcd(n+3, A099963(∏{e}[n+1, 2*#+1]))+n)`
-/

namespace A118121.P4426551884222915934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006968 (Int.gcd (n + 3 : ℤ) (A099963 (∏ p ∈ Nat.primeFactors (f1 n), (2 * Nat.factorization (f1 n) p + 1))) + n)

end

end A118121.P4426551884222915934

/-! ## A118121.P1462049202396264025

`A269624(n+1)+A122841(A113340(n))`
-/

namespace A118121.P1462049202396264025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269624 (n + 1) + A122841 (A113340 n).toNat

end

end A118121.P1462049202396264025

/-! ## A118121.P5655312774089424141

`A006968(n+1)-A102681(A290480(n+1))`
-/

namespace A118121.P5655312774089424141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006968 (n + 1) - A102681 (A290480 (n + 1)).toNat

end

end A118121.P5655312774089424141

/-! ## A118121.P15826911763286918813

`A092196(A093783(n+1))-A102681(A290480(n+1))`
-/

namespace A118121.P15826911763286918813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092196 (A093783 (n + 1)).toNat - A102681 (A290480 (n + 1)).toNat

end

end A118121.P15826911763286918813

/-! ## A118121.P5532731420939292775

`xor(A006968(n+1), A335520(A007444(n+1)))`
-/

namespace A118121.P5532731420939292775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A006968 (n + 1)) (A335520 (A007444 (n + 1)).toNat)

end

end A118121.P5532731420939292775

/-!
# A118123: a(n) = number of k's such that prime(n+1) = prime(n) + (prime(n) mod k).

The programs for A118123, there is no canonical definition to state claims against.
-/

/-! ## A118123.P14727759922763505789

`A008334(2^A117563(n+1))`
-/

namespace A118123.P14727759922763505789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008334 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A117563 (n + 1) : ℤ))).toNat

end

end A118123.P14727759922763505789

/-! ## A118123.P6937879094417412449

`A091304(2^A117563(n+1))`
-/

namespace A118123.P6937879094417412449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091304 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A117563 (n + 1) : ℤ))).toNat

end

end A118123.P6937879094417412449

/-! ## A118123.P1998109333552538638

`A293435(2^A117563(n+1))`
-/

namespace A118123.P1998109333552538638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293435 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A117563 (n + 1) : ℤ))).toNat

end

end A118123.P1998109333552538638

/-! ## A118123.P848656050411712303

`A001222(∑{d}[2^A117563(n+1), #])`
-/

namespace A118123.P848656050411712303
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A117563 (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d)

end

end A118123.P848656050411712303

/-! ## A118123.P13060544603899748324

`A001221(A026644(A117563(n+1)))`
-/

namespace A118123.P13060544603899748324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A026644 (A117563 (n + 1)).toNat).toNat

end

end A118123.P13060544603899748324

/-!
# A118124: Triangle T(n,m) = (n+m)^2+n+m+41, read by rows.

The programs for A118124, the canonical program `A118124.P575237331421040210` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118124 has offset 0).

The definition of A118124 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(row(n)+col(n))²+row(n)+col(n)+41` (program `A118124.P575237331421040210`, by `A118124.P575237331421040210.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A118124.P575237331421040210

`(row(n)+col(n))²+row(n)+col(n)+41`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118124

/-- `(row(n)+col(n))²+row(n)+col(n)+41` -/
def P575237331421040210.Spec : Prop :=
  ∀ n, (P575237331421040210.a n : ℤ) = A118124 n

theorem P575237331421040210.correct : P575237331421040210.Spec := by
  intro n
  simp only [A118124]

end A118124

/-! ## A118124.P4151752229420395429

`A202018(row(n)+col(n))`
-/

namespace A118124.P4151752229420395429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202018 (SequenceMachineLib.triRow n + SequenceMachineLib.triCol n)

end

end A118124.P4151752229420395429

namespace A118124

/-- `A202018(row(n)+col(n))` -/
def P4151752229420395429.Spec : Prop :=
  ∀ n, P4151752229420395429.a n = A118124 n

/-- Found by the tactic `unfold_references`. -/
theorem P4151752229420395429.correct : P4151752229420395429.Spec := by
  intro n
  simp only [A118124, Nat.add_sub_cancel, A118124.P4151752229420395429.a, A118124.P575237331421040210.a, A202018, A202018.P5130107977223247330.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A118124

/-! ## A118124.P665225477860261275

`A002378(col(n)+row(n))+41`
-/

namespace A118124.P665225477860261275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 (SequenceMachineLib.triCol n + SequenceMachineLib.triRow n) + 41

end

end A118124.P665225477860261275

namespace A118124

/-- `A002378(col(n)+row(n))+41` -/
def P665225477860261275.Spec : Prop :=
  ∀ n, P665225477860261275.a n = A118124 n

/-- Found by the tactic `unfold_references`. -/
theorem P665225477860261275.correct : P665225477860261275.Spec := by
  intro n
  simp only [A118124, Nat.add_sub_cancel, A118124.P665225477860261275.a, A118124.P575237331421040210.a, A002378, A002378.P6342434596694243671.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A118124

/-! ## A118124.P15033072702411996185

`A342253(A051162(n)+5)`
-/

namespace A118124.P15033072702411996185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342253 (A051162 n + 5).toNat

end

end A118124.P15033072702411996185

namespace A118124

/-- `A342253(A051162(n)+5)` -/
def P15033072702411996185.Spec : Prop :=
  ∀ n, P15033072702411996185.a n = A118124 n

end A118124

/-! ## A118124.P10958327156656245749

`A060566(A051162(n)+40)`
-/

namespace A118124.P10958327156656245749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060566 (A051162 n + 40).toNat

end

end A118124.P10958327156656245749

namespace A118124

/-- `A060566(A051162(n)+40)` -/
def P10958327156656245749.Spec : Prop :=
  ∀ n, P10958327156656245749.a n = A118124 n

end A118124

/-! ## A118124.P4770977766066083759

`A002378(2*n-A063656(n))+41`
-/

namespace A118124.P4770977766066083759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 ((2 * n : ℤ) - A063656 n).toNat + 41

end

end A118124.P4770977766066083759

namespace A118124

/-- `A002378(2*n-A063656(n))+41` -/
def P4770977766066083759.Spec : Prop :=
  ∀ n, P4770977766066083759.a n = A118124 n

end A118124

/-!
# A118125: Difference between the even Lucky numbers (A045954) minus the odd Lucky numbers (A000959).

The programs for A118125, there is no canonical definition to state claims against.
-/

/-! ## A118125.P4258823435842360204

`A000959(1+n)-A045954(n+1)`
-/

namespace A118125.P4258823435842360204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000959 (1 + n) - A045954 (n + 1)

end

end A118125.P4258823435842360204

/-! ## A118125.P5790860394512869862

`sqrt(A032598(1+n))-A045954(n+1)`
-/

namespace A118125.P5790860394512869862
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A032598 (1 + n) : ℝ) - (A045954 (n + 1) : ℝ)

end

end A118125.P5790860394512869862

/-! ## A118125.P9321815963397055574

`A000959(n+1)-2*A045989(n+1)`
-/

namespace A118125.P9321815963397055574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000959 (n + 1) - 2 * A045989 (n + 1)

end

end A118125.P9321815963397055574

/-! ## A118125.P31176860214741925

`A139269(1+n)/2-A045954(n+1)`
-/

namespace A118125.P31176860214741925
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139269 (1 + n) : ℚ) / 2 - (A045954 (n + 1) : ℚ)

end

end A118125.P31176860214741925

/-! ## A118125.P873826458621103976

`col(2*A032598(n+1))-A045954(n+1)`
-/

namespace A118125.P873826458621103976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol (2 * A032598 (n + 1)).toNat : ℤ) - A045954 (n + 1)

end

end A118125.P873826458621103976

/-! ## A118125.P10160507196557386306

`2*A049781(n+1)-1-A045954(n+1)`
-/

namespace A118125.P10160507196557386306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A049781 (n + 1) - 1 - A045954 (n + 1)

end

end A118125.P10160507196557386306

/-! ## A118125.P13860733309006595107

`A000040(n+1)+A032600(n+1)-A045954(n+1)`
-/

namespace A118125.P13860733309006595107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + (A032600 (n + 1) - A045954 (n + 1))

end

end A118125.P13860733309006595107

/-! ## A118125.P9154742182447983794

`A032602(n+1)-(A045954(n+1)+A000040(n+1))`
-/

namespace A118125.P9154742182447983794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032602 (n + 1) - (A045954 (n + 1) + A000040 (n + 1))

end

end A118125.P9154742182447983794

/-! ## A118125.P18297541008176394984

`A032601(n+1)/A000040(n+1)-A045954(n+1)`
-/

namespace A118125.P18297541008176394984
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032601 (n + 1) : ℚ) / (A000040 (n + 1) : ℚ) - (A045954 (n + 1) : ℚ)

end

end A118125.P18297541008176394984

/-! ## A118125.P14153638369908782489

`eq[1, A145649(n+1)]+1-A045954(n+1)`
-/

namespace A118125.P14153638369908782489
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145649 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) + (1 - A045954 (n + 1))

end

end A118125.P14153638369908782489

/-! ## A118125.P17369489952901407853

`A004273(A049781(n+1))-A045954(n+1)`
-/

namespace A118125.P17369489952901407853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A049781 (n + 1)).toNat - A045954 (n + 1)

end

end A118125.P17369489952901407853

/-! ## A118125.P15653912863043687779

`A000720(A032605(n+1))-A045954(n+1)`
-/

namespace A118125.P15653912863043687779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A032605 (n + 1)).toNat - A045954 (n + 1)

end

end A118125.P15653912863043687779

/-! ## A118125.P15219658660539736020

`A255553(record[A020639(2*n+1)])-A045954(n+1)`
-/

namespace A118125.P15219658660539736020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255553 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat - A045954 (n + 1)

end

end A118125.P15219658660539736020

/-! ## A118125.P16234412005886356320

`A255545(∑[n+1])-A045954(n+1)`
-/

namespace A118125.P16234412005886356320
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255545 (∑ j ∈ Finset.range (n + 1), f1 j) - A045954 (n + 1)

end

end A118125.P16234412005886356320

/-!
# A118126: Lucky numbers (A000959) at which records in first differences (A031883) occur.

The programs for A118126, there is no canonical definition to state claims against.
-/

/-! ## A118126.P17532146951392123741

`A031884(A171923(n+1)/2)`
-/

namespace A118126.P17532146951392123741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031884 (SequenceMachineLib.roundAway ((A171923 (n + 1) : ℚ) / 2)).toNat

end

end A118126.P17532146951392123741

/-! ## A118126.P3408524212046640703

`A000959(A171924(1+n))`
-/

namespace A118126.P3408524212046640703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000959 (A171924 (1 + n)).toNat

end

end A118126.P3408524212046640703

/-!
# A118127: Number of quasigroups of order <= n.

The programs for A118127, there is no canonical definition to state claims against.
-/

/-! ## A118127.P16465653894502527474

`∑[A057991(n)]`
-/

namespace A118127.P16465653894502527474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057991 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A118127.P16465653894502527474

/-! ## A118127.P8621479965330272255

`A057991(A028310(n))+a(n-1)` with `a(0)=1`
-/

namespace A118127.P8621479965330272255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A057991 (A028310 n).toNat + a (n - 1)

end

end A118127.P8621479965330272255

/-! ## A118127.P14249636669561389367

`A057991(abs(A274922(n)))+a(n-1)` with `a(0)=1`
-/

namespace A118127.P14249636669561389367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A057991 |A274922 n|.toNat + a (n - 1)

end

end A118127.P14249636669561389367

/-! ## A118127.P16814753131303150867

`∑{d}[A000079(n), A057991(A001222(#))]`
-/

namespace A118127.P16814753131303150867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A057991 (A001222 d).toNat

end

end A118127.P16814753131303150867

/-!
# A118128: Numbers n such that the sum of the first n odd composites is palindromic in base 2.

The programs for A118128, there is no canonical definition to state claims against.
-/

/-! ## A118128.P802155306142166147

`eq[1, A303534(A163631(n+1))]`
-/

namespace A118128.P802155306142166147
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303534 (A163631 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A118128.P802155306142166147

/-! ## A118128.P6131240396727862436

`A085392(2*n+2^p?[comp[n²]]-1)`
-/

namespace A118128.P6131240396727862436
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085392 ((2 * n : ℤ) + ((2 ^ f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - 1)).toNat

end

end A118128.P6131240396727862436

/-!
# A118130: Composite lucky numbers whose divisors are also lucky numbers.

The programs for A118130, there is no canonical definition to state claims against.
-/

/-! ## A118130.P3790024800118543277

`∩[A031879(n+1), A043772(n+2)]`
-/

namespace A118130.P3790024800118543277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031879 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043772 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118130.P3790024800118543277

/-! ## A118130.P9528167374981611195

`filter[A043772(1+n), A066247(#)]`
-/

namespace A118130.P9528167374981611195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043772 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A118130.P9528167374981611195

/-! ## A118130.P6504300490676411435

`filter[A043772(n+1), A202238(#)]`
-/

namespace A118130.P6504300490676411435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043772 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A118130.P6504300490676411435

/-! ## A118130.P9254064995691818856

`filter[A043772(n+1), A323162(#)]`
-/

namespace A118130.P9254064995691818856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043772 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A118130.P9254064995691818856

/-! ## A118130.P17016573985862265903

`filter[A043772(n+2), A005171(#)]`
-/

namespace A118130.P17016573985862265903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043772 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A118130.P17016573985862265903

/-! ## A118130.P7728012578053715832

`filter[A043772(n+2), A292438(#)]`
-/

namespace A118130.P7728012578053715832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043772 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A118130.P7728012578053715832

/-! ## A118130.P4242115514843111506

`∩[A023886(n+1), A043772(n+1)]`
-/

namespace A118130.P4242115514843111506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023886 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043772 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118130.P4242115514843111506

/-! ## A118130.P18213498564137931769

`∩[A043772(n+1), A053795(n+1)]`
-/

namespace A118130.P18213498564137931769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043772 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053795 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118130.P18213498564137931769

/-! ## A118130.P16959818498041138171

`∩[A043772(n+1), A067887(n+1)]`
-/

namespace A118130.P16959818498041138171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043772 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067887 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118130.P16959818498041138171

/-! ## A118130.P2512020559524260989

`∩[A043772(n+1), A071904(n+1)]`
-/

namespace A118130.P2512020559524260989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043772 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118130.P2512020559524260989

/-! ## A118130.P1809727898276264080

`∩[A043772(n+1), A270574(n+1)]`
-/

namespace A118130.P1809727898276264080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043772 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270574 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118130.P1809727898276264080

/-! ## A118130.P10076626216547822307

`∩[A043772(n+1), A078505(n+1)]`
-/

namespace A118130.P10076626216547822307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043772 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118130.P10076626216547822307

/-! ## A118130.P15460732991018241538

`filter[A043772(n+1), A174898(#)]`
-/

namespace A118130.P15460732991018241538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043772 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174898 (f1 j).toNat = 1) n)

end

end A118130.P15460732991018241538

/-! ## A118130.P9698858898785775205

`∩[A002808(n+1), A043772(n+1)]`
-/

namespace A118130.P9698858898785775205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043772 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118130.P9698858898785775205

/-! ## A118130.P16777334360372648470

`∩[A043772(n+1), A168645(n+1)]`
-/

namespace A118130.P16777334360372648470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043772 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168645 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118130.P16777334360372648470

/-! ## A118130.P17559524120845847626

`∩[A039769(n+1), A043772(n+1)]`
-/

namespace A118130.P17559524120845847626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039769 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043772 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118130.P17559524120845847626

/-! ## A118130.P16295418771166600318

`∩[A043772(n+1), A058957(n+1)]`
-/

namespace A118130.P16295418771166600318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043772 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058957 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118130.P16295418771166600318

/-! ## A118130.P14575697301570244133

`∩[A043772(n+1), A125493(n+1)]`
-/

namespace A118130.P14575697301570244133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043772 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125493 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118130.P14575697301570244133

/-! ## A118130.P359365947357246451

`∩[A333312(n+1), A043772(n+1)]`
-/

namespace A118130.P359365947357246451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333312 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043772 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118130.P359365947357246451

/-! ## A118130.P8274125445629560909

`∩[A043772(n+1), A063989(n+1)]`
-/

namespace A118130.P8274125445629560909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043772 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063989 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118130.P8274125445629560909

/-!
# A118133: Least concatenation of n to have exactly n prime factors with multiplicity.

The programs for A118133, there is no canonical definition to state claims against.
-/

/-! ## A118133.P2107806279185166245

`(n+1)*A130556(A095114(2*(n+1)))`
-/

namespace A118133.P2107806279185166245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A130556 (A095114 (2 * (n + 1))).toNat

end

end A118133.P2107806279185166245

/-!
# A118134: Primes p such that 4p is the sum of two consecutive primes.

The programs for A118134, there is no canonical definition to state claims against.
-/

/-! ## A118134.P5881943991700454606

`A075277(1+n)/2`
-/

namespace A118134.P5881943991700454606
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A075277 (1 + n) : ℚ) / 2

end

end A118134.P5881943991700454606

/-! ## A118134.P14506291781215932824

`p?[A390789(n+1)]`
-/

namespace A118134.P14506291781215932824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390789 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A118134.P14506291781215932824

/-! ## A118134.P2073146391623178698

`filter[A390789(n+1), A010051(#)]`
-/

namespace A118134.P2073146391623178698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390789 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A118134.P2073146391623178698

/-! ## A118134.P16058487461622544892

`record[A020639(A072568(n+1)/2)]`
-/

namespace A118134.P16058487461622544892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (SequenceMachineLib.roundAway ((A072568 (n + 1) : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118134.P16058487461622544892

/-! ## A118134.P17928328614719523657

`∩[A000040(n+1), A390789(n+1)]`
-/

namespace A118134.P17928328614719523657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390789 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118134.P17928328614719523657

/-! ## A118134.P6714849020339239220

`∩[A008578(n+1), A390789(n+1)]`
-/

namespace A118134.P6714849020339239220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390789 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118134.P6714849020339239220

/-! ## A118134.P11271383729370874277

`∩[A001747(n+1), A072568(n+1)]/2`
-/

namespace A118134.P11271383729370874277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001747 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072568 (n + 1)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A118134.P11271383729370874277

/-! ## A118134.P10090322208354647951

`∩[A072568(n+1), A100484(n+1)]/2`
-/

namespace A118134.P10090322208354647951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072568 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100484 (n + 1)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A118134.P10090322208354647951

/-! ## A118134.P6626192313043697923

`∩[A072568(n+1), A161344(n+1)]/2`
-/

namespace A118134.P6626192313043697923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072568 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161344 (n + 1)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A118134.P6626192313043697923

/-! ## A118134.P10275241980026921835

`∩[A072568(n+1), A157931(n+1)]/2`
-/

namespace A118134.P10275241980026921835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072568 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157931 (n + 1)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A118134.P10275241980026921835

/-! ## A118134.P11231393948686202007

`∩[A072568(n+1), A253106(n+1)]/2`
-/

namespace A118134.P11231393948686202007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072568 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253106 (n + 1)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A118134.P11231393948686202007

/-! ## A118134.P13534139657578521729

`∩[A072568(n+1), A318990(n+1)]/2`
-/

namespace A118134.P13534139657578521729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072568 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318990 (n + 1)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A118134.P13534139657578521729

/-! ## A118134.P15942686011535248155

`A069483(A098016(n+1))`
-/

namespace A118134.P15942686011535248155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069483 (A098016 (n + 1)).toNat

end

end A118134.P15942686011535248155

/-! ## A118134.P2180412923764944186

`∩[A100484(n+1), A162800(n)]/2`
-/

namespace A118134.P2180412923764944186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100484 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162800 n

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A118134.P2180412923764944186

/-! ## A118134.P8721096440796200858

`∩[A161344(n+1), A162800(n)]/2`
-/

namespace A118134.P8721096440796200858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162800 n

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A118134.P8721096440796200858

/-! ## A118134.P2436260194965002004

`∩[A001747(n+1), A024675(n+1)]/2`
-/

namespace A118134.P2436260194965002004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001747 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024675 (n + 1)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A118134.P2436260194965002004

/-! ## A118134.P5335157097494125538

`∩[A024675(n+1), A100484(n+1)]/2`
-/

namespace A118134.P5335157097494125538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024675 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100484 (n + 1)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A118134.P5335157097494125538

/-!
# A118136: a(n) = 2 + (2*n! mod n+1).

The programs for A118136, the canonical program `A118136.P4093465269379081240` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118136 has offset 0).

The definition of A118136 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118136.P4093465269379081240

`2+(2*n!)%(n+1)`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118136

/-- `2+(2*n!)%(n+1)` -/
def P4093465269379081240.Spec : Prop :=
  ∀ n, (P4093465269379081240.a n : ℤ) = A118136 n

theorem P4093465269379081240.correct : P4093465269379081240.Spec := by
  intro n
  simp only [A118136]

end A118136

/-! ## A118136.P17190409734920740903

`abs(1-∑{p}[1+n, C(#, n)])+1`
-/

namespace A118136.P17190409734920740903
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.choose p n : ℕ) : ℤ)| + 1

end

end A118136.P17190409734920740903

namespace A118136

/-- `abs(1-∑{p}[1+n, C(#, n)])+1` -/
def P17190409734920740903.Spec : Prop :=
  ∀ n, P17190409734920740903.a n = A118136 n

end A118136

/-! ## A118136.P5589921455440673900

`n^C(C(2, ∑{e}[n+1, #]), 2)+1`
-/

namespace A118136.P5589921455440673900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ Nat.choose (Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) 2 + 1

end

end A118136.P5589921455440673900

namespace A118136

/-- `n^C(C(2, ∑{e}[n+1, #]), 2)+1` -/
def P5589921455440673900.Spec : Prop :=
  ∀ n, (P5589921455440673900.a n : ℤ) = A118136 n

end A118136

/-! ## A118136.P16625411845664625064

`C(n, C(C(2, ∑{e}[n+1, #]), 2))+1`
-/

namespace A118136.P16625411845664625064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (Nat.choose (Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) 2) + 1

end

end A118136.P16625411845664625064

namespace A118136

/-- `C(n, C(C(2, ∑{e}[n+1, #]), 2))+1` -/
def P16625411845664625064.Spec : Prop :=
  ∀ n, (P16625411845664625064.a n : ℤ) = A118136 n

end A118136

/-! ## A118136.P7114518588949133143

`(n-1)*char[p?[or(1, n)]-1]+2`
-/

namespace A118136.P7114518588949133143
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) + 2

end

end A118136.P7114518588949133143

namespace A118136

/-- `(n-1)*char[p?[or(1, n)]-1]+2` -/
def P7114518588949133143.Spec : Prop :=
  ∀ n, P7114518588949133143.a n = A118136 n

end A118136

/-! ## A118136.P9972202923285080218

`n^∑{p}[n+1, val(#, n+1)]+1`
-/

namespace A118136.P9972202923285080218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ (∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation p (n + 1)) + 1

end

end A118136.P9972202923285080218

namespace A118136

/-- `n^∑{p}[n+1, val(#, n+1)]+1` -/
def P9972202923285080218.Spec : Prop :=
  ∀ n, (P9972202923285080218.a n : ℤ) = A118136 n

end A118136

/-! ## A118136.P5432306363343273890

`n^∑{p}[n+1, C(#, n+1)]+1`
-/

namespace A118136.P5432306363343273890
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.choose p (n + 1)) + 1

end

end A118136.P5432306363343273890

namespace A118136

/-- `n^∑{p}[n+1, C(#, n+1)]+1` -/
def P5432306363343273890.Spec : Prop :=
  ∀ n, (P5432306363343273890.a n : ℤ) = A118136 n

end A118136

/-! ## A118136.P18154390591136696627

`gcd(n, 1-∑{p}[n+1, C(#, n)])+1`
-/

namespace A118136.P18154390591136696627
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (1 - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.choose p n : ℕ) : ℤ)) + 1

end

end A118136.P18154390591136696627

namespace A118136

/-- `gcd(n, 1-∑{p}[n+1, C(#, n)])+1` -/
def P18154390591136696627.Spec : Prop :=
  ∀ n, (P18154390591136696627.a n : ℤ) = A118136 n

end A118136

/-! ## A118136.P2721703965836432936

`(n-1)*char[p?[2*n+1]-1]+2`
-/

namespace A118136.P2721703965836432936
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) + 2

end

end A118136.P2721703965836432936

namespace A118136

/-- `(n-1)*char[p?[2*n+1]-1]+2` -/
def P2721703965836432936.Spec : Prop :=
  ∀ n, P2721703965836432936.a n = A118136 n

end A118136

/-! ## A118136.P14141871745895252123

`(n-1)%∏{d}[∑{p}[n+1, C(#, n)], #]+2`
-/

namespace A118136.P14141871745895252123
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.choose p n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) - 1) ((∏ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) + 2

end

end A118136.P14141871745895252123

namespace A118136

/-- `(n-1)%∏{d}[∑{p}[n+1, C(#, n)], #]+2` -/
def P14141871745895252123.Spec : Prop :=
  ∀ n, P14141871745895252123.a n = A118136 n

end A118136

/-! ## A118136.P12726507136765444365

`gcd(n, A014684(n+1))+1`
-/

namespace A118136.P12726507136765444365
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A014684 (n + 1)) + 1

end

end A118136.P12726507136765444365

namespace A118136

/-- `gcd(n, A014684(n+1))+1` -/
def P12726507136765444365.Spec : Prop :=
  ∀ n, (P12726507136765444365.a n : ℤ) = A118136 n

end A118136

/-! ## A118136.P15978662585188724193

`A007918(A014973(n+1))`
-/

namespace A118136.P15978662585188724193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007918 (A014973 (n + 1)).toNat

end

end A118136.P15978662585188724193

namespace A118136

/-- `A007918(A014973(n+1))` -/
def P15978662585188724193.Spec : Prop :=
  ∀ n, P15978662585188724193.a n = A118136 n

end A118136

/-! ## A118136.P5647611598119414136

`A051697(A055672(n+1))`
-/

namespace A118136.P5647611598119414136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051697 (A055672 (n + 1)).toNat

end

end A118136.P5647611598119414136

namespace A118136

/-- `A051697(A055672(n+1))` -/
def P5647611598119414136.Spec : Prop :=
  ∀ n, P5647611598119414136.a n = A118136 n

end A118136

/-! ## A118136.P5073072427126693626

`A039649(A089026(n+1))`
-/

namespace A118136.P5073072427126693626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039649 (A089026 (n + 1)).toNat

end

end A118136.P5073072427126693626

namespace A118136

/-- `A039649(A089026(n+1))` -/
def P5073072427126693626.Spec : Prop :=
  ∀ n, P5073072427126693626.a n = A118136 n

end A118136

/-! ## A118136.P7879286713750427320

`A077018(A061397(n+1))`
-/

namespace A118136.P7879286713750427320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077018 (A061397 (n + 1)).toNat

end

end A118136.P7879286713750427320

namespace A118136

/-- `A077018(A061397(n+1))` -/
def P7879286713750427320.Spec : Prop :=
  ∀ n, P7879286713750427320.a n = A118136 n

end A118136

/-! ## A118136.P14049080013006680107

`A151800(A166260(n+1))`
-/

namespace A118136.P14049080013006680107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A166260 (n + 1)).toNat

end

end A118136.P14049080013006680107

namespace A118136

/-- `A151800(A166260(n+1))` -/
def P14049080013006680107.Spec : Prop :=
  ∀ n, P14049080013006680107.a n = A118136 n

end A118136

/-! ## A118136.P4808719795013772963

`A006530(2*A014973(n+1))`
-/

namespace A118136.P4808719795013772963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (2 * A014973 (n + 1)).toNat

end

end A118136.P4808719795013772963

namespace A118136

/-- `A006530(2*A014973(n+1))` -/
def P4808719795013772963.Spec : Prop :=
  ∀ n, P4808719795013772963.a n = A118136 n

end A118136

/-! ## A118136.P3675667176849451900

`A089026(n+1)+A005171(n+1)`
-/

namespace A118136.P3675667176849451900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089026 (n + 1) + A005171 (n + 1)

end

end A118136.P3675667176849451900

namespace A118136

/-- `A089026(n+1)+A005171(n+1)` -/
def P3675667176849451900.Spec : Prop :=
  ∀ n, P3675667176849451900.a n = A118136 n

end A118136

/-! ## A118136.P4209350422776020718

`A113636(A140706(A135681(n+1)))`
-/

namespace A118136.P4209350422776020718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113636 (A140706 (A135681 (n + 1)).toNat).toNat

end

end A118136.P4209350422776020718

namespace A118136

/-- `A113636(A140706(A135681(n+1)))` -/
def P4209350422776020718.Spec : Prop :=
  ∀ n, P4209350422776020718.a n = A118136 n

end A118136

/-! ## A118136.P12436879425251500841

`A000040(A026233(n+1)-A066246(n+1))`
-/

namespace A118136.P12436879425251500841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A026233 (n + 1) - A066246 (n + 1)).toNat

end

end A118136.P12436879425251500841

namespace A118136

/-- `A000040(A026233(n+1)-A066246(n+1))` -/
def P12436879425251500841.Spec : Prop :=
  ∀ n, P12436879425251500841.a n = A118136 n

end A118136

/-!
# A118137: Sum of decimal digits of two successive natural numbers.

The programs for A118137, the canonical program `A118137.P7047369831656418636` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118137 has offset 0).

The definition of A118137 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118137.P7047369831656418636

`A007953(n)+A007953(n+1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A118137

/-- `A007953(n)+A007953(n+1)` -/
def P7047369831656418636.Spec : Prop :=
  ∀ n, P7047369831656418636.a n = A118137 n

theorem P7047369831656418636.correct : P7047369831656418636.Spec := by
  intro n
  simp only [A118137]

end A118137

/-! ## A118137.P8991541577136665109

`∑{digits}[1+n, #]+∑{digits}[n, #]`
-/

namespace A118137.P8991541577136665109
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum + ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).sum

end

end A118137.P8991541577136665109

namespace A118137

/-- `∑{digits}[1+n, #]+∑{digits}[n, #]` -/
def P8991541577136665109.Spec : Prop :=
  ∀ n, (P8991541577136665109.a n : ℤ) = A118137 n

/-- Found by the tactic `unfold_references`. -/
theorem P8991541577136665109.correct : P8991541577136665109.Spec := by
  intro n
  simp only [A118137, Nat.add_sub_cancel, A118137.P8991541577136665109.f1, A118137.P8991541577136665109.f2, A118137.P8991541577136665109.a, A118137.P7047369831656418636.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A118137

/-! ## A118137.P14913967474553729359

`∑{digits}[A127421(n+1), #]`
-/

namespace A118137.P14913967474553729359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127421 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A118137.P14913967474553729359

namespace A118137

/-- `∑{digits}[A127421(n+1), #]` -/
def P14913967474553729359.Spec : Prop :=
  ∀ n, (P14913967474553729359.a n : ℤ) = A118137 n

end A118137

/-! ## A118137.P12759932484354994392

`∑{digits}[A127423(n+1), #]`
-/

namespace A118137.P12759932484354994392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127423 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A118137.P12759932484354994392

namespace A118137

/-- `∑{digits}[A127423(n+1), #]` -/
def P12759932484354994392.Spec : Prop :=
  ∀ n, (P12759932484354994392.a n : ℤ) = A118137 n

end A118137

/-! ## A118137.P5940558176407792787

`∑{digits}[n, #]+Δ[A037123(n)]`
-/

namespace A118137.P5940558176407792787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037123 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum : ℕ) : ℤ) + (f2 (n + 1) - f2 n)

end

end A118137.P5940558176407792787

namespace A118137

/-- `∑{digits}[n, #]+Δ[A037123(n)]` -/
def P5940558176407792787.Spec : Prop :=
  ∀ n, P5940558176407792787.a n = A118137 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5940558176407792787.correct : P5940558176407792787.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118137] [A118137.P5940558176407792787.f1, A118137.P5940558176407792787.f2, A118137.P5940558176407792787.a, A118137.P7047369831656418636.a] [A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A037123, A037123.P656767004676487668.f2, A037123.P656767004676487668.f1, A037123.P656767004676487668.a]

end A118137

/-! ## A118137.P11896919296377064952

`∑{digits}[1-A020338(n+1), #]`
-/

namespace A118137.P11896919296377064952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A020338 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A118137.P11896919296377064952

namespace A118137

/-- `∑{digits}[1-A020338(n+1), #]` -/
def P11896919296377064952.Spec : Prop :=
  ∀ n, (P11896919296377064952.a n : ℤ) = A118137 n

end A118137

/-! ## A118137.P3865395400534524660

`∑{digits}[2-A001704(n+1), #]`
-/

namespace A118137.P3865395400534524660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A001704 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A118137.P3865395400534524660

namespace A118137

/-- `∑{digits}[2-A001704(n+1), #]` -/
def P3865395400534524660.Spec : Prop :=
  ∀ n, (P3865395400534524660.a n : ℤ) = A118137 n

end A118137

/-! ## A118137.P5909047092453078295

`A007953(n)+Δ[A037123(n)]`
-/

namespace A118137.P5909047092453078295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037123 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n + (f1 (n + 1) - f1 n)

end

end A118137.P5909047092453078295

namespace A118137

/-- `A007953(n)+Δ[A037123(n)]` -/
def P5909047092453078295.Spec : Prop :=
  ∀ n, P5909047092453078295.a n = A118137 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5909047092453078295.correct : P5909047092453078295.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A118137] [A118137.P5909047092453078295.f1, A118137.P5909047092453078295.a, A118137.P7047369831656418636.a] [A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A037123, A037123.P656767004676487668.f2, A037123.P656767004676487668.f1, A037123.P656767004676487668.a]

end A118137

/-! ## A118137.P9761590059041742852

`A169805(n)+Δ[A007953(n)]`
-/

namespace A118137.P9761590059041742852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169805 n + (f1 (n + 1) - f1 n)

end

end A118137.P9761590059041742852

namespace A118137

/-- `A169805(n)+Δ[A007953(n)]` -/
def P9761590059041742852.Spec : Prop :=
  ∀ n, P9761590059041742852.a n = A118137 n

/-- Found by the tactic `unfold_references`. -/
theorem P9761590059041742852.correct : P9761590059041742852.Spec := by
  intro n
  simp only [A118137, Nat.add_sub_cancel, A118137.P9761590059041742852.f1, A118137.P9761590059041742852.a, A118137.P7047369831656418636.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A169805, A169805.P17977796700678006772.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A118137

/-! ## A118137.P9596899853321577000

`log2(A329562(n+1)*A329562(n))`
-/

namespace A118137.P9596899853321577000
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A329562 (n + 1) * A329562 n : ℝ)

end

end A118137.P9596899853321577000

namespace A118137

/-- `log2(A329562(n+1)*A329562(n))` -/
def P9596899853321577000.Spec : Prop :=
  ∀ n, P9596899853321577000.a n = (A118137 n : ℝ)

end A118137

/-! ## A118137.P16936649323356343577

`Δ[A062028(n)]+A169805(n)-1`
-/

namespace A118137.P16936649323356343577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062028 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (A169805 n - 1)

end

end A118137.P16936649323356343577

namespace A118137

/-- `Δ[A062028(n)]+A169805(n)-1` -/
def P16936649323356343577.Spec : Prop :=
  ∀ n, P16936649323356343577.a n = A118137 n

/-- Found by the tactic `unfold_references`. -/
theorem P16936649323356343577.correct : P16936649323356343577.Spec := by
  intro n
  simp only [A118137, Nat.add_sub_cancel, A118137.P16936649323356343577.f1, A118137.P16936649323356343577.a, A118137.P7047369831656418636.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A062028, A062028.P8420805724104474199.a, A169805, A169805.P17977796700678006772.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A118137

/-! ## A118137.P6895680154600583327

`A062028(n+1)-A160941(n+1)`
-/

namespace A118137.P6895680154600583327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062028 (n + 1) - A160941 (n + 1)

end

end A118137.P6895680154600583327

namespace A118137

/-- `A062028(n+1)-A160941(n+1)` -/
def P6895680154600583327.Spec : Prop :=
  ∀ n, P6895680154600583327.a n = A118137 n

/-- Found by the tactic `unfold_references`. -/
theorem P6895680154600583327.correct : P6895680154600583327.Spec := by
  intro n
  simp only [A118137, Nat.add_sub_cancel, A118137.P6895680154600583327.a, A118137.P7047369831656418636.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A062028, A062028.P8420805724104474199.a, A160941, A160941.P9371930000718311877.f1, A160941.P9371930000718311877.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A118137

/-! ## A118137.P1078867657204351671

`∑{digits}[A184989(n+1), #]`
-/

namespace A118137.P1078867657204351671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184989 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A118137.P1078867657204351671

namespace A118137

/-- `∑{digits}[A184989(n+1), #]` -/
def P1078867657204351671.Spec : Prop :=
  ∀ n, (P1078867657204351671.a n : ℤ) = A118137 n

end A118137

/-! ## A118137.P3133551140164397135

`A169805(n)+1-Δ[A066568(n)]`
-/

namespace A118137.P3133551140164397135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066568 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169805 n + (1 - (f1 (n + 1) - f1 n))

end

end A118137.P3133551140164397135

namespace A118137

/-- `A169805(n)+1-Δ[A066568(n)]` -/
def P3133551140164397135.Spec : Prop :=
  ∀ n, P3133551140164397135.a n = A118137 n

/-- Found by the tactic `unfold_references`. -/
theorem P3133551140164397135.correct : P3133551140164397135.Spec := by
  intro n
  simp only [A118137, Nat.add_sub_cancel, A118137.P3133551140164397135.f1, A118137.P3133551140164397135.a, A118137.P7047369831656418636.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A066568, A066568.P9469533663660008085.a, A169805, A169805.P17977796700678006772.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A118137

/-! ## A118137.P15752728910746935109

`A160939(n+1)-A066568(n+1)`
-/

namespace A118137.P15752728910746935109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160939 (n + 1) - A066568 (n + 1)

end

end A118137.P15752728910746935109

namespace A118137

/-- `A160939(n+1)-A066568(n+1)` -/
def P15752728910746935109.Spec : Prop :=
  ∀ n, P15752728910746935109.a n = A118137 n

/-- Found by the tactic `unfold_references`. -/
theorem P15752728910746935109.correct : P15752728910746935109.Spec := by
  intro n
  simp only [A118137, Nat.add_sub_cancel, A118137.P15752728910746935109.a, A118137.P7047369831656418636.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A066568, A066568.P9469533663660008085.a, A160939, A160939.P10335950988782502839.a, A062028, A062028.P8420805724104474199.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A118137

/-! ## A118137.P16897510016249757554

`A001281(A169805(n+1)+A169805(n))`
-/

namespace A118137.P16897510016249757554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A169805 (n + 1) + A169805 n).toNat

end

end A118137.P16897510016249757554

namespace A118137

/-- `A001281(A169805(n+1)+A169805(n))` -/
def P16897510016249757554.Spec : Prop :=
  ∀ n, P16897510016249757554.a n = A118137 n

end A118137

/-! ## A118137.P10553264256703673910

`A004525(A169805(n+1)+A169805(n))`
-/

namespace A118137.P10553264256703673910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A169805 (n + 1) + A169805 n).toNat

end

end A118137.P10553264256703673910

namespace A118137

/-- `A004525(A169805(n+1)+A169805(n))` -/
def P10553264256703673910.Spec : Prop :=
  ∀ n, P10553264256703673910.a n = A118137 n

end A118137

/-! ## A118137.P8916448887676182675

`A006370(A169805(n+1)+A169805(n))`
-/

namespace A118137.P8916448887676182675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 (A169805 (n + 1) + A169805 n).toNat

end

end A118137.P8916448887676182675

namespace A118137

/-- `A006370(A169805(n+1)+A169805(n))` -/
def P8916448887676182675.Spec : Prop :=
  ∀ n, P8916448887676182675.a n = A118137 n

end A118137

/-! ## A118137.P16505448567082515651

`A078898(A169805(n+1)+A169805(n))`
-/

namespace A118137.P16505448567082515651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A169805 (n + 1) + A169805 n).toNat

end

end A118137.P16505448567082515651

namespace A118137

/-- `A078898(A169805(n+1)+A169805(n))` -/
def P16505448567082515651.Spec : Prop :=
  ∀ n, P16505448567082515651.a n = A118137 n

end A118137

/-! ## A118137.P229387890515942339

`∑{digits}[A075003(2*n+1), #]`
-/

namespace A118137.P229387890515942339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075003 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A118137.P229387890515942339

namespace A118137

/-- `∑{digits}[A075003(2*n+1), #]` -/
def P229387890515942339.Spec : Prop :=
  ∀ n, (P229387890515942339.a n : ℤ) = A118137 n

end A118137

/-!
# A118138: Sum of factorials of prime factors, with multiplicity.

The programs for A118138, there is no canonical definition to state claims against.
-/

/-! ## A118138.P522623874993214462

`∑{p}[n+2, val(n+2, #)*#!]`
-/

namespace A118138.P522623874993214462
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation (n + 2) p * Nat.factorial p

end

end A118138.P522623874993214462

/-! ## A118138.P3847926988318423554

`A276075(A064988(n+2))`
-/

namespace A118138.P3847926988318423554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276075 (A064988 (n + 2)).toNat

end

end A118138.P3847926988318423554

/-! ## A118138.P3012858676226283918

`∑{e}[A074736(n+2), #!]`
-/

namespace A118138.P3012858676226283918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074736 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorial (Nat.factorization (f1 n).natAbs p)

end

end A118138.P3012858676226283918

/-! ## A118138.P9487418695771354391

`∑{e}[A074736(n+2), A000142(#)]`
-/

namespace A118138.P9487418695771354391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074736 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A000142 (Nat.factorization (f1 n).natAbs p)

end

end A118138.P9487418695771354391

/-! ## A118138.P6057662031690532995

`∑{e}[A074736(n+2), A276075(A000040(#))]`
-/

namespace A118138.P6057662031690532995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074736 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A276075 (A000040 (Nat.factorization (f1 n).natAbs p)).toNat

end

end A118138.P6057662031690532995

/-!
# A118139: Numbers expressible as the sum of two triangular numbers in at least two different ways.

The programs for A118139, the canonical program `A118139.P15269754510804949913` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118139 has offset 1).

The definition of A118139 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2196 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A118139.P15269754510804949913

`lt[1, A052343(n)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A118139

/-- `lt[1, A052343(n)]` -/
def P15269754510804949913.Spec : Prop :=
  ∀ n, (P15269754510804949913.a n : ℤ) = A118139 (n + 1)

theorem P15269754510804949913.correct : P15269754510804949913.Spec := by
  intro n
  simp only [A118139, Nat.add_sub_cancel]

end A118139

/-! ## A118139.P10747594936288850305

`lt[2, A008441(n)]`
-/

namespace A118139.P10747594936288850305
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008441 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A118139.P10747594936288850305

namespace A118139

/-- `lt[2, A008441(n)]` -/
def P10747594936288850305.Spec : Prop :=
  ∀ n, (P10747594936288850305.a n : ℤ) = A118139 (n + 1)

end A118139

/-! ## A118139.P17756765371311152509

`lt[1, A052344(n)+A010054(n)]`
-/

namespace A118139.P17756765371311152509
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052344 n + A010054 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A118139.P17756765371311152509

namespace A118139

/-- `lt[1, A052344(n)+A010054(n)]` -/
def P17756765371311152509.Spec : Prop :=
  ∀ n, (P17756765371311152509.a n : ℤ) = A118139 (n + 1)

end A118139

/-! ## A118139.P16828196904773212980

`lt[2, abs(A134343(n))]`
-/

namespace A118139.P16828196904773212980
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A134343 n|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A118139.P16828196904773212980

namespace A118139

/-- `lt[2, abs(A134343(n))]` -/
def P16828196904773212980.Spec : Prop :=
  ∀ n, (P16828196904773212980.a n : ℤ) = A118139 (n + 1)

end A118139

/-! ## A118139.P15596486787405199187

`lt[1, A067661(A134343(n)²)]`
-/

namespace A118139.P15596486787405199187
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067661 (A134343 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A118139.P15596486787405199187

namespace A118139

/-- `lt[1, A067661(A134343(n)²)]` -/
def P15596486787405199187.Spec : Prop :=
  ∀ n, (P15596486787405199187.a n : ℤ) = A118139 (n + 1)

end A118139

/-! ## A118139.P17660856324161890190

`lt[2, A116604(2*n)]`
-/

namespace A118139.P17660856324161890190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116604 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A118139.P17660856324161890190

namespace A118139

/-- `lt[2, A116604(2*n)]` -/
def P17660856324161890190.Spec : Prop :=
  ∀ n, (P17660856324161890190.a n : ℤ) = A118139 (n + 1)

end A118139

/-! ## A118139.P16818699693323305775

`lt[2, A129447(2*n)]`
-/

namespace A118139.P16818699693323305775
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129447 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A118139.P16818699693323305775

namespace A118139

/-- `lt[2, A129447(2*n)]` -/
def P16818699693323305775.Spec : Prop :=
  ∀ n, (P16818699693323305775.a n : ℤ) = A118139 (n + 1)

end A118139

/-! ## A118139.P1696690746620708354

`lt[2, A138741(2*n)]`
-/

namespace A118139.P1696690746620708354
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138741 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A118139.P1696690746620708354

namespace A118139

/-- `lt[2, A138741(2*n)]` -/
def P1696690746620708354.Spec : Prop :=
  ∀ n, (P1696690746620708354.a n : ℤ) = A118139 (n + 1)

end A118139

/-! ## A118139.P11392544901595917603

`lt[2, A116604(n)]/2`
-/

namespace A118139.P11392544901595917603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116604 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℚ) / 2

end

end A118139.P11392544901595917603

namespace A118139

/-- `lt[2, A116604(n)]/2` -/
def P11392544901595917603.Spec : Prop :=
  ∀ n, P11392544901595917603.a n = (A118139 (n + 1) : ℚ)

end A118139

/-! ## A118139.P5743707423682965760

`lt[2, A129447(n)]/2`
-/

namespace A118139.P5743707423682965760
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129447 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℚ) / 2

end

end A118139.P5743707423682965760

namespace A118139

/-- `lt[2, A129447(n)]/2` -/
def P5743707423682965760.Spec : Prop :=
  ∀ n, P5743707423682965760.a n = (A118139 (n + 1) : ℚ)

end A118139

/-! ## A118139.P1740238933926536483

`∪[A089982(n+1), A185979(n+1)]`
-/

namespace A118139.P1740238933926536483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089982 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185979 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A118139.P1740238933926536483

namespace A118139

/-- `∪[A089982(n+1), A185979(n+1)]` -/
def P1740238933926536483.Spec : Prop :=
  ∀ n, (P1740238933926536483.a n : ℤ) = A118139 (n + 1)

end A118139

/-! ## A118139.P2279317473594311984

`lt[1, A000161(2*n+1)]/2`
-/

namespace A118139.P2279317473594311984
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000161 (2 * n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℚ) / 2

end

end A118139.P2279317473594311984

namespace A118139

/-- `lt[1, A000161(2*n+1)]/2` -/
def P2279317473594311984.Spec : Prop :=
  ∀ n, P2279317473594311984.a n = (A118139 (n + 1) : ℚ)

end A118139

/-! ## A118139.P12996231976345828713

`lt[1, A025435(2*n+1)]/2`
-/

namespace A118139.P12996231976345828713
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025435 (2 * n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℚ) / 2

end

end A118139.P12996231976345828713

namespace A118139

/-- `lt[1, A025435(2*n+1)]/2` -/
def P12996231976345828713.Spec : Prop :=
  ∀ n, P12996231976345828713.a n = (A118139 (n + 1) : ℚ)

end A118139

/-! ## A118139.P13201330699230507521

`lt[2, A000925(2*n+1)]/2`
-/

namespace A118139.P13201330699230507521
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000925 (2 * n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℚ) / 2

end

end A118139.P13201330699230507521

namespace A118139

/-- `lt[2, A000925(2*n+1)]/2` -/
def P13201330699230507521.Spec : Prop :=
  ∀ n, P13201330699230507521.a n = (A118139 (n + 1) : ℚ)

end A118139

/-! ## A118139.P9061780550284585377

`lt[2, A002654(2*n+1)]/2`
-/

namespace A118139.P9061780550284585377
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002654 (2 * n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℚ) / 2

end

end A118139.P9061780550284585377

namespace A118139

/-- `lt[2, A002654(2*n+1)]/2` -/
def P9061780550284585377.Spec : Prop :=
  ∀ n, P9061780550284585377.a n = (A118139 (n + 1) : ℚ)

end A118139

/-! ## A118139.P8987914054055025676

`lt[2, A035184(2*n+1)]/2`
-/

namespace A118139.P8987914054055025676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035184 (2 * n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℚ) / 2

end

end A118139.P8987914054055025676

namespace A118139

/-- `lt[2, A035184(2*n+1)]/2` -/
def P8987914054055025676.Spec : Prop :=
  ∀ n, P8987914054055025676.a n = (A118139 (n + 1) : ℚ)

end A118139

/-! ## A118139.P6678840593002432766

`lt[2, A113446(2*n+1)]/2`
-/

namespace A118139.P6678840593002432766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113446 (2 * n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℚ) / 2

end

end A118139.P6678840593002432766

namespace A118139

/-- `lt[2, A113446(2*n+1)]/2` -/
def P6678840593002432766.Spec : Prop :=
  ∀ n, P6678840593002432766.a n = (A118139 (n + 1) : ℚ)

end A118139

/-! ## A118139.P13658507137347255448

`lt[2, A134013(2*n+1)]/2`
-/

namespace A118139.P13658507137347255448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134013 (2 * n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℚ) / 2

end

end A118139.P13658507137347255448

namespace A118139

/-- `lt[2, A134013(2*n+1)]/2` -/
def P13658507137347255448.Spec : Prop :=
  ∀ n, P13658507137347255448.a n = (A118139 (n + 1) : ℚ)

end A118139

/-! ## A118139.P2748735140045306987

`lt[2, A138950(2*n+1)]/2`
-/

namespace A118139.P2748735140045306987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138950 (2 * n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℚ) / 2

end

end A118139.P2748735140045306987

namespace A118139

/-- `lt[2, A138950(2*n+1)]/2` -/
def P2748735140045306987.Spec : Prop :=
  ∀ n, P2748735140045306987.a n = (A118139 (n + 1) : ℚ)

end A118139

/-! ## A118139.P9403361881674619519

`lt[2, A138952(2*n+1)]/2`
-/

namespace A118139.P9403361881674619519
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138952 (2 * n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℚ) / 2

end

end A118139.P9403361881674619519

namespace A118139

/-- `lt[2, A138952(2*n+1)]/2` -/
def P9403361881674619519.Spec : Prop :=
  ∀ n, P9403361881674619519.a n = (A118139 (n + 1) : ℚ)

end A118139

/-!
# A118140: Index of A005846(n) in the primes.

The programs for A118140, the canonical program `A118140.P12957162562243664885` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118140 has offset 1).

The definition of A118140 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A005846, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A118140.P12957162562243664885

`A000720(A005846(n+1))`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A118140

/-- `A000720(A005846(n+1))` -/
def P12957162562243664885.Spec : Prop :=
  ∀ n, P12957162562243664885.a n = A118140 (n + 1)

theorem P12957162562243664885.correct : P12957162562243664885.Spec := by
  intro n
  simp only [A118140, Nat.add_sub_cancel]

end A118140

/-! ## A118140.P16544364364209257436

`A000720(p?[n²+41+n])`
-/

namespace A118140.P16544364364209257436
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 41 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A118140.P16544364364209257436

namespace A118140

/-- `A000720(p?[n²+41+n])` -/
def P16544364364209257436.Spec : Prop :=
  ∀ n, P16544364364209257436.a n = A118140 (n + 1)

end A118140

/-! ## A118140.P1930414318704118682

`record[A061395(or(1, n²+40+n))]`
-/

namespace A118140.P1930414318704118682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (Nat.lor 1 (n ^ 2 + 40 + n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118140.P1930414318704118682

namespace A118140

/-- `record[A061395(or(1, n²+40+n))]` -/
def P1930414318704118682.Spec : Prop :=
  ∀ n, P1930414318704118682.a n = A118140 (n + 1)

end A118140

/-! ## A118140.P13523860319041782090

`record[A061395(A202018(n))]`
-/

namespace A118140.P13523860319041782090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A202018 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118140.P13523860319041782090

namespace A118140

/-- `record[A061395(A202018(n))]` -/
def P13523860319041782090.Spec : Prop :=
  ∀ n, P13523860319041782090.a n = A118140 (n + 1)

end A118140

/-! ## A118140.P7993211502240401927

`A061395(A005846(1+n))`
-/

namespace A118140.P7993211502240401927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A005846 (1 + n)).toNat

end

end A118140.P7993211502240401927

namespace A118140

/-- `A061395(A005846(1+n))` -/
def P7993211502240401927.Spec : Prop :=
  ∀ n, P7993211502240401927.a n = A118140 (n + 1)

end A118140

/-! ## A118140.P7879629673473852304

`A304818(A005846(gcd((n+1)², ∑[2*n])))`
-/

namespace A118140.P7879629673473852304
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304818 (A005846 (Nat.gcd ((n + 1) ^ 2) (∑ j ∈ Finset.range (n + 1), f1 j))).toNat

end

end A118140.P7879629673473852304

namespace A118140

/-- `A304818(A005846(gcd((n+1)², ∑[2*n])))` -/
def P7879629673473852304.Spec : Prop :=
  ∀ n, P7879629673473852304.a n = A118140 (n + 1)

end A118140

/-!
# A118142: Numbers k such that a perfect k X k parity pattern exists.

The programs for A118142, there is no canonical definition to state claims against.
-/

/-! ## A118142.P4818504456094176721

`lt[A196008(n+1), A165738(n+1)+1]`
-/

namespace A118142.P4818504456094176721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196008 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165738 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A118142.P4818504456094176721

/-! ## A118142.P6015506103454887206

`lt[A075464(n+1), A159257(2*n+1)²]`
-/

namespace A118142.P6015506103454887206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075464 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159257 (2 * n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A118142.P6015506103454887206

/-! ## A118142.P7760287980067861046

`lt[A145827(n+2), A326083(A165738(n+1))]`
-/

namespace A118142.P7760287980067861046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145827 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326083 (A165738 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A118142.P7760287980067861046

/-! ## A118142.P3631466231692837195

`lt[A349990(n+2), A165738(n+1)]`
-/

namespace A118142.P3631466231692837195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349990 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165738 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A118142.P3631466231692837195

/-! ## A118142.P17071041958151463250

`lt[A178431(n+1)+3, A165738(n+1)]`
-/

namespace A118142.P17071041958151463250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178431 (n + 1) + 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165738 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A118142.P17071041958151463250

/-!
# A118143: Numbers k for which there exists a perfect k X k parity pattern with 8-fold symmetry.

The programs for A118143, there is no canonical definition to state claims against.
-/

/-! ## A118143.P8057642820051033141

`∩[A047262(n+1), A118142(n+1)]`
-/

namespace A118143.P8057642820051033141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047262 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118142 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A118143.P8057642820051033141

/-!
# A118144: Numbers of prime factors of l, where l is defined in A118534.

The programs for A118144, the canonical program `A118144.P6043349205603033379` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118144 has offset 1).

The definition of A118144 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A118144.P6043349205603033379

`∑{e}[A118534(1+n), #]`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A118144

/-- `∑{e}[A118534(1+n), #]` -/
def P6043349205603033379.Spec : Prop :=
  ∀ n, (P6043349205603033379.a n : ℤ) = A118144 (n + 1)

theorem P6043349205603033379.correct : P6043349205603033379.Spec := by
  intro n
  simp only [A118144, Nat.add_sub_cancel]

end A118144

/-! ## A118144.P2557442268451854843

`∑{e}[A117078(n+1)*A117563(n+1), #]`
-/

namespace A118144.P2557442268451854843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117078 (n + 1) * A117563 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A118144.P2557442268451854843

namespace A118144

/-- `∑{e}[A117078(n+1)*A117563(n+1), #]` -/
def P2557442268451854843.Spec : Prop :=
  ∀ n, (P2557442268451854843.a n : ℤ) = A118144 (n + 1)

end A118144

/-! ## A118144.P4038345013272158711

`∑{e}[lcm(A062234(n+1), A117078(n+1)), #]`
-/

namespace A118144.P4038345013272158711
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A062234 (n + 1)) (A117078 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A118144.P4038345013272158711

namespace A118144

/-- `∑{e}[lcm(A062234(n+1), A117078(n+1)), #]` -/
def P4038345013272158711.Spec : Prop :=
  ∀ n, (P4038345013272158711.a n : ℤ) = A118144 (n + 1)

end A118144

/-! ## A118144.P10602192488063229355

`A001222(or(1, A118534(n+1)))`
-/

namespace A118144.P10602192488063229355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (Int.lor 1 (A118534 (n + 1))).toNat

end

end A118144.P10602192488063229355

namespace A118144

/-- `A001222(or(1, A118534(n+1)))` -/
def P10602192488063229355.Spec : Prop :=
  ∀ n, P10602192488063229355.a n = A118144 (n + 1)

end A118144

/-! ## A118144.P12390614885537283841

`∑{e}[A062234(n+1)%A195586(n), #]`
-/

namespace A118144.P12390614885537283841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A062234 (n + 1)) (A195586 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A118144.P12390614885537283841

namespace A118144

/-- `∑{e}[A062234(n+1)%A195586(n), #]` -/
def P12390614885537283841.Spec : Prop :=
  ∀ n, (P12390614885537283841.a n : ℤ) = A118144 (n + 1)

end A118144

/-!
# A118145: Start with 1 and repeatedly reverse the digits and add 47 to get the next term.

The programs for A118145, there is no canonical definition to state claims against.
-/

/-! ## A118145.P3305669007587572727

`A004086(a(n-1))+47` with `a(0)=1`
-/

namespace A118145.P3305669007587572727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004086 (a (n - 1)).toNat + 47

end

end A118145.P3305669007587572727

/-!
# A118146: Start with 1 and repeatedly reverse the digits and add 49 to get the next term.

The programs for A118146, there is no canonical definition to state claims against.
-/

/-! ## A118146.P8268983171319257430

`A004086(a(n-1))+49` with `a(0)=1`
-/

namespace A118146.P8268983171319257430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004086 (a (n - 1)).toNat + 49

end

end A118146.P8268983171319257430

/-!
# A118147: Start with 1 and repeatedly reverse the digits and add 50 to get the next term.

The programs for A118147, there is no canonical definition to state claims against.
-/

/-! ## A118147.P4164249471801101390

`A004086(a(n-1))+50` with `a(0)=1`
-/

namespace A118147.P4164249471801101390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004086 (a (n - 1)).toNat + 50

end

end A118147.P4164249471801101390

/-!
# A118148: Start with 1 and repeatedly reverse the digits and add 51 to get the next term.

The programs for A118148, there is no canonical definition to state claims against.
-/

/-! ## A118148.P12243395999901617924

`A004086(a(n-1))+51` with `a(0)=1`
-/

namespace A118148.P12243395999901617924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004086 (a (n - 1)).toNat + 51

end

end A118148.P12243395999901617924

/-!
# A118149: Start with 1 and repeatedly reverse the digits and add 52 to get the next term.

The programs for A118149, there is no canonical definition to state claims against.
-/

/-! ## A118149.P5232405946077637135

`A004086(a(n-1))+52` with `a(0)=1`
-/

namespace A118149.P5232405946077637135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004086 (a (n - 1)).toNat + 52

end

end A118149.P5232405946077637135

/-!
# A118150: Start with 1 and repeatedly reverse the digits and add 53 to get the next term.

The programs for A118150, there is no canonical definition to state claims against.
-/

/-! ## A118150.P10942643844091945215

`A004086(a(n-1))+55-4/2` with `a(0)=1`
-/

namespace A118150.P10942643844091945215
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A004086 (SequenceMachineLib.roundAway (a (n - 1))).toNat + 55 : ℚ) - (4 : ℚ) / 2

end

end A118150.P10942643844091945215

/-!
# A118151: Start with 1 and repeatedly reverse the digits and add 54 to get the next term.

The programs for A118151, there is no canonical definition to state claims against.
-/

/-! ## A118151.P11445327742666975689

`A004086(a(n-1))+54` with `a(0)=1`
-/

namespace A118151.P11445327742666975689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004086 (a (n - 1)).toNat + 54

end

end A118151.P11445327742666975689

/-!
# A118152: Start with 1 and repeatedly reverse the digits and add 56 to get the next term.

The programs for A118152, there is no canonical definition to state claims against.
-/

/-! ## A118152.P1809761699395134241

`A004086(a(n-1))+56` with `a(0)=1`
-/

namespace A118152.P1809761699395134241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004086 (a (n - 1)).toNat + 56

end

end A118152.P1809761699395134241

/-!
# A118153: Start with 1 and repeatedly reverse the digits and add 57 to get the next term.

The programs for A118153, there is no canonical definition to state claims against.
-/

/-! ## A118153.P4174299060075750183

`A004086(a(n-1))+57` with `a(0)=1`
-/

namespace A118153.P4174299060075750183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004086 (a (n - 1)).toNat + 57

end

end A118153.P4174299060075750183

/-!
# A118154: Start with 1 and repeatedly reverse the digits and add 58 to get the next term.

The programs for A118154, there is no canonical definition to state claims against.
-/

/-! ## A118154.P11349147521682362767

`A004086(a(n-1))+58` with `a(0)=1`
-/

namespace A118154.P11349147521682362767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004086 (a (n - 1)).toNat + 58

end

end A118154.P11349147521682362767

/-!
# A118155: Start with 1 and repeatedly reverse the digits and add 59 to get the next term.

The programs for A118155, there is no canonical definition to state claims against.
-/

/-! ## A118155.P14852971044013217235

`A004086(a(n-1))+59` with `a(0)=1`
-/

namespace A118155.P14852971044013217235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004086 (a (n - 1)).toNat + 59

end

end A118155.P14852971044013217235

/-!
# A118156: Start with 1 and repeatedly reverse the digits and add 61 to get the next term.

The programs for A118156, there is no canonical definition to state claims against.
-/

/-! ## A118156.P11296523334251529205

`A004086(a(n-1))+61` with `a(0)=1`
-/

namespace A118156.P11296523334251529205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004086 (a (n - 1)).toNat + 61

end

end A118156.P11296523334251529205

/-!
# A118157: Start with 1 and repeatedly reverse the digits and add 62 to get the next term.

The programs for A118157, there is no canonical definition to state claims against.
-/

/-! ## A118157.P16445070725946869528

`A004086(a(n-1))+62` with `a(0)=1`
-/

namespace A118157.P16445070725946869528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004086 (a (n - 1)).toNat + 62

end

end A118157.P16445070725946869528

/-!
# A118158: Start with 1 and repeatedly reverse the digits and add 63 to get the next term.

The programs for A118158, there is no canonical definition to state claims against.
-/

/-! ## A118158.P15922506610258309969

`A004086(a(n-1))+63` with `a(0)=1`
-/

namespace A118158.P15922506610258309969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004086 (a (n - 1)).toNat + 63

end

end A118158.P15922506610258309969

/-!
# A118159: Start with 1 and repeatedly reverse the digits and add 64 to get the next term.

The programs for A118159, there is no canonical definition to state claims against.
-/

/-! ## A118159.P10039345497700516907

`A004086(a(n-1))+64` with `a(0)=1`
-/

namespace A118159.P10039345497700516907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004086 (a (n - 1)).toNat + 64

end

end A118159.P10039345497700516907

/-!
# A118160: Start with 1 and repeatedly reverse the digits and add 48 to get the next term.

The programs for A118160, there is no canonical definition to state claims against.
-/

/-! ## A118160.P9542214661460049428

`A004086(a(n-1))+48` with `a(0)=1`
-/

namespace A118160.P9542214661460049428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004086 (a (n - 1)).toNat + 48

end

end A118160.P9542214661460049428

/-!
# A118161: Start with 1 and repeatedly reverse the digits and add 55 to get the next term.

The programs for A118161, there is no canonical definition to state claims against.
-/

/-! ## A118161.P14682032977412079906

`A004086(a(n-1))+55` with `a(0)=1`
-/

namespace A118161.P14682032977412079906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004086 (a (n - 1)).toNat + 55

end

end A118161.P14682032977412079906

/-!
# A118162: Start with 1 and repeatedly reverse the digits and add 60 to get the next term.

The programs for A118162, there is no canonical definition to state claims against.
-/

/-! ## A118162.P12242592933236642648

`A004086(a(n-1))+60` with `a(0)=1`
-/

namespace A118162.P12242592933236642648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004086 (a (n - 1)).toNat + 60

end

end A118162.P12242592933236642648

/-!
# A118163: Start with 1 and repeatedly reverse the digits and add 65 to get the next term.

The programs for A118163, there is no canonical definition to state claims against.
-/

/-! ## A118163.P15795325368322973020

`A004086(a(n-1))+65` with `a(0)=1`
-/

namespace A118163.P15795325368322973020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004086 (a (n - 1)).toNat + 65

end

end A118163.P15795325368322973020

/-!
# A118165: Smallest number m such that A118164(m) = n.

The programs for A118165, there is no canonical definition to state claims against.
-/

/-! ## A118165.P16277045420076302333

`Δ[record[A303217(A182076(n+1))]]`
-/

namespace A118165.P16277045420076302333
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303217 (A182076 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A118165.P16277045420076302333

/-! ## A118165.P11313822836966178894

`A166405(n)+A006530(A162656(n))`
-/

namespace A118165.P11313822836966178894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166405 n + A006530 (A162656 n).toNat

end

end A118165.P11313822836966178894

/-!
# A118166: Smallest term in the Hofstadter sequence A005243 having exactly n representations as sum of consecutive earlier terms.

The programs for A118166, there is no canonical definition to state claims against.
-/

/-! ## A118166.P7140725615379018314

`A005243(A118165(n))`
-/

namespace A118166.P7140725615379018314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005243 (A118165 n).toNat

end

end A118166.P7140725615379018314

/-!
# A118167: Minimum values of abs(x^x-n!) for given n.

The programs for A118167, there is no canonical definition to state claims against.
-/

/-! ## A118167.P11651600605616241437

`A367221(A187214(n+1)*A350356(n+1))`
-/

namespace A118167.P11651600605616241437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367221 (A187214 (n + 1) * A350356 (n + 1)).toNat

end

end A118167.P11651600605616241437

/-!
# A118168: a(n) = x for which abs(x^x-n!) is minimal.

The programs for A118168, there is no canonical definition to state claims against.
-/

/-! ## A118168.P17466093288401388790

`A214449(char[1]+abs(1-n))`
-/

namespace A118168.P17466093288401388790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214449 (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + |1 - (n : ℤ)|).toNat

end

end A118168.P17466093288401388790

/-! ## A118168.P13386652319074996165

`∑[char[A136432(n)+1]]+1`
-/

namespace A118168.P13386652319074996165
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136432 n + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A118168.P13386652319074996165

/-! ## A118168.P13419121009891177846

`∑[char[2+A064318(n)]]+1`
-/

namespace A118168.P13419121009891177846
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + A064318 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A118168.P13419121009891177846

/-! ## A118168.P11176430448055031979

`a(n-1)-A136432(a(n-1))+n` with `a(0)=1, a(1)=1`
-/

namespace A118168.P11176430448055031979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) - A136432 (a (n - 1)).toNat + (n : ℤ)

end

end A118168.P11176430448055031979

/-! ## A118168.P12952525621184895021

`a(A034876(n))*A214449(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A118168.P12952525621184895021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (A034876 n).toNat * A214449 (n - 1)

end

end A118168.P12952525621184895021

/-!
# A118169: Minimum values of abs(n^n-x!) for given n.

The programs for A118169, there is no canonical definition to state claims against.
-/

/-! ## A118169.P6096224170049897879

`n*A116598(A002294(n))`
-/

namespace A118169.P6096224170049897879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A116598 (A002294 n).toNat

end

end A118169.P6096224170049897879

/-! ## A118169.P238709781620685209

`n*A240009(A030983(n+3))`
-/

namespace A118169.P238709781620685209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A240009 (A030983 (n + 3)).toNat

end

end A118169.P238709781620685209

/-!
# A118170: x for which abs(n^n-x!) is minimal for given n.

The programs for A118170, there is no canonical definition to state claims against.
-/

/-! ## A118170.P573658781031290871

`A136432(n+1)-A020639(A102581(n+1))`
-/

namespace A118170.P573658781031290871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136432 (n + 1) - A020639 (A102581 (n + 1)).toNat

end

end A118170.P573658781031290871

/-! ## A118170.P13781162235846462770

`A136432(n+1)-A020639(A320246(n))`
-/

namespace A118170.P13781162235846462770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136432 (n + 1) - A020639 (A320246 n).toNat

end

end A118170.P13781162235846462770

/-! ## A118170.P7698240253452422123

`A184486(n+1)-A214090(A093687(n+1))`
-/

namespace A118170.P7698240253452422123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184486 (n + 1) - A214090 (A093687 (n + 1)).toNat

end

end A118170.P7698240253452422123

/-! ## A118170.P10028790947711565735

`gcd(A184486(n+1), A359591(A323329(n+1)))`
-/

namespace A118170.P10028790947711565735
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A184486 (n + 1)) (A359591 (A323329 (n + 1)).toNat)

end

end A118170.P10028790947711565735

/-! ## A118170.P15843404015591775226

`A028310(comp[A135899(n)+A135892(n)])`
-/

namespace A118170.P15843404015591775226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135899 n + A135892 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A118170.P15843404015591775226

/-!
# A118171: Decimal representation of n-th iteration of the Rule 158 elementary cellular automaton starting with a single black cell.

The programs for A118171, the canonical program `A118171.P4464571241303989112` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118171 has offset 0).

The definition of A118171 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118171.P3162897169243751991

`ogf((1+7x+12x^2-4x^3)/(1-17x^2+16x^4))`
-/

namespace A118171.P3162897169243751991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 7, 12, -4] [1, 0, -17, 0, 16] n

end

end A118171.P3162897169243751991

namespace A118171

/-- `ogf((1+7x+12x^2-4x^3)/(1-17x^2+16x^4))` -/
def P3162897169243751991.Spec : Prop :=
  ∀ n, P3162897169243751991.a n = A118171 n

/-- Found by the tactic `generating_function`. -/
theorem P3162897169243751991.correct : P3162897169243751991.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A118171, Nat.add_sub_cancel, A118171.P3162897169243751991.a, A118171.P4464571241303989112.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A118171

/-! ## A118171.P4464571241303989112

`17*a(n-2)-16*a(n-4)` with `a(0)=1, a(1)=7, a(2)=29, a(3)=115`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118171

/-- `17*a(n-2)-16*a(n-4)` -/
def P4464571241303989112.Spec : Prop :=
  ∀ n, P4464571241303989112.a n = A118171 n

theorem P4464571241303989112.correct : P4464571241303989112.Spec := by
  intro n
  simp only [A118171]

end A118171

/-! ## A118171.P5667801841795950163

`A030101(A267805(n))`
-/

namespace A118171.P5667801841795950163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 (A267805 n).toNat

end

end A118171.P5667801841795950163

namespace A118171

/-- `A030101(A267805(n))` -/
def P5667801841795950163.Spec : Prop :=
  ∀ n, P5667801841795950163.a n = A118171 n

end A118171

/-!
# A118173: Decimal representation of n-th iteration of the Rule 188 elementary cellular automaton starting with a single black cell.

The programs for A118173, the canonical program `A118173.P6148682795760503975` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118173 has offset 0).

The definition of A118173 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118173.P6148682795760503975

`a(n-2)+16*a(n-4)-16*a(n-6)` with `a(0)=1, a(1)=3, a(2)=5, a(3)=15, a(4)=29, a(5)=55`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118173

/-- `a(n-2)+16*a(n-4)-16*a(n-6)` -/
def P6148682795760503975.Spec : Prop :=
  ∀ n, P6148682795760503975.a n = A118173 n

theorem P6148682795760503975.correct : P6148682795760503975.Spec := by
  intro n
  simp only [A118173]

end A118173

/-! ## A118173.P14964820635294347710

`ogf((1+3x+4x^2+12x^3+8x^4-8x^5)/(1-x^2-16x^4+16x^6))`
-/

namespace A118173.P14964820635294347710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 4, 12, 8, -8] [1, 0, -1, 0, -16, 0, 16] n

end

end A118173.P14964820635294347710

namespace A118173

/-- `ogf((1+3x+4x^2+12x^3+8x^4-8x^5)/(1-x^2-16x^4+16x^6))` -/
def P14964820635294347710.Spec : Prop :=
  ∀ n, P14964820635294347710.a n = A118173 n

/-- Found by the tactic `generating_function`. -/
theorem P14964820635294347710.correct : P14964820635294347710.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A118173, Nat.add_sub_cancel, A118173.P14964820635294347710.a, A118173.P6148682795760503975.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A118173

/-! ## A118173.P6606276172870362188

`floor(28*4^n/15)+2^n-floor(28*2^n/15)*2^n`
-/

namespace A118173.P6606276172870362188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(28 * 4 ^ n : ℚ) / 15⌋ + (2 ^ n : ℤ) - ⌊(28 * 2 ^ n : ℚ) / 15⌋ * (2 ^ n : ℤ)

end

end A118173.P6606276172870362188

namespace A118173

/-- `floor(28*4^n/15)+2^n-floor(28*2^n/15)*2^n` -/
def P6606276172870362188.Spec : Prop :=
  ∀ n, P6606276172870362188.a n = A118173 n

end A118173

/-! ## A118173.P8415814653884800135

`or(2^n, and(∑[2^n]+2*4^n, floor(28*4^n/15)))`
-/

namespace A118173.P8415814653884800135
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (2 ^ n : ℤ) (Int.land ((∑ j ∈ Finset.range (n + 1), f1 j + 2 * 4 ^ n : ℕ) : ℤ) ⌊28 * ((4 ^ n : ℚ) / 15)⌋)

end

end A118173.P8415814653884800135

namespace A118173

/-- `or(2^n, and(∑[2^n]+2*4^n, floor(28*4^n/15)))` -/
def P8415814653884800135.Spec : Prop :=
  ∀ n, P8415814653884800135.a n = A118173 n

end A118173

/-! ## A118173.P14769390650350680934

`A265381(2*(n+2))%(1-A265381(n+4))`
-/

namespace A118173.P14769390650350680934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A265381 (2 * (n + 2))) (1 - A265381 (n + 4))

end

end A118173.P14769390650350680934

namespace A118173

/-- `A265381(2*(n+2))%(1-A265381(n+4))` -/
def P14769390650350680934.Spec : Prop :=
  ∀ n, P14769390650350680934.a n = A118173 n

end A118173

/-!
# A118174: Binary representation of n-th iteration of the Rule 188 elementary cellular automaton starting with a single black cell.

The programs for A118174, there is no canonical definition to state claims against.
-/

/-! ## A118174.P17954138399858166607

`A267853(A020703(n+1)-1)`
-/

namespace A118174.P17954138399858166607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267853 (A020703 (n + 1) - 1).toNat

end

end A118174.P17954138399858166607

/-! ## A118174.P713211538654399430

`A267853(A020703(2+n))`
-/

namespace A118174.P713211538654399430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267853 (A020703 (2 + n)).toNat

end

end A118174.P713211538654399430

/-! ## A118174.P1365290514596161684

`A307136(n+1)%A000034(A113340(n))`
-/

namespace A118174.P1365290514596161684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A307136 (n + 1)) (A000034 (A113340 n).toNat)

end

end A118174.P1365290514596161684

/-! ## A118174.P15070654478553215538

`and(A059841(A135797(n+1)), A113340(n))`
-/

namespace A118174.P15070654478553215538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A059841 (A135797 (n + 1)).toNat) (A113340 n)

end

end A118174.P15070654478553215538

/-! ## A118174.P10397464482216659696

`A059841(A135797(n+1)+A134013(n+2))`
-/

namespace A118174.P10397464482216659696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A135797 (n + 1) + A134013 (n + 2)).toNat

end

end A118174.P10397464482216659696

/-!
# A118175: Binary representation of n-th iteration of the Rule 220 elementary cellular automaton starting with a single black cell.

The programs for A118175, the canonical program `A118175.P8288483454984530262` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118175 has offset 0).

The definition of A118175 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118175.P8288483454984530262

`round(sqrt(n+1))-floor(sqrt(n))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118175

/-- `round(sqrt(n+1))-floor(sqrt(n))` -/
def P8288483454984530262.Spec : Prop :=
  ∀ n, P8288483454984530262.a n = A118175 n

theorem P8288483454984530262.correct : P8288483454984530262.Spec := by
  intro n
  simp only [A118175]

end A118175

/-! ## A118175.P12644337513544171376

`char[2*n-col(n)]`
-/

namespace A118175.P12644337513544171376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - (SequenceMachineLib.triCol n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A118175.P12644337513544171376

namespace A118175

/-- `char[2*n-col(n)]` -/
def P12644337513544171376.Spec : Prop :=
  ∀ n, (P12644337513544171376.a n : ℤ) = A118175 n

end A118175

/-! ## A118175.P9409069389071193753

`char[n+n-col(n)]`
-/

namespace A118175.P9409069389071193753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + ((n : ℤ) - (SequenceMachineLib.triCol n : ℤ))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A118175.P9409069389071193753

namespace A118175

/-- `char[n+n-col(n)]` -/
def P9409069389071193753.Spec : Prop :=
  ∀ n, (P9409069389071193753.a n : ℤ) = A118175 n

end A118175

/-! ## A118175.P16113501243526591917

`char[n-(col(n)-n)]`
-/

namespace A118175.P16113501243526591917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((SequenceMachineLib.triCol n : ℤ) - (n : ℤ))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A118175.P16113501243526591917

namespace A118175

/-- `char[n-(col(n)-n)]` -/
def P16113501243526591917.Spec : Prop :=
  ∀ n, (P16113501243526591917.a n : ℤ) = A118175 n

end A118175

/-! ## A118175.P16945946803193647361

`floor(1/Δ[sqrt(n)])%2`
-/

namespace A118175.P16945946803193647361
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊1 / (f1 (n + 1) - f1 n)⌋ 2

end

end A118175.P16945946803193647361

namespace A118175

/-- `floor(1/Δ[sqrt(n)])%2` -/
def P16945946803193647361.Spec : Prop :=
  ∀ n, P16945946803193647361.a n = A118175 n

end A118175

/-! ## A118175.P10070785748005311466

`and(1, floor(1/Δ[sqrt(n)]))`
-/

namespace A118175.P10070785748005311466
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 ⌊1 / (f1 (n + 1) - f1 n)⌋

end

end A118175.P10070785748005311466

namespace A118175

/-- `and(1, floor(1/Δ[sqrt(n)]))` -/
def P10070785748005311466.Spec : Prop :=
  ∀ n, P10070785748005311466.a n = A118175 n

end A118175

/-! ## A118175.P18048720561070941425

`char[C(∑[char[∑[n]]], 2)+n]`
-/

namespace A118175.P18048720561070941425
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f2 j) 2 + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A118175.P18048720561070941425

namespace A118175

/-- `char[C(∑[char[∑[n]]], 2)+n]` -/
def P18048720561070941425.Spec : Prop :=
  ∀ n, (P18048720561070941425.a n : ℤ) = A118175 n

end A118175

/-! ## A118175.P10645047978006531228

`C(fp[n²+n], fp[n²])`
-/

namespace A118175.P10645047978006531228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun j => n < f1 j) 0) (SequenceMachineLib.nth (fun j => n < f2 j) 0)

end

end A118175.P10645047978006531228

namespace A118175

/-- `C(fp[n²+n], fp[n²])` -/
def P10645047978006531228.Spec : Prop :=
  ∀ n, (P10645047978006531228.a n : ℤ) = A118175 n

end A118175

/-! ## A118175.P2606169696217042506

`(floor(sqrt(4*n+1))%2)²`
-/

namespace A118175.P2606169696217042506
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.sqrt (4 * n + 1) % 2) ^ 2

end

end A118175.P2606169696217042506

namespace A118175

/-- `(floor(sqrt(4*n+1))%2)²` -/
def P2606169696217042506.Spec : Prop :=
  ∀ n, (P2606169696217042506.a n : ℤ) = A118175 n

end A118175

/-! ## A118175.P2784619095044774051

`and(1, floor(sqrt(4*n+1)))²`
-/

namespace A118175.P2784619095044774051
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (Nat.sqrt (4 * n + 1)) ^ 2

end

end A118175.P2784619095044774051

namespace A118175

/-- `and(1, floor(sqrt(4*n+1)))²` -/
def P2784619095044774051.Spec : Prop :=
  ∀ n, (P2784619095044774051.a n : ℤ) = A118175 n

end A118175

/-! ## A118175.P14028874867635275712

`sqrt(and(1, floor(sqrt(4*n+1))))`
-/

namespace A118175.P14028874867635275712
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Nat.land 1 (Nat.sqrt (4 * n + 1)) : ℝ)

end

end A118175.P14028874867635275712

namespace A118175

/-- `sqrt(and(1, floor(sqrt(4*n+1))))` -/
def P14028874867635275712.Spec : Prop :=
  ∀ n, P14028874867635275712.a n = (A118175 n : ℝ)

end A118175

/-! ## A118175.P14865548375521927964

`char[fp[((n+1)/fp[n²])²]]`
-/

namespace A118175.P14865548375521927964
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℚ) / (SequenceMachineLib.nth (fun j => n < f3 j) 0 : ℚ)) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A118175.P14865548375521927964

namespace A118175

/-- `char[fp[((n+1)/fp[n²])²]]` -/
def P14865548375521927964.Spec : Prop :=
  ∀ n, (P14865548375521927964.a n : ℤ) = A118175 n

end A118175

/-! ## A118175.P1277489747475713069

`char[row(n)+col(n)+row(n)²]`
-/

namespace A118175.P1277489747475713069
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n + SequenceMachineLib.triCol n + SequenceMachineLib.triRow n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A118175.P1277489747475713069

namespace A118175

/-- `char[row(n)+col(n)+row(n)²]` -/
def P1277489747475713069.Spec : Prop :=
  ∀ n, (P1277489747475713069.a n : ℤ) = A118175 n

end A118175

/-! ## A118175.P5618175093778350860

`xor(1, ceil(2*sqrt(n+1))%2)`
-/

namespace A118175.P5618175093778350860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (Int.tmod ⌈2 * Real.sqrt (n + 1 : ℝ)⌉ 2)

end

end A118175.P5618175093778350860

namespace A118175

/-- `xor(1, ceil(2*sqrt(n+1))%2)` -/
def P5618175093778350860.Spec : Prop :=
  ∀ n, P5618175093778350860.a n = A118175 n

end A118175

/-! ## A118175.P4888472671987282669

`xor(1, and(1, ceil(2*sqrt(n+1))))`
-/

namespace A118175.P4888472671987282669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (Int.land 1 ⌈2 * Real.sqrt (n + 1 : ℝ)⌉)

end

end A118175.P4888472671987282669

namespace A118175

/-- `xor(1, and(1, ceil(2*sqrt(n+1))))` -/
def P4888472671987282669.Spec : Prop :=
  ∀ n, P4888472671987282669.a n = A118175 n

end A118175

/-! ## A118175.P8258157240392894772

`1-a(n-floor(sqrt(n+1)))` with `a(0)=1`
-/

namespace A118175.P8258157240392894772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - a (n - Nat.sqrt (n + 1))

end

end A118175.P8258157240392894772

namespace A118175

/-- `1-a(n-floor(sqrt(n+1)))` -/
def P8258157240392894772.Spec : Prop :=
  ∀ n, P8258157240392894772.a n = A118175 n

end A118175

/-! ## A118175.P15519603178724866341

`floor(fp[n²+n]²/(n+1))`
-/

namespace A118175.P15519603178724866341
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(SequenceMachineLib.nth (fun j => n < f1 j) 0 ^ 2 : ℚ) / (n + 1 : ℚ)⌋

end

end A118175.P15519603178724866341

namespace A118175

/-- `floor(fp[n²+n]²/(n+1))` -/
def P15519603178724866341.Spec : Prop :=
  ∀ n, P15519603178724866341.a n = A118175 n

end A118175

/-! ## A118175.P11120142995702310401

`(fp[∑[2*n]]-fp[(n+1)²])²`
-/

namespace A118175.P11120142995702310401
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℤ) - (SequenceMachineLib.nth (fun j => n < f3 j) 0 : ℤ)) ^ 2

end

end A118175.P11120142995702310401

namespace A118175

/-- `(fp[∑[2*n]]-fp[(n+1)²])²` -/
def P11120142995702310401.Spec : Prop :=
  ∀ n, P11120142995702310401.a n = A118175 n

end A118175

/-! ## A118175.P14357298674358729407

`round(fp[n²+n]²/(2*n+1))`
-/

namespace A118175.P14357298674358729407
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((SequenceMachineLib.nth (fun j => n < f1 j) 0 ^ 2 : ℚ) / (2 * n + 1 : ℚ))

end

end A118175.P14357298674358729407

namespace A118175

/-- `round(fp[n²+n]²/(2*n+1))` -/
def P14357298674358729407.Spec : Prop :=
  ∀ n, P14357298674358729407.a n = A118175 n

end A118175

/-! ## A118175.P1314173252451091121

`char[A061885(n)]`
-/

namespace A118175.P1314173252451091121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061885 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A118175.P1314173252451091121

namespace A118175

/-- `char[A061885(n)]` -/
def P1314173252451091121.Spec : Prop :=
  ∀ n, (P1314173252451091121.a n : ℤ) = A118175 n

end A118175

/-!
# A118176: a(1) = 1. a(n) is the number of earlier terms of the sequence which have a different number of divisors than n.

The programs for A118176, there is no canonical definition to state claims against.
-/

/-! ## A118176.P4012056809088734036

`∏{e}[A048896(A350553(n)), #]`
-/

namespace A118176.P4012056809088734036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048896 (A350553 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A118176.P4012056809088734036

/-! ## A118176.P17195033974859907102

`A000005(or(A133494(n), A261764(2*n)))`
-/

namespace A118176.P17195033974859907102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (Int.lor (A133494 n) (A261764 (2 * n))).toNat

end

end A118176.P17195033974859907102

/-!
# A118177: a(n) = number of positive divisors of A118176(n).

The programs for A118177, there is no canonical definition to state claims against.
-/

/-! ## A118177.P10900714447780758515

`A000005(A118176(n+1))`
-/

namespace A118177.P10900714447780758515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A118176 (n + 1)).toNat

end

end A118177.P10900714447780758515

/-! ## A118177.P13826046189606820053

`A046951(A118176(n+1)²)`
-/

namespace A118177.P13826046189606820053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046951 (A118176 (n + 1) ^ 2).toNat

end

end A118177.P13826046189606820053

/-! ## A118177.P11265524348546394886

`A183063(2*A118176(1+n))`
-/

namespace A118177.P11265524348546394886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183063 (2 * A118176 (1 + n)).toNat

end

end A118177.P11265524348546394886

/-! ## A118177.P16801124612069680406

`A320111(2*A118176(n+1))`
-/

namespace A118177.P16801124612069680406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320111 (2 * A118176 (n + 1)).toNat

end

end A118177.P16801124612069680406

/-! ## A118177.P2633383191099724653

`A330348(10*A118176(n+1))`
-/

namespace A118177.P2633383191099724653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330348 (10 * A118176 (n + 1)).toNat

end

end A118177.P2633383191099724653

/-! ## A118177.P16364085068503574672

`∑{d}[A118176(n+1), A054977(#)]`
-/

namespace A118177.P16364085068503574672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118176 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A054977 d

end

end A118177.P16364085068503574672

/-! ## A118177.P12951399973098130166

`∑{d}[A118176(n+1), A057427(#)]`
-/

namespace A118177.P12951399973098130166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118176 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A057427 d

end

end A118177.P12951399973098130166

/-! ## A118177.P4624737973859844273

`∑{d}[A118176(n+1), A158388(#)]`
-/

namespace A118177.P4624737973859844273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118176 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A158388 d

end

end A118177.P4624737973859844273

/-! ## A118177.P9556707827052589302

`∑{d}[A118176(n+1), A178334(#)]`
-/

namespace A118177.P9556707827052589302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118176 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A178334 d

end

end A118177.P9556707827052589302

/-! ## A118177.P3088267031242463164

`∑{d}[A118176(n+1), A033999(#)²]`
-/

namespace A118177.P3088267031242463164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118176 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A033999 d ^ 2

end

end A118177.P3088267031242463164

/-! ## A118177.P12114092213877227806

`∑{d}[A118176(n+1), A033999(2*#)]`
-/

namespace A118177.P12114092213877227806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118176 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A033999 (2 * d)

end

end A118177.P12114092213877227806

/-! ## A118177.P14892967960026937910

`∑{d}[A118176(n+1), gcd(#, A033999(n))]`
-/

namespace A118177.P14892967960026937910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118176 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, Int.gcd (d : ℤ) (A033999 n)

end

end A118177.P14892967960026937910

/-! ## A118177.P7212969937663080365

`∑{d}[A118176(n+1), abs((-1)^A160467(#))]`
-/

namespace A118177.P7212969937663080365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118176 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, |(-1 : ℚ) ^ (A160467 d : ℤ)|

end

end A118177.P7212969937663080365

/-! ## A118177.P2622840692462110832

`∑{d}[A118176(n+1), A001826(A001826(#))]`
-/

namespace A118177.P2622840692462110832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118176 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A001826 (A001826 d).toNat

end

end A118177.P2622840692462110832

/-! ## A118177.P7358210878695297745

`∑{d}[A118176(n+1), A007318(A001842(#))]`
-/

namespace A118177.P7358210878695297745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118176 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A007318 (A001842 d).toNat

end

end A118177.P7358210878695297745

/-!
# A118179: Numbers which occur only once in A005229.

The programs for A118179, there is no canonical definition to state claims against.
-/

/-! ## A118179.P3376692331007285889

`comp[comp[A087758(1+n)]-n]`
-/

namespace A118179.P3376692331007285889
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087758 (1 + n)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A118179.P3376692331007285889

/-! ## A118179.P3239191185792821631

`eq[1, runs[A005229(1+n)]]+1`
-/

namespace A118179.P3239191185792821631
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005229 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A118179.P3239191185792821631

/-! ## A118179.P11777975595918333667

`lt[0, A000122(runs[A005229(n+1)])]+1`
-/

namespace A118179.P11777975595918333667
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005229 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 (SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A118179.P11777975595918333667

/-! ## A118179.P16870389639785561080

`lt[1, A099254(runs[A005229(n+1)])]+1`
-/

namespace A118179.P16870389639785561080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005229 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099254 (SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A118179.P16870389639785561080

/-! ## A118179.P6975080145372858677

`A028310(lt[runs[A005229(n+1)], 2])+1`
-/

namespace A118179.P6975080145372858677
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005229 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (SequenceMachineLib.nth (fun j => f1 j < f3 j) n) + 1

end

end A118179.P6975080145372858677

/-! ## A118179.P4410527904923123094

`lt[A072438(runs[A005229(n+1)]), 2]+1`
-/

namespace A118179.P4410527904923123094
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005229 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072438 (SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n + 1

end

end A118179.P4410527904923123094

/-! ## A118179.P17586944064195864815

`lt[A000124(runs[A005229(n+1)]), 4]+1`
-/

namespace A118179.P17586944064195864815
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005229 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 (SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n + 1

end

end A118179.P17586944064195864815

/-! ## A118179.P6988838009864749824

`eq[1, A051105(eq[1, A051105(n+1)])]+1`
-/

namespace A118179.P6988838009864749824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051105 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051105 (SequenceMachineLib.nth (fun j => (f3 j : ℤ) = f4 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A118179.P6988838009864749824

/-! ## A118179.P9613287698131753204

`lt[1, A010872(runs[A005229(n+1)]+1)]+1`
-/

namespace A118179.P9613287698131753204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005229 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010872 (SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A118179.P9613287698131753204

/-! ## A118179.P3284994895987048224

`lt[1, A100820(3*(runs[A005229(n+1)]+14)+1)]+1`
-/

namespace A118179.P3284994895987048224
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005229 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100820 (3 * (SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n + 14) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A118179.P3284994895987048224

/-!
# A118180: Triangle T(n, k) = 3^(k*(n-k)), read by rows.

The programs for A118180, the canonical program `A118180.P947038609747494515` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118180 has offset 0).

The definition of A118180 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118180.P947038609747494515

`3^(col(n)*(row(n)-col(n)))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118180

/-- `3^(col(n)*(row(n)-col(n)))` -/
def P947038609747494515.Spec : Prop :=
  ∀ n, P947038609747494515.a n = (A118180 n : ℚ)

end A118180

/-! ## A118180.P16626631944124063242

`3^((row(n)-col(n))*col(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A118180.P16626631944124063242
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * (SequenceMachineLib.triCol n : ℤ) : ℤ)

end

end A118180.P16626631944124063242

namespace A118180

/-- `3^((row(n)-col(n))*col(n))` -/
def P16626631944124063242.Spec : Prop :=
  ∀ n, P16626631944124063242.a n = (A118180 n : ℚ)

end A118180

/-! ## A118180.P6327584291289217132

`or(1, 3^col(n)*T(n-1,k))` with `a(0)=1`
-/

namespace A118180.P6327584291289217132
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor 1 (3 ^ SequenceMachineLib.triCol n * SequenceMachineLib.triUp a n)

end

end A118180.P6327584291289217132

namespace A118180

/-- `or(1, 3^col(n)*T(n-1,k))` -/
def P6327584291289217132.Spec : Prop :=
  ∀ n, (P6327584291289217132.a n : ℤ) = A118180 n

end A118180

/-! ## A118180.P17101419429659380707

`(3^col(n))^(row(n)-col(n))`
-/

namespace A118180.P17101419429659380707
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 ^ SequenceMachineLib.triCol n : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ)

end

end A118180.P17101419429659380707

namespace A118180

/-- `(3^col(n))^(row(n)-col(n))` -/
def P17101419429659380707.Spec : Prop :=
  ∀ n, P17101419429659380707.a n = (A118180 n : ℚ)

end A118180

/-! ## A118180.P17522057414940319544

`3^A004247(n)`
-/

namespace A118180.P17522057414940319544
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A004247 n : ℤ)

end

end A118180.P17522057414940319544

namespace A118180

/-- `3^A004247(n)` -/
def P17522057414940319544.Spec : Prop :=
  ∀ n, P17522057414940319544.a n = (A118180 n : ℚ)

end A118180

/-! ## A118180.P54353095743630580

`3^log2(A117401(n))`
-/

namespace A118180.P54353095743630580
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (3 : ℝ) ^ (Real.logb 2 (A117401 n : ℝ))

end

end A118180.P54353095743630580

namespace A118180

/-- `3^log2(A117401(n))` -/
def P54353095743630580.Spec : Prop :=
  ∀ n, P54353095743630580.a n = (A118180 n : ℝ)

end A118180

/-! ## A118180.P13313284185894389319

`3^(A077028(n)-1)`
-/

namespace A118180.P13313284185894389319
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A077028 n - 1 : ℤ)

end

end A118180.P13313284185894389319

namespace A118180

/-- `3^(A077028(n)-1)` -/
def P13313284185894389319.Spec : Prop :=
  ∀ n, P13313284185894389319.a n = (A118180 n : ℚ)

end A118180

/-! ## A118180.P5151142332216391735

`3^(1-A176270(n))`
-/

namespace A118180.P5151142332216391735
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (1 - A176270 n : ℤ)

end

end A118180.P5151142332216391735

namespace A118180

/-- `3^(1-A176270(n))` -/
def P5151142332216391735.Spec : Prop :=
  ∀ n, P5151142332216391735.a n = (A118180 n : ℚ)

end A118180

/-! ## A118180.P4614253827181390375

`3^(A309555(n)-3)`
-/

namespace A118180.P4614253827181390375
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A309555 n - 3 : ℤ)

end

end A118180.P4614253827181390375

namespace A118180

/-- `3^(A309555(n)-3)` -/
def P4614253827181390375.Spec : Prop :=
  ∀ n, P4614253827181390375.a n = (A118180 n : ℚ)

end A118180

/-! ## A118180.P8722355645554890549

`A000244(A004247(n))`
-/

namespace A118180.P8722355645554890549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 (A004247 n).toNat

end

end A118180.P8722355645554890549

namespace A118180

/-- `A000244(A004247(n))` -/
def P8722355645554890549.Spec : Prop :=
  ∀ n, P8722355645554890549.a n = A118180 n

end A118180

/-! ## A118180.P9903487072567924848

`A017913(A157528(n))`
-/

namespace A118180.P9903487072567924848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017913 (A157528 n).toNat

end

end A118180.P9903487072567924848

namespace A118180

/-- `A017913(A157528(n))` -/
def P9903487072567924848.Spec : Prop :=
  ∀ n, P9903487072567924848.a n = A118180 n

end A118180

/-! ## A118180.P2423546046778309033

`A133494(A077028(n))`
-/

namespace A118180.P2423546046778309033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133494 (A077028 n).toNat

end

end A118180.P2423546046778309033

namespace A118180

/-- `A133494(A077028(n))` -/
def P2423546046778309033.Spec : Prop :=
  ∀ n, P2423546046778309033.a n = A118180 n

end A118180

/-! ## A118180.P6248600245930854130

`A091916(A296180(n))`
-/

namespace A118180.P6248600245930854130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091916 (A296180 n).toNat

end

end A118180.P6248600245930854130

namespace A118180

/-- `A091916(A296180(n))` -/
def P6248600245930854130.Spec : Prop :=
  ∀ n, P6248600245930854130.a n = A118180 n

end A118180

/-! ## A118180.P2595986627274381786

`A030439(A130154(n+1))`
-/

namespace A118180.P2595986627274381786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030439 (A130154 (n + 1)).toNat

end

end A118180.P2595986627274381786

namespace A118180

/-- `A030439(A130154(n+1))` -/
def P2595986627274381786.Spec : Prop :=
  ∀ n, P2595986627274381786.a n = A118180 n

end A118180

/-! ## A118180.P1077223723982099899

`3^(A002262(n)*A025581(n))`
-/

namespace A118180.P1077223723982099899
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A002262 n * A025581 n : ℤ)

end

end A118180.P1077223723982099899

namespace A118180

/-- `3^(A002262(n)*A025581(n))` -/
def P1077223723982099899.Spec : Prop :=
  ∀ n, P1077223723982099899.a n = (A118180 n : ℚ)

end A118180

/-! ## A118180.P11191094513726026553

`A013610(A285192(n))`
-/

namespace A118180.P11191094513726026553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013610 (A285192 n).toNat

end

end A118180.P11191094513726026553

namespace A118180

/-- `A013610(A285192(n))` -/
def P11191094513726026553.Spec : Prop :=
  ∀ n, P11191094513726026553.a n = A118180 n

end A118180

/-! ## A118180.P13117159705720632660

`A158116(n)/A117401(n)`
-/

namespace A118180.P13117159705720632660
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A158116 n : ℚ) / (A117401 n : ℚ)

end

end A118180.P13117159705720632660

namespace A118180

/-- `A158116(n)/A117401(n)` -/
def P13117159705720632660.Spec : Prop :=
  ∀ n, P13117159705720632660.a n = (A118180 n : ℚ)

end A118180

/-! ## A118180.P16691064828382675694

`gcd(A056449(n), A158116(n))`
-/

namespace A118180.P16691064828382675694
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A056449 n) (A158116 n)

end

end A118180.P16691064828382675694

namespace A118180

/-- `gcd(A056449(n), A158116(n))` -/
def P16691064828382675694.Spec : Prop :=
  ∀ n, (P16691064828382675694.a n : ℤ) = A118180 n

end A118180

/-! ## A118180.P15752118656706434032

`A299989(A082039(n))`
-/

namespace A118180.P15752118656706434032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299989 (A082039 n).toNat

end

end A118180.P15752118656706434032

namespace A118180

/-- `A299989(A082039(n))` -/
def P15752118656706434032.Spec : Prop :=
  ∀ n, P15752118656706434032.a n = A118180 n

end A118180

/-! ## A118180.P14464834309473684521

`A176627(n)/A118185(n)`
-/

namespace A118180.P14464834309473684521
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A176627 n : ℚ) / (A118185 n : ℚ)

end

end A118180.P14464834309473684521

namespace A118180

/-- `A176627(n)/A118185(n)` -/
def P14464834309473684521.Spec : Prop :=
  ∀ n, P14464834309473684521.a n = (A118180 n : ℚ)

end A118180

/-!
# A118181: Row sums of triangle A118180: a(n) = Sum_{k=0..n} (3^k)^(n-k) for n>=0.

The programs for A118181, the canonical program `A118181.P7375950993322078078` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118181 has offset 0).

The definition of A118181 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A118181.anchor (n : ℕ) : (A118181 n : ℚ) = ∑ k ∈ Finset.range (n + 1), (3 ^ k : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)` in `Proof.A118.A118181`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A118181.P7375950993322078078

`∑{#}[n, (3^#)^(n-#)]`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118181

/-- `∑{#}[n, (3^#)^(n-#)]` -/
def P7375950993322078078.Spec : Prop :=
  ∀ n, P7375950993322078078.a n = (A118181 n : ℚ)

end A118181

/-! ## A118181.P6450997206772247170

`3^(n-1)*a(n-2)+2` with `a(0)=1, a(1)=2`
-/

namespace A118181.P6450997206772247170
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * a (n - 2) + 2

end

end A118181.P6450997206772247170

namespace A118181

/-- `3^(n-1)*a(n-2)+2` -/
def P6450997206772247170.Spec : Prop :=
  ∀ n, P6450997206772247170.a n = (A118181 n : ℚ)

end A118181

/-! ## A118181.P1382386007683226951

`a(n-2)*A140429(n)+2` with `a(0)=1, a(1)=2`
-/

namespace A118181.P1382386007683226951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) * A140429 n + 2

end

end A118181.P1382386007683226951

namespace A118181

/-- `a(n-2)*A140429(n)+2` -/
def P1382386007683226951.Spec : Prop :=
  ∀ n, P1382386007683226951.a n = A118181 n

end A118181

/-!
# A118182: Antidiagonal sums of triangle A118180: a(n) = Sum_{k=0..[n/2]} (3^k)^(n-2*k) for n>=0.

The programs for A118182, there is no canonical definition to state claims against.
-/

/-! ## A118182.P16513331121932128504

`A137687(lt[lcm(3, n), 18]!)`
-/

namespace A118182.P16513331121932128504
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 3 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  18

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137687 (Nat.factorial (SequenceMachineLib.nth (fun j => f1 j < f2 j) n))

end

end A118182.P16513331121932128504

/-! ## A118182.P18394531033820472402

`A226190(∑[∑[floor(2*n!/(n+2))]])`
-/

namespace A118182.P18394531033820472402
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 * ((Nat.factorial n : ℚ) / (n + 2 : ℚ))⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226190 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A118182.P18394531033820472402

/-!
# A118183: Column 0 of the matrix inverse of triangle A118180.

The programs for A118183, there is no canonical definition to state claims against.
-/

/-! ## A118183.P7852700449969931957

`(-1)^n*A322912(n!)`
-/

namespace A118183.P7852700449969931957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A322912 (Nat.factorial n)

end

end A118183.P7852700449969931957

/-!
# A118184: Column 0 of the matrix log of triangle A118180, after term in row n is multiplied by n: a(n) = n*[log(A118180)](n,0), where A118180(n,k) = 3^(k*(n-k)).

The programs for A118184, there is no canonical definition to state claims against.
-/

/-! ## A118184.P16245363479368873166

`∑{#}[n, #*A118183(n-#)*(3^#)^(n-#)]`
-/

namespace A118184.P16245363479368873166
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((k : ℤ) * A118183 (n - k) : ℚ) * (3 ^ k : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A118184.P16245363479368873166

/-!
# A118185: Triangle T(n,k) = 4^(k*(n-k)) for n>=k>=0, read by rows.

The programs for A118185, the canonical program `A118185.P10692148969177530464` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118185 has offset 0).

The definition of A118185 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118185.P10692148969177530464

`4^(col(n)*(row(n)-col(n)))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118185

/-- `4^(col(n)*(row(n)-col(n)))` -/
def P10692148969177530464.Spec : Prop :=
  ∀ n, P10692148969177530464.a n = (A118185 n : ℚ)

end A118185

/-! ## A118185.P10060044053589455236

`4^((row(n)-col(n))*col(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A118185.P10060044053589455236
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) ^ (((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * (SequenceMachineLib.triCol n : ℤ) : ℤ)

end

end A118185.P10060044053589455236

namespace A118185

/-- `4^((row(n)-col(n))*col(n))` -/
def P10060044053589455236.Spec : Prop :=
  ∀ n, P10060044053589455236.a n = (A118185 n : ℚ)

end A118185

/-! ## A118185.P5066789103286288096

`(4^col(n))^(row(n)-col(n))`
-/

namespace A118185.P5066789103286288096
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 ^ SequenceMachineLib.triCol n : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ)

end

end A118185.P5066789103286288096

namespace A118185

/-- `(4^col(n))^(row(n)-col(n))` -/
def P5066789103286288096.Spec : Prop :=
  ∀ n, P5066789103286288096.a n = (A118185 n : ℚ)

end A118185

/-! ## A118185.P5184141119626686801

`A117401(n)²`
-/

namespace A118185.P5184141119626686801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117401 n ^ 2

end

end A118185.P5184141119626686801

namespace A118185

/-- `A117401(n)²` -/
def P5184141119626686801.Spec : Prop :=
  ∀ n, P5184141119626686801.a n = A118185 n

end A118185

/-! ## A118185.P2332733109727334390

`4^A004247(n)`
-/

namespace A118185.P2332733109727334390
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) ^ (A004247 n : ℤ)

end

end A118185.P2332733109727334390

namespace A118185

/-- `4^A004247(n)` -/
def P2332733109727334390.Spec : Prop :=
  ∀ n, P2332733109727334390.a n = (A118185 n : ℚ)

end A118185

/-! ## A118185.P17085351226141175803

`4^col(A285192(n))`
-/

namespace A118185.P17085351226141175803
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ SequenceMachineLib.triCol (A285192 n).toNat

end

end A118185.P17085351226141175803

namespace A118185

/-- `4^col(A285192(n))` -/
def P17085351226141175803.Spec : Prop :=
  ∀ n, (P17085351226141175803.a n : ℤ) = A118185 n

end A118185

/-! ## A118185.P13805980253007381096

`4^(A077028(n)-1)`
-/

namespace A118185.P13805980253007381096
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) ^ (A077028 n - 1 : ℤ)

end

end A118185.P13805980253007381096

namespace A118185

/-- `4^(A077028(n)-1)` -/
def P13805980253007381096.Spec : Prop :=
  ∀ n, P13805980253007381096.a n = (A118185 n : ℚ)

end A118185

/-! ## A118185.P16863340756662753438

`2^(A130154(n+1)-1)`
-/

namespace A118185.P16863340756662753438
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A130154 (n + 1) - 1 : ℤ)

end

end A118185.P16863340756662753438

namespace A118185

/-- `2^(A130154(n+1)-1)` -/
def P16863340756662753438.Spec : Prop :=
  ∀ n, P16863340756662753438.a n = (A118185 n : ℚ)

end A118185

/-! ## A118185.P12328168768949238386

`A000302(A004247(n))`
-/

namespace A118185.P12328168768949238386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000302 (A004247 n).toNat

end

end A118185.P12328168768949238386

namespace A118185

/-- `A000302(A004247(n))` -/
def P12328168768949238386.Spec : Prop :=
  ∀ n, P12328168768949238386.a n = A118185 n

end A118185

/-! ## A118185.P12686169540453282390

`A051049(A157528(n))`
-/

namespace A118185.P12686169540453282390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051049 (A157528 n).toNat

end

end A118185.P12686169540453282390

namespace A118185

/-- `A051049(A157528(n))` -/
def P12686169540453282390.Spec : Prop :=
  ∀ n, P12686169540453282390.a n = A118185 n

end A118185

/-! ## A118185.P12621174488683298003

`A137824(A296180(n))`
-/

namespace A118185.P12621174488683298003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137824 (A296180 n).toNat

end

end A118185.P12621174488683298003

namespace A118185

/-- `A137824(A296180(n))` -/
def P12621174488683298003.Spec : Prop :=
  ∀ n, P12621174488683298003.a n = A118185 n

end A118185

/-! ## A118185.P1138698554399986527

`A173862(A287326(n))`
-/

namespace A118185.P1138698554399986527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173862 (A287326 n).toNat

end

end A118185.P1138698554399986527

namespace A118185

/-- `A173862(A287326(n))` -/
def P1138698554399986527.Spec : Prop :=
  ∀ n, P1138698554399986527.a n = A118185 n

end A118185

/-! ## A118185.P7255952145816277256

`A011782(A077028(n))²`
-/

namespace A118185.P7255952145816277256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A077028 n).toNat ^ 2

end

end A118185.P7255952145816277256

namespace A118185

/-- `A011782(A077028(n))²` -/
def P7255952145816277256.Spec : Prop :=
  ∀ n, P7255952145816277256.a n = A118185 n

end A118185

/-! ## A118185.P1779424822666100916

`A007179(A130154(n+1))`
-/

namespace A118185.P1779424822666100916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007179 (A130154 (n + 1)).toNat

end

end A118185.P1779424822666100916

namespace A118185

/-- `A007179(A130154(n+1))` -/
def P1779424822666100916.Spec : Prop :=
  ∀ n, P1779424822666100916.a n = A118185 n

end A118185

/-! ## A118185.P15033759091150985566

`A000079(2*A004247(n))`
-/

namespace A118185.P15033759091150985566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (2 * A004247 n).toNat

end

end A118185.P15033759091150985566

namespace A118185

/-- `A000079(2*A004247(n))` -/
def P15033759091150985566.Spec : Prop :=
  ∀ n, P15033759091150985566.a n = A118185 n

end A118185

/-! ## A118185.P2988789816808655681

`A000079(A077028(n)-1)²`
-/

namespace A118185.P2988789816808655681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A077028 n - 1).toNat ^ 2

end

end A118185.P2988789816808655681

namespace A118185

/-- `A000079(A077028(n)-1)²` -/
def P2988789816808655681.Spec : Prop :=
  ∀ n, P2988789816808655681.a n = A118185 n

end A118185

/-! ## A118185.P6072818608867224270

`A000079(1-A176270(n))²`
-/

namespace A118185.P6072818608867224270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (1 - A176270 n).toNat ^ 2

end

end A118185.P6072818608867224270

namespace A118185

/-- `A000079(1-A176270(n))²` -/
def P6072818608867224270.Spec : Prop :=
  ∀ n, P6072818608867224270.a n = A118185 n

end A118185

/-! ## A118185.P2822313791101892763

`A013611(A285192(n))`
-/

namespace A118185.P2822313791101892763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013611 (A285192 n).toNat

end

end A118185.P2822313791101892763

namespace A118185

/-- `A013611(A285192(n))` -/
def P2822313791101892763.Spec : Prop :=
  ∀ n, P2822313791101892763.a n = A118185 n

end A118185

/-! ## A118185.P9683398083840101208

`A176642(n)^(2/3)`
-/

namespace A118185.P9683398083840101208
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A176642 n : ℝ) ^ ((2 : ℚ) / 3 : ℝ)

end

end A118185.P9683398083840101208

namespace A118185

/-- `A176642(n)^(2/3)` -/
def P9683398083840101208.Spec : Prop :=
  ∀ n, P9683398083840101208.a n = (A118185 n : ℝ)

end A118185

/-! ## A118185.P6347283753771376548

`A176642(n)/A117401(n)`
-/

namespace A118185.P6347283753771376548
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A176642 n : ℚ) / (A117401 n : ℚ)

end

end A118185.P6347283753771376548

namespace A118185

/-- `A176642(n)/A117401(n)` -/
def P6347283753771376548.Spec : Prop :=
  ∀ n, P6347283753771376548.a n = (A118185 n : ℚ)

end A118185

/-!
# A118186: Row sums of triangle A118185: a(n) = Sum_{k=0..n} 4^(k*(n-k)) for n>=0.

The programs for A118186, the canonical program `A118186.P10946124101605758464` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118186 has offset 0).

The definition of A118186 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118186.P10946124101605758464

`∑{#}[n, 4^(#*(n-#))]`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118186

/-- `∑{#}[n, 4^(#*(n-#))]` -/
def P10946124101605758464.Spec : Prop :=
  ∀ n, P10946124101605758464.a n = (A118186 n : ℚ)

end A118186

/-! ## A118186.P12104481449352397701

`2+4^(n-1)*a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A118186.P12104481449352397701
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 + (4 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * a (n - 2)

end

end A118186.P12104481449352397701

namespace A118186

/-- `2+4^(n-1)*a(n-2)` -/
def P12104481449352397701.Spec : Prop :=
  ∀ n, P12104481449352397701.a n = (A118186 n : ℚ)

end A118186

/-! ## A118186.P10755370997592317964

`A117403(2*n)`
-/

namespace A118186.P10755370997592317964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117403 (2 * n)

end

end A118186.P10755370997592317964

namespace A118186

/-- `A117403(2*n)` -/
def P10755370997592317964.Spec : Prop :=
  ∀ n, P10755370997592317964.a n = A118186 n

end A118186

/-! ## A118186.P5340133446079215506

`record[A117403(and(n, n-1))]`
-/

namespace A118186.P5340133446079215506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117403 (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A118186.P5340133446079215506

namespace A118186

/-- `record[A117403(and(n, n-1))]` -/
def P5340133446079215506.Spec : Prop :=
  ∀ n, P5340133446079215506.a n = A118186 n

end A118186

/-! ## A118186.P3443518753948112609

`A131577(n)²*a(n-2)+2` with `a(0)=1, a(1)=2`
-/

namespace A118186.P3443518753948112609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A131577 n ^ 2 * a (n - 2) + 2

end

end A118186.P3443518753948112609

namespace A118186

/-- `A131577(n)²*a(n-2)+2` -/
def P3443518753948112609.Spec : Prop :=
  ∀ n, P3443518753948112609.a n = A118186 n

end A118186

/-!
# A118187: Antidiagonal sums of triangle A118185: a(n) = Sum_{k=0..[n/2]} 4^(k*(n-2*k)) for n>=0.

The programs for A118187, there is no canonical definition to state claims against.
-/

/-! ## A118187.P836385409016337661

`A171896(A249040(∏[xor(1, n)+1]))`
-/

namespace A118187.P836385409016337661
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171896 (A249040 (∏ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A118187.P836385409016337661

/-! ## A118187.P8403288414297221749

`and(∑[A103058(n+1)], A020025(n))`
-/

namespace A118187.P8403288414297221749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103058 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (∑ j ∈ Finset.range (n + 1), f1 j) (A020025 n)

end

end A118187.P8403288414297221749

/-! ## A118187.P14370227287327922340

`A002266(A000258(n))+A001405(n)`
-/

namespace A118187.P14370227287327922340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 (A000258 n).toNat + A001405 n

end

end A118187.P14370227287327922340

/-!
# A118188: Column 0 of the matrix inverse of triangle A118185(n,k) = (4^k)^(n-k).

The programs for A118188, there is no canonical definition to state claims against.
-/

/-! ## A118188.P10061189317506740908

`or(A050292(A086366(n)), A117972(n))`
-/

namespace A118188.P10061189317506740908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A050292 (A086366 n).toNat) (A117972 n)

end

end A118188.P10061189317506740908

/-!
# A118189: Column 0 of the matrix log of triangle A118185, after term in row n is multiplied by n: a(n) = n*[log(A118185)](n,0), where A118185(n,k) = 4^(k*(n-k)).

The programs for A118189, there is no canonical definition to state claims against.
-/

/-! ## A118189.P5918706586773776438

`∑{#}[n, #*A118188(n-#)*4^(#*(n-#))]`
-/

namespace A118189.P5918706586773776438
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((k : ℤ) * A118188 (n - k) : ℚ) * (4 : ℚ) ^ ((k : ℤ) * ((n : ℤ) - (k : ℤ)) : ℤ)

end

end A118189.P5918706586773776438

/-!
# A118190: Triangle T(n,k) = 5^(k*(n-k)) for n >= k >= 0, read by rows.

The programs for A118190, the canonical program `A118190.P5024202998120527048` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118190 has offset 0).

The definition of A118190 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118190.P5024202998120527048

`5^(col(n)*(row(n)-col(n)))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118190

/-- `5^(col(n)*(row(n)-col(n)))` -/
def P5024202998120527048.Spec : Prop :=
  ∀ n, P5024202998120527048.a n = (A118190 n : ℚ)

end A118190

/-! ## A118190.P13276740338179176940

`5^((row(n)-col(n))*col(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A118190.P13276740338179176940
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 : ℚ) ^ (((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * (SequenceMachineLib.triCol n : ℤ) : ℤ)

end

end A118190.P13276740338179176940

namespace A118190

/-- `5^((row(n)-col(n))*col(n))` -/
def P13276740338179176940.Spec : Prop :=
  ∀ n, P13276740338179176940.a n = (A118190 n : ℚ)

end A118190

/-! ## A118190.P2711644055181208962

`or(1, 5^col(n)*T(n-1,k))` with `a(0)=1`
-/

namespace A118190.P2711644055181208962
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor 1 (5 ^ SequenceMachineLib.triCol n * SequenceMachineLib.triUp a n)

end

end A118190.P2711644055181208962

namespace A118190

/-- `or(1, 5^col(n)*T(n-1,k))` -/
def P2711644055181208962.Spec : Prop :=
  ∀ n, (P2711644055181208962.a n : ℤ) = A118190 n

end A118190

/-! ## A118190.P6261111087227116971

`(5^col(n))^(row(n)-col(n))`
-/

namespace A118190.P6261111087227116971
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 ^ SequenceMachineLib.triCol n : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ)

end

end A118190.P6261111087227116971

namespace A118190

/-- `(5^col(n))^(row(n)-col(n))` -/
def P6261111087227116971.Spec : Prop :=
  ∀ n, P6261111087227116971.a n = (A118190 n : ℚ)

end A118190

/-! ## A118190.P16219234992038843294

`5^A004247(n)`
-/

namespace A118190.P16219234992038843294
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 : ℚ) ^ (A004247 n : ℤ)

end

end A118190.P16219234992038843294

namespace A118190

/-- `5^A004247(n)` -/
def P16219234992038843294.Spec : Prop :=
  ∀ n, P16219234992038843294.a n = (A118190 n : ℚ)

end A118190

/-! ## A118190.P6172792004581155412

`5^log2(A117401(n))`
-/

namespace A118190.P6172792004581155412
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (5 : ℝ) ^ (Real.logb 2 (A117401 n : ℝ))

end

end A118190.P6172792004581155412

namespace A118190

/-- `5^log2(A117401(n))` -/
def P6172792004581155412.Spec : Prop :=
  ∀ n, P6172792004581155412.a n = (A118190 n : ℝ)

end A118190

/-! ## A118190.P13600061183110447412

`5^col(A285192(n))`
-/

namespace A118190.P13600061183110447412
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ SequenceMachineLib.triCol (A285192 n).toNat

end

end A118190.P13600061183110447412

namespace A118190

/-- `5^col(A285192(n))` -/
def P13600061183110447412.Spec : Prop :=
  ∀ n, (P13600061183110447412.a n : ℤ) = A118190 n

end A118190

/-! ## A118190.P4722646391675763044

`5^(A077028(n)-1)`
-/

namespace A118190.P4722646391675763044
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 : ℚ) ^ (A077028 n - 1 : ℤ)

end

end A118190.P4722646391675763044

namespace A118190

/-- `5^(A077028(n)-1)` -/
def P4722646391675763044.Spec : Prop :=
  ∀ n, P4722646391675763044.a n = (A118190 n : ℚ)

end A118190

/-! ## A118190.P18369775859299698582

`5^val(A118185(n), 4)`
-/

namespace A118190.P18369775859299698582
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ SequenceMachineLib.valuation (A118185 n).toNat 4

end

end A118190.P18369775859299698582

namespace A118190

/-- `5^val(A118185(n), 4)` -/
def P18369775859299698582.Spec : Prop :=
  ∀ n, (P18369775859299698582.a n : ℤ) = A118190 n

end A118190

/-! ## A118190.P4371660250849442230

`A005517(A296180(n))`
-/

namespace A118190.P4371660250849442230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005517 (A296180 n).toNat

end

end A118190.P4371660250849442230

namespace A118190

/-- `A005517(A296180(n))` -/
def P4371660250849442230.Spec : Prop :=
  ∀ n, P4371660250849442230.a n = A118190 n

end A118190

/-! ## A118190.P3678366564731111687

`A249222(A157528(n))`
-/

namespace A118190.P3678366564731111687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249222 (A157528 n).toNat

end

end A118190.P3678366564731111687

namespace A118190

/-- `A249222(A157528(n))` -/
def P3678366564731111687.Spec : Prop :=
  ∀ n, P3678366564731111687.a n = A118190 n

end A118190

/-! ## A118190.P14007284994599087923

`A074872(A130154(n+1))`
-/

namespace A118190.P14007284994599087923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074872 (A130154 (n + 1)).toNat

end

end A118190.P14007284994599087923

namespace A118190

/-- `A074872(A130154(n+1))` -/
def P14007284994599087923.Spec : Prop :=
  ∀ n, P14007284994599087923.a n = A118190 n

end A118190

/-! ## A118190.P3062797964387435895

`A000351(1-A176270(n))`
-/

namespace A118190.P3062797964387435895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000351 (1 - A176270 n).toNat

end

end A118190.P3062797964387435895

namespace A118190

/-- `A000351(1-A176270(n))` -/
def P3062797964387435895.Spec : Prop :=
  ∀ n, P3062797964387435895.a n = A118190 n

end A118190

/-! ## A118190.P17157506161571193976

`5^(A003991(n+1)-A002024(n+1))`
-/

namespace A118190.P17157506161571193976
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 : ℚ) ^ (A003991 (n + 1) - A002024 (n + 1) : ℤ)

end

end A118190.P17157506161571193976

namespace A118190

/-- `5^(A003991(n+1)-A002024(n+1))` -/
def P17157506161571193976.Spec : Prop :=
  ∀ n, P17157506161571193976.a n = (A118190 n : ℚ)

end A118190

/-! ## A118190.P1737327017086565015

`A013612(A285192(n))`
-/

namespace A118190.P1737327017086565015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013612 (A285192 n).toNat

end

end A118190.P1737327017086565015

namespace A118190

/-- `A013612(A285192(n))` -/
def P1737327017086565015.Spec : Prop :=
  ∀ n, P1737327017086565015.a n = A118190 n

end A118190

/-! ## A118190.P10405933869728514315

`A158117(n)/A117401(n)`
-/

namespace A118190.P10405933869728514315
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A158117 n : ℚ) / (A117401 n : ℚ)

end

end A118190.P10405933869728514315

namespace A118190

/-- `A158117(n)/A117401(n)` -/
def P10405933869728514315.Spec : Prop :=
  ∀ n, P10405933869728514315.a n = (A118190 n : ℚ)

end A118190

/-! ## A118190.P12357406741864740281

`gcd(A056451(n), A158117(n))`
-/

namespace A118190.P12357406741864740281
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A056451 n) (A158117 n)

end

end A118190.P12357406741864740281

namespace A118190

/-- `gcd(A056451(n), A158117(n))` -/
def P12357406741864740281.Spec : Prop :=
  ∀ n, (P12357406741864740281.a n : ℤ) = A118190 n

end A118190

/-! ## A118190.P16860698037871503520

`A158117(n)/sqrt(A118185(n))`
-/

namespace A118190.P16860698037871503520
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A158117 n : ℝ) / Real.sqrt (A118185 n : ℝ)

end

end A118190.P16860698037871503520

namespace A118190

/-- `A158117(n)/sqrt(A118185(n))` -/
def P16860698037871503520.Spec : Prop :=
  ∀ n, P16860698037871503520.a n = (A118190 n : ℝ)

end A118190

/-! ## A118190.P5081551180051379809

`A176639(n)/A118180(n)`
-/

namespace A118190.P5081551180051379809
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A176639 n : ℚ) / (A118180 n : ℚ)

end

end A118190.P5081551180051379809

namespace A118190

/-- `A176639(n)/A118180(n)` -/
def P5081551180051379809.Spec : Prop :=
  ∀ n, P5081551180051379809.a n = (A118190 n : ℚ)

end A118190

/-! ## A118190.P1214424106572703645

`gcd(A004643(n), A176639(n))`
-/

namespace A118190.P1214424106572703645
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A004643 n) (A176639 n)

end

end A118190.P1214424106572703645

namespace A118190

/-- `gcd(A004643(n), A176639(n))` -/
def P1214424106572703645.Spec : Prop :=
  ∀ n, (P1214424106572703645.a n : ℤ) = A118190 n

end A118190

/-!
# A118191: Row sums of triangle A118190: a(n) = Sum_{k=0..n} 5^(k*(n-k)) for n>=0.

The programs for A118191, the canonical program `A118191.P15445819194321237939` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118191 has offset 0).

The definition of A118191 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118191.P15445819194321237939

`∑{#}[n, 5^(#*(n-#))]`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118191

/-- `∑{#}[n, 5^(#*(n-#))]` -/
def P15445819194321237939.Spec : Prop :=
  ∀ n, P15445819194321237939.a n = (A118191 n : ℚ)

end A118191

/-! ## A118191.P14824664040865547995

`5^(n-1)*a(n-2)+2` with `a(0)=1, a(1)=2`
-/

namespace A118191.P14824664040865547995
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  (5 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * a (n - 2) + 2

end

end A118191.P14824664040865547995

namespace A118191

/-- `5^(n-1)*a(n-2)+2` -/
def P14824664040865547995.Spec : Prop :=
  ∀ n, P14824664040865547995.a n = (A118191 n : ℚ)

end A118191

/-!
# A118192: Antidiagonal sums of triangle A118190: a(n) = Sum_{k=0..floor(n/2)} 5^(k*(n-2*k)) for n>=0.

The programs for A118192, the canonical program `A118192.P7946945522133043995` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A118192 has offset 0).

The definition of A118192 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A118192.P7946945522133043995

`∑{#}[floor(n/2), 5^(#*(n-2*#))]`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A118192

/-- `∑{#}[floor(n/2), 5^(#*(n-2*#))]` -/
def P7946945522133043995.Spec : Prop :=
  ∀ n, P7946945522133043995.a n = (A118192 n : ℚ)

end A118192

/-! ## A118192.P4805486699931989426

`A020655(A118187(n))`
-/

namespace A118192.P4805486699931989426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020655 (A118187 n).toNat

end

end A118192.P4805486699931989426

namespace A118192

/-- `A020655(A118187(n))` -/
def P4805486699931989426.Spec : Prop :=
  ∀ n, P4805486699931989426.a n = A118192 n

end A118192

/-! ## A118192.P1160092816373664883

`A020654(A118187(n)+1)`
-/

namespace A118192.P1160092816373664883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020654 (A118187 n + 1).toNat

end

end A118192.P1160092816373664883

namespace A118192

/-- `A020654(A118187(n)+1)` -/
def P1160092816373664883.Spec : Prop :=
  ∀ n, P1160092816373664883.a n = A118192 n

end A118192

/-!
# A118194: Column 0 of the matrix log of triangle A118190, after term in row n is multiplied by n: a(n) = n*[log(A118190)](n,0), where A118190(n,k) = 5^(k*(n-k)).

The programs for A118194, there is no canonical definition to state claims against.
-/

/-! ## A118194.P4852875545150613192

`∑{#}[n, #*A118193(n-#)*5^(#*(n-#))]`
-/

namespace A118194.P4852875545150613192
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((k : ℤ) * A118193 (n - k) : ℚ) * (5 : ℚ) ^ ((k : ℤ) * ((n : ℤ) - (k : ℤ)) : ℤ)

end

end A118194.P4852875545150613192

/-!
# A118195: Self-convolution square-root of A118191, where A118191 is column 0 of the matrix square of triangle A118190 with A118190(n,k) = (5^k)^(n-k).

The programs for A118195, there is no canonical definition to state claims against.
-/

/-! ## A118195.P8044828673517766194

`A187188((2*n)^n)`
-/

namespace A118195.P8044828673517766194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187188 ((2 * n) ^ n)

end

end A118195.P8044828673517766194

/-!
# A118196: Column 0 of the matrix inverse of triangle A117401(n,k) = (2^k)^(n-k).

The programs for A118196, there is no canonical definition to state claims against.
-/

/-! ## A118196.P17323330056725241721

`∑{#}[n, (-1)^#*A335330(C(n+1, 2)+#)]`
-/

namespace A118196.P17323330056725241721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * A335330 (Nat.choose (n + 1) 2 + k)

end

end A118196.P17323330056725241721

/-!
# A118197: Column 0 of the matrix log of triangle A117401, after term in row n is multiplied by n: a(n) = n*[log(A117401)](n,0), where A117401(n,k) = 2^(k*(n-k)).

The programs for A118197, there is no canonical definition to state claims against.
-/

/-! ## A118197.P12403099461359246346

`∑{#}[n, #*A118196(n-#)*2^(#*(n-#))]`
-/

namespace A118197.P12403099461359246346
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((k : ℤ) * A118196 (n - k) : ℚ) * (2 : ℚ) ^ ((k : ℤ) * ((n : ℤ) - (k : ℤ)) : ℤ)

end

end A118197.P12403099461359246346

/-! ## A118197.P4924866207107440713

`A000079(n)-A191426(A152875(n))`
-/

namespace A118197.P4924866207107440713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n - A191426 (A152875 n).toNat

end

end A118197.P4924866207107440713

/-! ## A118197.P232498360493665383

`A304732(A118181(n))-A149319(n)`
-/

namespace A118197.P232498360493665383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304732 (A118181 n).toNat - A149319 n

end

end A118197.P232498360493665383

/-!
# A118198: Triangle read by rows: T(n,k) is the number of partitions of n having k parts equal to the size of the Durfee square (0<=k<=n).

The programs for A118198, there is no canonical definition to state claims against.
-/

/-! ## A118198.P2676744818642204054

`A326787(A109189(n)+A006983(n+1))`
-/

namespace A118198.P2676744818642204054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326787 (A109189 n + A006983 (n + 1)).toNat

end

end A118198.P2676744818642204054

/-! ## A118198.P2434576681932910180

`A323022(A173958(n+2))`
-/

namespace A118198.P2434576681932910180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323022 (A173958 (n + 2)).toNat

end

end A118198.P2434576681932910180

/-! ## A118198.P17169184399401815831

`A375847(A218810(n+2))`
-/

namespace A118198.P17169184399401815831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375847 (A218810 (n + 2)).toNat

end

end A118198.P17169184399401815831

/-! ## A118198.P390999064751982216

`A139128(A218592(n+2)+1)`
-/

namespace A118198.P390999064751982216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139128 (A218592 (n + 2) + 1).toNat

end

end A118198.P390999064751982216

/-! ## A118198.P13782633915171546858

`A322603(A186761(n))`
-/

namespace A118198.P13782633915171546858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322603 (A186761 n).toNat

end

end A118198.P13782633915171546858

/-!
# A118199: Number of partitions of n having no parts equal to the size of their Durfee squares.

The programs for A118199, there is no canonical definition to state claims against.
-/

/-! ## A118199.P12758208533094534445

`A064410(n+1)+A064428(n)-∑[A064410(n+1)]`
-/

namespace A118199.P12758208533094534445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064410 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064410 (n + 1) + (A064428 n - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A118199.P12758208533094534445

/-! ## A118199.P4530585076791391292

`A000007(n)+A001522(n)-A188674(n)`
-/

namespace A118199.P4530585076791391292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (A001522 n - A188674 n)

end

end A118199.P4530585076791391292

/-! ## A118199.P1484086849294313124

`A001522(n)-A188674(n)%A000712(n)`
-/

namespace A118199.P1484086849294313124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001522 n - Int.tmod (A188674 n) (A000712 n)

end

end A118199.P1484086849294313124

/-! ## A118199.P2252905987321935600

`A263013(n+2)+A001522(n)-A188674(n)`
-/

namespace A118199.P2252905987321935600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263013 (n + 2) + (A001522 n - A188674 n)

end

end A118199.P2252905987321935600

/-! ## A118199.P1540798801747288910

`A001522(n)+A135481(A008458(n))-A188674(n)`
-/

namespace A118199.P1540798801747288910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001522 n + (A135481 (A008458 n).toNat - A188674 n)

end

end A118199.P1540798801747288910

/-! ## A118199.P2947155875212868425

`A001522(n)-A058061(A027748(n+1))*A188674(n)`
-/

namespace A118199.P2947155875212868425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001522 n - A058061 (A027748 (n + 1)).toNat * A188674 n

end

end A118199.P2947155875212868425

/-! ## A118199.P808407231979596637

`A000007(n)+A064428(n)-A188674(n+1)`
-/

namespace A118199.P808407231979596637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (A064428 n - A188674 (n + 1))

end

end A118199.P808407231979596637

/-! ## A118199.P7904576990085102111

`A178737(A001105(n))+A001522(n)-A188674(n)`
-/

namespace A118199.P7904576990085102111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178737 (A001105 n).toNat + (A001522 n - A188674 n)

end

end A118199.P7904576990085102111

