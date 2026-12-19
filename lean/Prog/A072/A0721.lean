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
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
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
import Seq.B000.C045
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
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C004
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A072100: Column 2 of the array m(i,1)=m(1,j)=1 m(i,j)=m(i-1,j-1)+m(i-1,j+1) (a(n)=m(n,2)).

The programs for A072100, the canonical program `A072100.P14039858533410770621` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072100 has offset 1).

The definition of A072100 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 337 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A072100.P17209930884322075549

`∑[(n-1)*a(n-1)/floor(n/2)]` with `a(0)=1, a(1)=1`
-/

namespace A072100.P17209930884322075549
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  ((n : ℤ) - 1 : ℚ) * (f1 (n - 1) / (⌊(n : ℚ) / 2⌋ : ℚ))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072100.P17209930884322075549

namespace A072100

/-- `∑[(n-1)*a(n-1)/floor(n/2)]` -/
def P17209930884322075549.Spec : Prop :=
  ∀ n, P17209930884322075549.a n = (A072100 (n + 1) : ℚ)

end A072100

/-! ## A072100.P5317645269318844123

`∑[4*a(n-2)+2*(a(n-1)-4*a(n-2))/n]` with `a(0)=1, a(1)=1`
-/

namespace A072100.P5317645269318844123
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  4 * f1 (n - 2) + 2 * (f1 (n - 1) - 4 * f1 (n - 2)) / (n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072100.P5317645269318844123

namespace A072100

/-- `∑[4*a(n-2)+2*(a(n-1)-4*a(n-2))/n]` -/
def P5317645269318844123.Spec : Prop :=
  ∀ n, P5317645269318844123.a n = (A072100 (n + 1) : ℚ)

end A072100

/-! ## A072100.P3502657850626397880

`∑[A210736(n)]`
-/

namespace A072100.P3502657850626397880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210736 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072100.P3502657850626397880

namespace A072100

/-- `∑[A210736(n)]` -/
def P3502657850626397880.Spec : Prop :=
  ∀ n, P3502657850626397880.a n = A072100 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3502657850626397880.correct : P3502657850626397880.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A072100] [A072100.P3502657850626397880.f1, A072100.P3502657850626397880.a, A072100.P14039858533410770621.f1, A072100.P14039858533410770621.a] [A001405, A001405.P5205018418992951678.a, A210736, A210736.P1250447749793702526.a]

end A072100

/-! ## A072100.P14039858533410770621

`∑[A001405(abs(1-n))]`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A072100

/-- `∑[A001405(abs(1-n))]` -/
def P14039858533410770621.Spec : Prop :=
  ∀ n, P14039858533410770621.a n = A072100 (n + 1)

theorem P14039858533410770621.correct : P14039858533410770621.Spec := by
  intro n
  simp only [A072100, Nat.add_sub_cancel]

end A072100

/-! ## A072100.P12988994013153779229

`∑[ceil(A063886(n)/2)]`
-/

namespace A072100.P12988994013153779229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A063886 n : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072100.P12988994013153779229

namespace A072100

/-- `∑[ceil(A063886(n)/2)]` -/
def P12988994013153779229.Spec : Prop :=
  ∀ n, P12988994013153779229.a n = A072100 (n + 1)

end A072100

/-! ## A072100.P15913340968249637276

`∑[A182027(n+1)/2]`
-/

namespace A072100.P15913340968249637276
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182027 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072100.P15913340968249637276

namespace A072100

/-- `∑[A182027(n+1)/2]` -/
def P15913340968249637276.Spec : Prop :=
  ∀ n, P15913340968249637276.a n = (A072100 (n + 1) : ℚ)

end A072100

/-! ## A072100.P9167795071479669861

`∑[abs(A193382(2*n+1))]`
-/

namespace A072100.P9167795071479669861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A193382 (2 * n + 1)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072100.P9167795071479669861

namespace A072100

/-- `∑[abs(A193382(2*n+1))]` -/
def P9167795071479669861.Spec : Prop :=
  ∀ n, P9167795071479669861.a n = A072100 (n + 1)

end A072100

/-! ## A072100.P15532802215564691920

`A001405(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A072100.P15532802215564691920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001405 (n - 1) + a (n - 1)

end

end A072100.P15532802215564691920

namespace A072100

/-- `A001405(n-1)+a(n-1)` -/
def P15532802215564691920.Spec : Prop :=
  ∀ n, P15532802215564691920.a n = A072100 (n + 1)

end A072100

/-! ## A072100.P2984471604122631115

`A110199(n)+A037952(n)`
-/

namespace A072100.P2984471604122631115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110199 n + A037952 n

end

end A072100.P2984471604122631115

namespace A072100

/-- `A110199(n)+A037952(n)` -/
def P2984471604122631115.Spec : Prop :=
  ∀ n, P2984471604122631115.a n = A072100 (n + 1)

end A072100

/-! ## A072100.P12748456164319267624

`A166588(n)+A014495(n)`
-/

namespace A072100.P12748456164319267624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166588 n + A014495 n

end

end A072100.P12748456164319267624

namespace A072100

/-- `A166588(n)+A014495(n)` -/
def P12748456164319267624.Spec : Prop :=
  ∀ n, P12748456164319267624.a n = A072100 (n + 1)

end A072100

/-! ## A072100.P2364857423022749713

`A037952(n)+∑[A126120(n)]`
-/

namespace A072100.P2364857423022749713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126120 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037952 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072100.P2364857423022749713

namespace A072100

/-- `A037952(n)+∑[A126120(n)]` -/
def P2364857423022749713.Spec : Prop :=
  ∀ n, P2364857423022749713.a n = A072100 (n + 1)

end A072100

/-! ## A072100.P6720841271194887114

`∑[A050168(n)-A001405(n)]+1`
-/

namespace A072100.P6720841271194887114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050168 n - A001405 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A072100.P6720841271194887114

namespace A072100

/-- `∑[A050168(n)-A001405(n)]+1` -/
def P6720841271194887114.Spec : Prop :=
  ∀ n, P6720841271194887114.a n = A072100 (n + 1)

end A072100

/-! ## A072100.P3020159019414983865

`A001405(n)+1-∑[A210628(n)]`
-/

namespace A072100.P3020159019414983865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210628 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001405 n + (1 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A072100.P3020159019414983865

namespace A072100

/-- `A001405(n)+1-∑[A210628(n)]` -/
def P3020159019414983865.Spec : Prop :=
  ∀ n, P3020159019414983865.a n = A072100 (n + 1)

end A072100

/-! ## A072100.P4367913211812758341

`A037952(n)+∑[A001405(n)-A037952(n)]`
-/

namespace A072100.P4367913211812758341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001405 n - A037952 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037952 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072100.P4367913211812758341

namespace A072100

/-- `A037952(n)+∑[A001405(n)-A037952(n)]` -/
def P4367913211812758341.Spec : Prop :=
  ∀ n, P4367913211812758341.a n = A072100 (n + 1)

end A072100

/-! ## A072100.P14964048357130563193

`(A191531(n)+2+n)/2`
-/

namespace A072100.P14964048357130563193
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A191531 n + 2 + (n : ℤ) : ℚ) / 2

end

end A072100.P14964048357130563193

namespace A072100

/-- `(A191531(n)+2+n)/2` -/
def P14964048357130563193.Spec : Prop :=
  ∀ n, P14964048357130563193.a n = (A072100 (n + 1) : ℚ)

end A072100

/-! ## A072100.P11149298906553060639

`A036256(n)-A014495(n)`
-/

namespace A072100.P11149298906553060639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036256 n - A014495 n

end

end A072100.P11149298906553060639

namespace A072100

/-- `A036256(n)-A014495(n)` -/
def P11149298906553060639.Spec : Prop :=
  ∀ n, P11149298906553060639.a n = A072100 (n + 1)

end A072100

/-! ## A072100.P4867346616775543513

`A026010(n)-A191307(n)`
-/

namespace A072100.P4867346616775543513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026010 n - A191307 n

end

end A072100.P4867346616775543513

namespace A072100

/-- `A026010(n)-A191307(n)` -/
def P4867346616775543513.Spec : Prop :=
  ∀ n, P4867346616775543513.a n = A072100 (n + 1)

end A072100

/-! ## A072100.P2841580804212124101

`∑[A001405(n)]-A014495(n)`
-/

namespace A072100.P2841580804212124101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001405 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A014495 n

end

end A072100.P2841580804212124101

namespace A072100

/-- `∑[A001405(n)]-A014495(n)` -/
def P2841580804212124101.Spec : Prop :=
  ∀ n, P2841580804212124101.a n = A072100 (n + 1)

end A072100

/-! ## A072100.P6970974893578460064

`A036256(n)+1-A001405(n)`
-/

namespace A072100.P6970974893578460064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036256 n + (1 - A001405 n)

end

end A072100.P6970974893578460064

namespace A072100

/-- `A036256(n)+1-A001405(n)` -/
def P6970974893578460064.Spec : Prop :=
  ∀ n, P6970974893578460064.a n = A072100 (n + 1)

end A072100

/-! ## A072100.P7435914898741792156

`(A166588(n)+A036256(n))/2`
-/

namespace A072100.P7435914898741792156
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166588 n + A036256 n : ℚ) / 2

end

end A072100.P7435914898741792156

namespace A072100

/-- `(A166588(n)+A036256(n))/2` -/
def P7435914898741792156.Spec : Prop :=
  ∀ n, P7435914898741792156.a n = (A072100 (n + 1) : ℚ)

end A072100

/-!
# A072103: Sorted perfect powers a^b for a, b > 1 with duplication.

The programs for A072103, the canonical program `A072103.P10231616706393334233` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072103 has offset 1).

The definition of A072103 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 145 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A072103.P10231616706393334233

`fp[A089361(n+1)]+1`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A072103

/-- `fp[A089361(n+1)]+1` -/
def P10231616706393334233.Spec : Prop :=
  ∀ n, (P10231616706393334233.a n : ℤ) = A072103 (n + 1)

theorem P10231616706393334233.correct : P10231616706393334233.Spec := by
  intro n
  simp only [A072103, Nat.add_sub_cancel]

end A072103

/-! ## A072103.P127416794202233753

`A057898(A057897(n+1))+A057897(A187829(n+1))`
-/

namespace A072103.P127416794202233753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057898 (A057897 (n + 1)).toNat + A057897 (A187829 (n + 1)).toNat

end

end A072103.P127416794202233753

namespace A072103

/-- `A057898(A057897(n+1))+A057897(A187829(n+1))` -/
def P127416794202233753.Spec : Prop :=
  ∀ n, P127416794202233753.a n = A072103 (n + 1)

end A072103

/-! ## A072103.P9218605801887231996

`A377468(A127238(2*n)+A077510(n+1))`
-/

namespace A072103.P9218605801887231996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377468 (A127238 (2 * n) + A077510 (n + 1)).toNat

end

end A072103.P9218605801887231996

namespace A072103

/-- `A377468(A127238(2*n)+A077510(n+1))` -/
def P9218605801887231996.Spec : Prop :=
  ∀ n, P9218605801887231996.a n = A072103 (n + 1)

end A072103

/-! ## A072103.P7199465786663199407

`A377468(A316857(n+1)+A055494(n+1))`
-/

namespace A072103.P7199465786663199407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377468 (A316857 (n + 1) + A055494 (n + 1)).toNat

end

end A072103.P7199465786663199407

namespace A072103

/-- `A377468(A316857(n+1)+A055494(n+1))` -/
def P7199465786663199407.Spec : Prop :=
  ∀ n, P7199465786663199407.a n = A072103 (n + 1)

end A072103

/-! ## A072103.P3411717616243599965

`A039958(A117453(n+2))`
-/

namespace A072103.P3411717616243599965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039958 (A117453 (n + 2)).toNat

end

end A072103.P3411717616243599965

namespace A072103

/-- `A039958(A117453(n+2))` -/
def P3411717616243599965.Spec : Prop :=
  ∀ n, P3411717616243599965.a n = A072103 (n + 1)

end A072103

/-!
# A072106: The number of nontotients (even and odd) in the reduced residue system of n.

The programs for A072106, there is no canonical definition to state claims against.
-/

/-! ## A072106.P17881696202934136276

`A055034(n+1)-A168046(A308328(n+1))`
-/

namespace A072106.P17881696202934136276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055034 (n + 1) - A168046 (A308328 (n + 1)).toNat

end

end A072106.P17881696202934136276

/-! ## A072106.P17060825618725280261

`A055034(n+1)-A000035(A146433(n+1))`
-/

namespace A072106.P17060825618725280261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055034 (n + 1) - A000035 (A146433 (n + 1)).toNat

end

end A072106.P17060825618725280261

/-! ## A072106.P10921441439102491243

`A055034(n+1)-A008966(A000055(n))`
-/

namespace A072106.P10921441439102491243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055034 (n + 1) - A008966 (A000055 n).toNat

end

end A072106.P10921441439102491243

/-! ## A072106.P5096438811912568229

`A055034(n+1)-A143104(A115022(n+1))`
-/

namespace A072106.P5096438811912568229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055034 (n + 1) - A143104 (A115022 (n + 1)).toNat

end

end A072106.P5096438811912568229

/-! ## A072106.P11489599026967317734

`A061775(A038754(n))-A003056(A106474(n))`
-/

namespace A072106.P11489599026967317734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061775 (A038754 n).toNat - A003056 (A106474 n).toNat

end

end A072106.P11489599026967317734

/-!
# A072107: a(n) = Sum_{k=1..n} A014963(k).

The programs for A072107, the canonical program `A072107.P4445247393367006663` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072107 has offset 1).

The definition of A072107 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A025528, A034387, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A072107.P4445247393367006663

`n+1-A025528(n+1)+∑{#}[floor(log2(n+1))-1, A034387(floor((n+1)^(1/(#+1))))]`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A072107

/-- `n+1-A025528(n+1)+∑{#}[floor(log2(n+1))-1, A034387(floor((n+1)^(1/(#+1))))]` -/
def P4445247393367006663.Spec : Prop :=
  ∀ n, P4445247393367006663.a n = A072107 (n + 1)

theorem P4445247393367006663.correct : P4445247393367006663.Spec := by
  intro n
  simp only [A072107, Nat.add_sub_cancel]

end A072107

/-! ## A072107.P7805152712640440386

`∑[ceil((n+1)*∏{p}[n+1, #/(n+1)])]`
-/

namespace A072107.P7805152712640440386
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℚ) * (∏ p ∈ Nat.primeFactors (f2 n), (p : ℚ) / (n + 1 : ℚ))⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072107.P7805152712640440386

namespace A072107

/-- `∑[ceil((n+1)*∏{p}[n+1, #/(n+1)])]` -/
def P7805152712640440386.Spec : Prop :=
  ∀ n, P7805152712640440386.a n = A072107 (n + 1)

end A072107

/-! ## A072107.P7240323344925845165

`∑[(n+1)/gcd(n+1, ∏{p}[n+1, ceil(n/#)])]`
-/

namespace A072107.P7240323344925845165
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.gcd (n + 1 : ℤ) (∏ p ∈ Nat.primeFactors (f2 n), ⌈(n : ℚ) / (p : ℚ)⌉) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072107.P7240323344925845165

namespace A072107

/-- `∑[(n+1)/gcd(n+1, ∏{p}[n+1, ceil(n/#)])]` -/
def P7240323344925845165.Spec : Prop :=
  ∀ n, P7240323344925845165.a n = (A072107 (n + 1) : ℚ)

end A072107

/-! ## A072107.P2208316203424770350

`∑[∏{d}[floor(2*n*∏{p}[n+1, #/(2*n)]), #]]`
-/

namespace A072107.P2208316203424770350
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℚ) * (∏ p ∈ Nat.primeFactors (f3 n), (p : ℚ) / (2 * n : ℚ))⌋

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f2 n).natAbs, d

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072107.P2208316203424770350

namespace A072107

/-- `∑[∏{d}[floor(2*n*∏{p}[n+1, #/(2*n)]), #]]` -/
def P2208316203424770350.Spec : Prop :=
  ∀ n, (P2208316203424770350.a n : ℤ) = A072107 (n + 1)

end A072107

/-! ## A072107.P14793324891931550711

`∑[∏{p}[floor(2*n*∏{p}[n+1, #/(2*n)]), #]]`
-/

namespace A072107.P14793324891931550711
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℚ) * (∏ p ∈ Nat.primeFactors (f3 n), (p : ℚ) / (2 * n : ℚ))⌋

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072107.P14793324891931550711

namespace A072107

/-- `∑[∏{p}[floor(2*n*∏{p}[n+1, #/(2*n)]), #]]` -/
def P14793324891931550711.Spec : Prop :=
  ∀ n, (P14793324891931550711.a n : ℤ) = A072107 (n + 1)

end A072107

/-! ## A072107.P5695130553297898040

`∑[∏{p}[round(n/∏{e}[n+1, #+n])*n+1, #]]`
-/

namespace A072107.P5695130553297898040
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℚ) / ((∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + n) : ℕ) : ℚ)) * (n : ℤ) + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072107.P5695130553297898040

namespace A072107

/-- `∑[∏{p}[round(n/∏{e}[n+1, #+n])*n+1, #]]` -/
def P5695130553297898040.Spec : Prop :=
  ∀ n, (P5695130553297898040.a n : ℤ) = A072107 (n + 1)

end A072107

/-! ## A072107.P13366219815587394345

`∑[∏{p}[(1+n)^round(n/∏{e}[n+1, #+n]), #]]`
-/

namespace A072107.P13366219815587394345
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) ^ (SequenceMachineLib.roundAway ((n : ℚ) / ((∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + n) : ℕ) : ℚ)) : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f2 n)).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072107.P13366219815587394345

namespace A072107

/-- `∑[∏{p}[(1+n)^round(n/∏{e}[n+1, #+n]), #]]` -/
def P13366219815587394345.Spec : Prop :=
  ∀ n, (P13366219815587394345.a n : ℤ) = A072107 (n + 1)

end A072107

/-! ## A072107.P15557184970016888319

`a(n-1)+ceil((n+1)*∏{p}[n+1, #/(n+1)])` with `a(0)=1, a(1)=3`
-/

namespace A072107.P15557184970016888319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) + ⌈(n + 1 : ℚ) * (∏ p ∈ Nat.primeFactors (f1 n), (p : ℚ) / (n + 1 : ℚ))⌉

end

end A072107.P15557184970016888319

namespace A072107

/-- `a(n-1)+ceil((n+1)*∏{p}[n+1, #/(n+1)])` -/
def P15557184970016888319.Spec : Prop :=
  ∀ n, P15557184970016888319.a n = A072107 (n + 1)

end A072107

/-! ## A072107.P2015441353626791936

`∑[A014963(1+n)]`
-/

namespace A072107.P2015441353626791936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072107.P2015441353626791936

namespace A072107

/-- `∑[A014963(1+n)]` -/
def P2015441353626791936.Spec : Prop :=
  ∀ n, P2015441353626791936.a n = A072107 (n + 1)

end A072107

/-! ## A072107.P18195778838886658705

`∑[A020500(n+1)]+1`
-/

namespace A072107.P18195778838886658705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020500 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A072107.P18195778838886658705

namespace A072107

/-- `∑[A020500(n+1)]+1` -/
def P18195778838886658705.Spec : Prop :=
  ∀ n, P18195778838886658705.a n = A072107 (n + 1)

end A072107

/-! ## A072107.P13308979414849024442

`∑[A089026(∏{p}[n+1, #])]`
-/

namespace A072107.P13308979414849024442
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089026 (∏ p ∈ Nat.primeFactors (f2 n), p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072107.P13308979414849024442

namespace A072107

/-- `∑[A089026(∏{p}[n+1, #])]` -/
def P13308979414849024442.Spec : Prop :=
  ∀ n, P13308979414849024442.a n = A072107 (n + 1)

end A072107

/-! ## A072107.P10650841468682086798

`A265574(n)+a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A072107.P10650841468682086798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A265574 n + a (n - 1)

end

end A072107.P10650841468682086798

namespace A072107

/-- `A265574(n)+a(n-1)` -/
def P10650841468682086798.Spec : Prop :=
  ∀ n, P10650841468682086798.a n = A072107 (n + 1)

end A072107

/-! ## A072107.P5562248162301421635

`∑[(n+1)/A048671(n+1)]`
-/

namespace A072107.P5562248162301421635
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A048671 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072107.P5562248162301421635

namespace A072107

/-- `∑[(n+1)/A048671(n+1)]` -/
def P5562248162301421635.Spec : Prop :=
  ∀ n, P5562248162301421635.a n = (A072107 (n + 1) : ℚ)

end A072107

/-! ## A072107.P14219131371199111466

`∑[A140580(n+1)/(n+1)]`
-/

namespace A072107.P14219131371199111466
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A140580 (n + 1) : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072107.P14219131371199111466

namespace A072107

/-- `∑[A140580(n+1)/(n+1)]` -/
def P14219131371199111466.Spec : Prop :=
  ∀ n, P14219131371199111466.a n = (A072107 (n + 1) : ℚ)

end A072107

/-! ## A072107.P5468909917326405926

`a(n-1)+1-A120112(n)` with `a(0)=1`
-/

namespace A072107.P5468909917326405926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (1 - A120112 n)

end

end A072107.P5468909917326405926

namespace A072107

/-- `a(n-1)+1-A120112(n)` -/
def P5468909917326405926.Spec : Prop :=
  ∀ n, P5468909917326405926.a n = A072107 (n + 1)

end A072107

/-! ## A072107.P7088911680699259223

`∑[(n+1)²/A140651(n+1)]`
-/

namespace A072107.P7088911680699259223
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℚ) / (A140651 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072107.P7088911680699259223

namespace A072107

/-- `∑[(n+1)²/A140651(n+1)]` -/
def P7088911680699259223.Spec : Prop :=
  ∀ n, P7088911680699259223.a n = (A072107 (n + 1) : ℚ)

end A072107

/-! ## A072107.P4329701384295233279

`A014963(C(n+1, n))+a(n-1)` with `a(0)=1`
-/

namespace A072107.P4329701384295233279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A014963 (Nat.choose (n + 1) n) + a (n - 1)

end

end A072107.P4329701384295233279

namespace A072107

/-- `A014963(C(n+1, n))+a(n-1)` -/
def P4329701384295233279.Spec : Prop :=
  ∀ n, P4329701384295233279.a n = A072107 (n + 1)

end A072107

/-! ## A072107.P4848008040832469349

`A014963(∏{p}[n+1, #])+a(n-1)` with `a(0)=1`
-/

namespace A072107.P4848008040832469349
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A014963 (∏ p ∈ Nat.primeFactors (f1 n), p) + a (n - 1)

end

end A072107.P4848008040832469349

namespace A072107

/-- `A014963(∏{p}[n+1, #])+a(n-1)` -/
def P4848008040832469349.Spec : Prop :=
  ∀ n, P4848008040832469349.a n = A072107 (n + 1)

end A072107

/-! ## A072107.P16419490204205738068

`∑[∏{d}[n+1, (n/#)^A008683(#)]]+1`
-/

namespace A072107.P16419490204205738068
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f2 n), ((n : ℚ) / (d : ℚ)) ^ (A008683 d : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A072107.P16419490204205738068

namespace A072107

/-- `∑[∏{d}[n+1, (n/#)^A008683(#)]]+1` -/
def P16419490204205738068.Spec : Prop :=
  ∀ n, P16419490204205738068.a n = (A072107 (n + 1) : ℚ)

end A072107

/-!
# A072108: Least k such that Sum_{i=1..k} gcd(k,i) = n * sigma(k).

The programs for A072108, there is no canonical definition to state claims against.
-/

/-! ## A072108.P17142697268586962076

`A349726(A018804((n+1)*A325633(n+1)))`
-/

namespace A072108.P17142697268586962076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349726 (A018804 ((n + 1 : ℤ) * A325633 (n + 1)).toNat).toNat

end

end A072108.P17142697268586962076

/-!
# A072109: Numbers k such that Sum_{i=1..k} gcd(k,i) divides Sum_{i=1..k} lcm(k,i).

The programs for A072109, there is no canonical definition to state claims against.
-/

/-! ## A072109.P1905729509033257939

`A004185((2*ceil(2*sqrt(n)))^n)`
-/

namespace A072109.P1905729509033257939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004185 ((2 * ⌈2 * Real.sqrt (n : ℝ)⌉) ^ n).toNat

end

end A072109.P1905729509033257939

/-!
# A072110: a(n) = 4*a(n-1) - a(n-2) - 2, with a(0)=1, a(1)=2.

The programs for A072110, the canonical program `A072110.P11874822658663533086` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072110 has offset 0).

The definition of A072110 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)-a(n-2)-2` (program `A072110.P11874822658663533086`, by `A072110.P11874822658663533086.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A072110.P17202082353834284796

`ogf((1-3x)/(1-5x+5x^2-x^3))`
-/

namespace A072110.P17202082353834284796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3] [1, -5, 5, -1] n

end

end A072110.P17202082353834284796

namespace A072110

/-- `ogf((1-3x)/(1-5x+5x^2-x^3))` -/
def P17202082353834284796.Spec : Prop :=
  ∀ n, P17202082353834284796.a n = A072110 n

/-- Found by the tactic `generating_function`. -/
theorem P17202082353834284796.correct : P17202082353834284796.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A072110, Nat.add_sub_cancel, A072110.P17202082353834284796.a, A072110.P11874822658663533086.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A072110

/-! ## A072110.P11874822658663533086

`4*a(n-1)-a(n-2)-2` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A072110

/-- `4*a(n-1)-a(n-2)-2` -/
def P11874822658663533086.Spec : Prop :=
  ∀ n, P11874822658663533086.a n = A072110 n

theorem P11874822658663533086.correct : P11874822658663533086.Spec := by
  intro n
  simp only [A072110]

end A072110

/-! ## A072110.P12701796764010520305

`A001353(n)+1`
-/

namespace A072110.P12701796764010520305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001353 n + 1

end

end A072110.P12701796764010520305

namespace A072110

/-- `A001353(n)+1` -/
def P12701796764010520305.Spec : Prop :=
  ∀ n, P12701796764010520305.a n = A072110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12701796764010520305.correct : P12701796764010520305.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A072110] [A072110.P12701796764010520305.a, A072110.P11874822658663533086.a] [A001353, A001353.P13512861713370832559.a]

end A072110

/-! ## A072110.P15313211783717782280

`A071954(n)/2`
-/

namespace A072110.P15313211783717782280
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071954 n : ℚ) / 2

end

end A072110.P15313211783717782280

namespace A072110

/-- `A071954(n)/2` -/
def P15313211783717782280.Spec : Prop :=
  ∀ n, P15313211783717782280.a n = (A072110 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15313211783717782280.correct : P15313211783717782280.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A072110] [A072110.P15313211783717782280.a, A072110.P11874822658663533086.a] [A071954, A071954.P12586908185354218137.a]

end A072110

/-! ## A072110.P11552979170184303507

`∑[ogf((1-3x)/(1-4x+x^2))]`
-/

namespace A072110.P11552979170184303507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3] [1, -4, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072110.P11552979170184303507

namespace A072110

/-- `∑[ogf((1-3x)/(1-4x+x^2))]` -/
def P11552979170184303507.Spec : Prop :=
  ∀ n, P11552979170184303507.a n = A072110 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11552979170184303507.correct : P11552979170184303507.Spec := by
  sequence_tactic Tactics.keepers_merged [A072110] [A072110.P11552979170184303507.f1, A072110.P11552979170184303507.a, A072110.P11874822658663533086.a] []

end A072110

/-! ## A072110.P10847863738600742052

`∑[floor((sqrt(3)+2)*a(n-1))]` with `a(0)=1, a(1)=1`
-/

namespace A072110.P10847863738600742052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  ⌊(Real.sqrt (3 : ℝ) + 2) * (f1 (n - 1) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072110.P10847863738600742052

namespace A072110

/-- `∑[floor((sqrt(3)+2)*a(n-1))]` -/
def P10847863738600742052.Spec : Prop :=
  ∀ n, P10847863738600742052.a n = A072110 n

end A072110

/-! ## A072110.P15000043139293073688

`floor((sqrt(3)+2)*a(n-1))-2` with `a(0)=1, a(1)=2`
-/

namespace A072110.P15000043139293073688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  ⌊(Real.sqrt (3 : ℝ) + 2) * (a (n - 1) : ℝ)⌋ - 2

end

end A072110.P15000043139293073688

namespace A072110

/-- `floor((sqrt(3)+2)*a(n-1))-2` -/
def P15000043139293073688.Spec : Prop :=
  ∀ n, P15000043139293073688.a n = A072110 n

end A072110

/-! ## A072110.P8854225255405529897

`ceil((sqrt(3)+2)*a(n-1))-3` with `a(0)=1, a(1)=2`
-/

namespace A072110.P8854225255405529897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  ⌈(Real.sqrt (3 : ℝ) + 2) * (a (n - 1) : ℝ)⌉ - 3

end

end A072110.P8854225255405529897

namespace A072110

/-- `ceil((sqrt(3)+2)*a(n-1))-3` -/
def P8854225255405529897.Spec : Prop :=
  ∀ n, P8854225255405529897.a n = A072110 n

end A072110

/-! ## A072110.P16264797893494234650

`∑[4*a(n-1)-a(n-2)]` with `a(0)=1, a(1)=1`
-/

namespace A072110.P16264797893494234650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  4 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072110.P16264797893494234650

namespace A072110

/-- `∑[4*a(n-1)-a(n-2)]` -/
def P16264797893494234650.Spec : Prop :=
  ∀ n, P16264797893494234650.a n = A072110 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16264797893494234650.correct : P16264797893494234650.Spec := by
  sequence_tactic Tactics.keepers_merged [A072110] [A072110.P16264797893494234650.f1, A072110.P16264797893494234650.a, A072110.P11874822658663533086.a] []

end A072110

/-! ## A072110.P11596876845526896632

`∑[lcm(4, a(n-1))-a(n-2)]` with `a(0)=1, a(1)=1`
-/

namespace A072110.P11596876845526896632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  (Int.lcm 4 (f1 (n - 1)) : ℤ) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072110.P11596876845526896632

namespace A072110

/-- `∑[lcm(4, a(n-1))-a(n-2)]` -/
def P11596876845526896632.Spec : Prop :=
  ∀ n, P11596876845526896632.a n = A072110 n

end A072110

/-! ## A072110.P2526004948820238229

`4*a(n-1)-(a(n-2)+2)` with `a(0)=1, a(1)=2`
-/

namespace A072110.P2526004948820238229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  4 * a (n - 1) - (a (n - 2) + 2)

end

end A072110.P2526004948820238229

namespace A072110

/-- `4*a(n-1)-(a(n-2)+2)` -/
def P2526004948820238229.Spec : Prop :=
  ∀ n, P2526004948820238229.a n = A072110 n

/-- Found by the tactic `unfold_ring`. -/
theorem P2526004948820238229.correct : P2526004948820238229.Spec := by
  intro n
  simp only [A072110, Nat.add_sub_cancel, A072110.P2526004948820238229.a, A072110.P11874822658663533086.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A072110

/-! ## A072110.P242464048378649295

`∑[a(n-1)/(1/2)²-a(n-2)]` with `a(0)=1, a(1)=1`
-/

namespace A072110.P242464048378649295
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 1) / ((1 : ℚ) / 2) ^ 2 - f1 (n - 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072110.P242464048378649295

namespace A072110

/-- `∑[a(n-1)/(1/2)²-a(n-2)]` -/
def P242464048378649295.Spec : Prop :=
  ∀ n, P242464048378649295.a n = (A072110 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P242464048378649295.correct : P242464048378649295.Spec := by
  sequence_tactic Tactics.offset_window_closers [A072110] [A072110.P242464048378649295.f1, A072110.P242464048378649295.a, A072110.P11874822658663533086.a] []

end A072110

/-! ## A072110.P9949781985618775360

`∑[A001835(n)]`
-/

namespace A072110.P9949781985618775360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001835 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072110.P9949781985618775360

namespace A072110

/-- `∑[A001835(n)]` -/
def P9949781985618775360.Spec : Prop :=
  ∀ n, P9949781985618775360.a n = A072110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9949781985618775360.correct : P9949781985618775360.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A072110] [A072110.P9949781985618775360.f1, A072110.P9949781985618775360.a, A072110.P11874822658663533086.a] [A001835, A001835.P17952656133348368422.a]

end A072110

/-! ## A072110.P9879581276700732447

`1-A106707(n)`
-/

namespace A072110.P9879581276700732447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A106707 n

end

end A072110.P9879581276700732447

namespace A072110

/-- `1-A106707(n)` -/
def P9879581276700732447.Spec : Prop :=
  ∀ n, P9879581276700732447.a n = A072110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9879581276700732447.correct : P9879581276700732447.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A072110] [A072110.P9879581276700732447.a, A072110.P11874822658663533086.a] [A106707, A106707.P467990136795639028.a, A001353, A001353.P13512861713370832559.a]

end A072110

/-! ## A072110.P1607449262681539102

`Δ[A101879(n)]+1`
-/

namespace A072110.P1607449262681539102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101879 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A072110.P1607449262681539102

namespace A072110

/-- `Δ[A101879(n)]+1` -/
def P1607449262681539102.Spec : Prop :=
  ∀ n, P1607449262681539102.a n = A072110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1607449262681539102.correct : P1607449262681539102.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A072110] [A072110.P1607449262681539102.f1, A072110.P1607449262681539102.a, A072110.P11874822658663533086.a] [A101879, A101879.P8864909696960729645.a]

end A072110

/-! ## A072110.P10509151576425053421

`∑[A005246(2*n)]`
-/

namespace A072110.P10509151576425053421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005246 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072110.P10509151576425053421

namespace A072110

/-- `∑[A005246(2*n)]` -/
def P10509151576425053421.Spec : Prop :=
  ∀ n, P10509151576425053421.a n = A072110 n

end A072110

/-! ## A072110.P3133537398532202285

`1+A002530(2*n)`
-/

namespace A072110.P3133537398532202285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A002530 (2 * n)

end

end A072110.P3133537398532202285

namespace A072110

/-- `1+A002530(2*n)` -/
def P3133537398532202285.Spec : Prop :=
  ∀ n, P3133537398532202285.a n = A072110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3133537398532202285.correct : P3133537398532202285.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A072110] [A072110.P3133537398532202285.a, A072110.P11874822658663533086.a] [A002530, A002530.P2191391178083288675.a]

end A072110

/-! ## A072110.P6218398334789940832

`A052530(n)/2+1`
-/

namespace A072110.P6218398334789940832
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052530 n : ℚ) / 2 + 1

end

end A072110.P6218398334789940832

namespace A072110

/-- `A052530(n)/2+1` -/
def P6218398334789940832.Spec : Prop :=
  ∀ n, P6218398334789940832.a n = (A072110 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6218398334789940832.correct : P6218398334789940832.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A072110] [A072110.P6218398334789940832.a, A072110.P11874822658663533086.a] [A052530, A052530.P4486985900610601816.a]

end A072110

/-! ## A072110.P13225413837470365670

`A249578(3*n)+1`
-/

namespace A072110.P13225413837470365670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249578 (3 * n) + 1

end

end A072110.P13225413837470365670

namespace A072110

/-- `A249578(3*n)+1` -/
def P13225413837470365670.Spec : Prop :=
  ∀ n, P13225413837470365670.a n = A072110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13225413837470365670.correct : P13225413837470365670.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A072110] [A072110.P13225413837470365670.a, A072110.P11874822658663533086.a] [A249578, A249578.P17689307767235872708.a]

end A072110

/-! ## A072110.P12861074716475139070

`∑[A122573(2*(n+1))]`
-/

namespace A072110.P12861074716475139070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122573 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072110.P12861074716475139070

namespace A072110

/-- `∑[A122573(2*(n+1))]` -/
def P12861074716475139070.Spec : Prop :=
  ∀ n, P12861074716475139070.a n = A072110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12861074716475139070.correct : P12861074716475139070.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A072110] [A072110.P12861074716475139070.f1, A072110.P12861074716475139070.a, A072110.P11874822658663533086.a] [A122573, A122573.P15973186930101598619.a]

end A072110

/-!
# A072111: Partial sum of pi(k) from k = 1 to 2^n.

The programs for A072111, there is no canonical definition to state claims against.
-/

/-! ## A072111.P8287239152106722752

`A046992(2^(n+1))`
-/

namespace A072111.P8287239152106722752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046992 (2 ^ (n + 1))

end

end A072111.P8287239152106722752

/-! ## A072111.P16131079489674770007

`Δ[∑{d}[2^n, A046992(#)]]`
-/

namespace A072111.P16131079489674770007
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A046992 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A072111.P16131079489674770007

/-! ## A072111.P5303284998214393382

`A061536(2^(n+1))-1`
-/

namespace A072111.P5303284998214393382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061536 (2 ^ (n + 1)) - 1

end

end A072111.P5303284998214393382

/-! ## A072111.P15809866553580678124

`record[A046992(A135530(n))]`
-/

namespace A072111.P15809866553580678124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046992 (A135530 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072111.P15809866553580678124

/-! ## A072111.P15042581368400268036

`record[A046992(sqrt(A094361(n)))]`
-/

namespace A072111.P15042581368400268036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046992 (SequenceMachineLib.roundAway (Real.sqrt (A094361 n : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072111.P15042581368400268036

/-!
# A072114: Number of 3-almost primes (A014612) <= n.

The programs for A072114, the canonical program `A072114.P17969581037488263158` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072114 has offset 0).

The definition of A072114 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A072114.P10465597086996646958

`∑[val(row(12^∑{e}[4*n, #]), 22)]`
-/

namespace A072114.P10465597086996646958
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.triRow (12 ^ (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p))) 22

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072114.P10465597086996646958

namespace A072114

/-- `∑[val(row(12^∑{e}[4*n, #]), 22)]` -/
def P10465597086996646958.Spec : Prop :=
  ∀ n, (P10465597086996646958.a n : ℤ) = A072114 n

end A072114

/-! ## A072114.P12486412029585242768

`fp[Δ[A110209(n)]]`
-/

namespace A072114.P12486412029585242768
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110209 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A072114.P12486412029585242768

namespace A072114

/-- `fp[Δ[A110209(n)]]` -/
def P12486412029585242768.Spec : Prop :=
  ∀ n, (P12486412029585242768.a n : ℤ) = A072114 n

end A072114

/-! ## A072114.P17527133424867583111

`fp[A014612(n+1)]`
-/

namespace A072114.P17527133424867583111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014612 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A072114.P17527133424867583111

namespace A072114

/-- `fp[A014612(n+1)]` -/
def P17527133424867583111.Spec : Prop :=
  ∀ n, (P17527133424867583111.a n : ℤ) = A072114 n

end A072114

/-! ## A072114.P16731056502009833209

`∑[char[A014612(1+n)]]`
-/

namespace A072114.P16731056502009833209
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014612 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072114.P16731056502009833209

namespace A072114

/-- `∑[char[A014612(1+n)]]` -/
def P16731056502009833209.Spec : Prop :=
  ∀ n, (P16731056502009833209.a n : ℤ) = A072114 n

end A072114

/-! ## A072114.P12562719747566640731

`fp[A165712(a(n-1))]` with `a(0)=8`
-/

namespace A072114.P12562719747566640731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [8] fun n f1 =>
  A165712 (f1 (n - 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A072114.P12562719747566640731

namespace A072114

/-- `fp[A165712(a(n-1))]` -/
def P12562719747566640731.Spec : Prop :=
  ∀ n, (P12562719747566640731.a n : ℤ) = A072114 n

end A072114

/-! ## A072114.P68723598146536316

`∑[A015582(∑{e}[n, #]+8)]`
-/

namespace A072114.P68723598146536316
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015582 (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p + 8)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072114.P68723598146536316

namespace A072114

/-- `∑[A015582(∑{e}[n, #]+8)]` -/
def P68723598146536316.Spec : Prop :=
  ∀ n, P68723598146536316.a n = A072114 n

end A072114

/-! ## A072114.P5328022976207405271

`A101605(n)+a(n-1)` with `a(0)=0`
-/

namespace A072114.P5328022976207405271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A101605 n + a (n - 1)

end

end A072114.P5328022976207405271

namespace A072114

/-- `A101605(n)+a(n-1)` -/
def P5328022976207405271.Spec : Prop :=
  ∀ n, P5328022976207405271.a n = A072114 n

end A072114

/-! ## A072114.P16977781277616669223

`∑[A015068(abs(3-∑{e}[n, #]))]`
-/

namespace A072114.P16977781277616669223
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015068 |3 - ((∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p : ℕ) : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072114.P16977781277616669223

namespace A072114

/-- `∑[A015068(abs(3-∑{e}[n, #]))]` -/
def P16977781277616669223.Spec : Prop :=
  ∀ n, P16977781277616669223.a n = A072114 n

end A072114

/-! ## A072114.P13835653700417296292

`A101637(2*n)+a(n-1)` with `a(0)=0`
-/

namespace A072114.P13835653700417296292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A101637 (2 * n) + a (n - 1)

end

end A072114.P13835653700417296292

namespace A072114

/-- `A101637(2*n)+a(n-1)` -/
def P13835653700417296292.Spec : Prop :=
  ∀ n, P13835653700417296292.a n = A072114 n

end A072114

/-! ## A072114.P13362733751393455974

`∑[char[eq[3, A001222(n+1)]+1]]`
-/

namespace A072114.P13362733751393455974
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f3 j : ℤ) = f4 j) n + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072114.P13362733751393455974

namespace A072114

/-- `∑[char[eq[3, A001222(n+1)]+1]]` -/
def P13362733751393455974.Spec : Prop :=
  ∀ n, (P13362733751393455974.a n : ℤ) = A072114 n

end A072114

/-! ## A072114.P17969581037488263158

`∑[floor(A007814(∑{e}[n, #]+13)/4)]`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A072114

/-- `∑[floor(A007814(∑{e}[n, #]+13)/4)]` -/
def P17969581037488263158.Spec : Prop :=
  ∀ n, P17969581037488263158.a n = A072114 n

theorem P17969581037488263158.correct : P17969581037488263158.Spec := by
  intro n
  simp only [A072114]

end A072114

/-! ## A072114.P9895341070424508275

`∑[A101637(A008706(n))]`
-/

namespace A072114.P9895341070424508275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101637 (A008706 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072114.P9895341070424508275

namespace A072114

/-- `∑[A101637(A008706(n))]` -/
def P9895341070424508275.Spec : Prop :=
  ∀ n, P9895341070424508275.a n = A072114 n

end A072114

/-! ## A072114.P9747137741381738180

`∑[A101637(A008574(n)+n)]`
-/

namespace A072114.P9747137741381738180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101637 (A008574 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072114.P9747137741381738180

namespace A072114

/-- `∑[A101637(A008574(n)+n)]` -/
def P9747137741381738180.Spec : Prop :=
  ∀ n, P9747137741381738180.a n = A072114 n

end A072114

/-! ## A072114.P14143143157799784696

`∑[A101637(A008458(n)-n)]`
-/

namespace A072114.P14143143157799784696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101637 (A008458 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072114.P14143143157799784696

namespace A072114

/-- `∑[A101637(A008458(n)-n)]` -/
def P14143143157799784696.Spec : Prop :=
  ∀ n, P14143143157799784696.a n = A072114 n

end A072114

/-! ## A072114.P18209932836052794493

`∑[A101605(n+1)]-A101605(n+1)`
-/

namespace A072114.P18209932836052794493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101605 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A101605 (n + 1)

end

end A072114.P18209932836052794493

namespace A072114

/-- `∑[A101605(n+1)]-A101605(n+1)` -/
def P18209932836052794493.Spec : Prop :=
  ∀ n, P18209932836052794493.a n = A072114 n

end A072114

/-! ## A072114.P10054682338680611936

`∑[A101637(2*(n+1))]-A101637(2*(n+1))`
-/

namespace A072114.P10054682338680611936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101637 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A101637 (2 * (n + 1))

end

end A072114.P10054682338680611936

namespace A072114

/-- `∑[A101637(2*(n+1))]-A101637(2*(n+1))` -/
def P10054682338680611936.Spec : Prop :=
  ∀ n, P10054682338680611936.a n = A072114 n

end A072114

/-! ## A072114.P4846258695904134708

`∑[char[eq[3, ∑{e}[n, #]]]]`
-/

namespace A072114.P4846258695904134708
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f5 n), Nat.factorization (f5 n) p

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f3 j = f4 j) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072114.P4846258695904134708

namespace A072114

/-- `∑[char[eq[3, ∑{e}[n, #]]]]` -/
def P4846258695904134708.Spec : Prop :=
  ∀ n, (P4846258695904134708.a n : ℤ) = A072114 n

end A072114

/-! ## A072114.P12670940872980593674

`fp[eq[3, ∑{e}[n, #]]]`
-/

namespace A072114.P12670940872980593674
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f4 n), Nat.factorization (f4 n) p

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A072114.P12670940872980593674

namespace A072114

/-- `fp[eq[3, ∑{e}[n, #]]]` -/
def P12670940872980593674.Spec : Prop :=
  ∀ n, (P12670940872980593674.a n : ℤ) = A072114 n

end A072114

/-! ## A072114.P17359615491856304107

`∑[A064911(∑{e}[n, #]!)]`
-/

namespace A072114.P17359615491856304107
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064911 (Nat.factorial (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072114.P17359615491856304107

namespace A072114

/-- `∑[A064911(∑{e}[n, #]!)]` -/
def P17359615491856304107.Spec : Prop :=
  ∀ n, P17359615491856304107.a n = A072114 n

end A072114

/-! ## A072114.P6528901051118642463

`∑[char[A328664(n+2)]]`
-/

namespace A072114.P6528901051118642463
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328664 (n + 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072114.P6528901051118642463

namespace A072114

/-- `∑[char[A328664(n+2)]]` -/
def P6528901051118642463.Spec : Prop :=
  ∀ n, (P6528901051118642463.a n : ℤ) = A072114 n

end A072114

/-!
# A072116: a(n) = (2n)!/(phi(2n)!)^2.

The programs for A072116, the canonical program `A072116.P11373128378396612627` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072116 has offset 1).

The definition of A072116 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A072116.P11373128378396612627

`(2*(n+1))!/A000010(2*(n+1))!²`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A072116

/-- `(2*(n+1))!/A000010(2*(n+1))!²` -/
def P11373128378396612627.Spec : Prop :=
  ∀ n, P11373128378396612627.a n = (A072116 (n + 1) : ℚ)

end A072116

/-! ## A072116.P13077289777980108214

`A000142(2*(n+1))/A001044(A000010(2*(n+1)))`
-/

namespace A072116.P13077289777980108214
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 (2 * (n + 1)) : ℚ) / (A001044 (A000010 (2 * (n + 1))).toNat : ℚ)

end

end A072116.P13077289777980108214

namespace A072116

/-- `A000142(2*(n+1))/A001044(A000010(2*(n+1)))` -/
def P13077289777980108214.Spec : Prop :=
  ∀ n, P13077289777980108214.a n = (A072116 (n + 1) : ℚ)

end A072116

/-!
# A072118: a(n) = (2*n)!/core(n!)^2/(n+1) where core(x) is the squarefree part of x.

The programs for A072118, the canonical program `A072118.P12861172535850328345` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072118 has offset 1).

The definition of A072118 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A072118.P12861172535850328345

`(2*(n+1))!/A007913((n+1)!)²/(n+2)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A072118

/-- `(2*(n+1))!/A007913((n+1)!)²/(n+2)` -/
def P12861172535850328345.Spec : Prop :=
  ∀ n, P12861172535850328345.a n = (A072118 (n + 1) : ℚ)

end A072118

/-! ## A072118.P3656057247788585022

`A055071(n+1)²*A000108(n+1)`
-/

namespace A072118.P3656057247788585022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055071 (n + 1) ^ 2 * A000108 (n + 1)

end

end A072118.P3656057247788585022

namespace A072118

/-- `A055071(n+1)²*A000108(n+1)` -/
def P3656057247788585022.Spec : Prop :=
  ∀ n, P3656057247788585022.a n = A072118 (n + 1)

end A072118

/-!
# A072119: Least k such that k(k+1)(k+2)...(k+n) divides C(2k,k).

The programs for A072119, there is no canonical definition to state claims against.
-/

/-! ## A072119.P3177123135614048947

`A109497(A349132(n+1)^3)`
-/

namespace A072119.P3177123135614048947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109497 (A349132 (n + 1) ^ 3).toNat

end

end A072119.P3177123135614048947

/-!
# A072120: Least k such that n! divides C(2k,k).

The programs for A072120, there is no canonical definition to state claims against.
-/

/-! ## A072120.P6280208102833862910

`A324287(A001003(n)-A117525(n))`
-/

namespace A072120.P6280208102833862910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324287 (A001003 n - A117525 n).toNat

end

end A072120.P6280208102833862910

/-!
# A072121: a(1) = 1; for n > 1, a(n) = smallest number > a(n-1) having at least n divisors.

The programs for A072121, there is no canonical definition to state claims against.
-/

/-! ## A072121.P12423688463477589900

`lt[A356020(n+1), A057643(n+1)]+1`
-/

namespace A072121.P12423688463477589900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356020 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057643 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A072121.P12423688463477589900

/-! ## A072121.P9330328839890806210

`lt[A087897(n), A331090(A033630(n))]`
-/

namespace A072121.P9330328839890806210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087897 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331090 (A033630 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A072121.P9330328839890806210

/-! ## A072121.P2872599259338681571

`∑[abs(A349382(A066843(n)))]`
-/

namespace A072121.P2872599259338681571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A349382 (A066843 n).toNat|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072121.P2872599259338681571

/-! ## A072121.P16458692886614147861

`∑[A053828(A005378(n)!)]`
-/

namespace A072121.P16458692886614147861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053828 (Nat.factorial (A005378 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072121.P16458692886614147861

/-! ## A072121.P13865946341252908814

`∑[A053828(∏[A151682(n)])]`
-/

namespace A072121.P13865946341252908814
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151682 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053828 (∏ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072121.P13865946341252908814

/-!
# A072122: Numbers with 12 odd integers in their Collatz (or 3x+1) trajectory.

The programs for A072122, there is no canonical definition to state claims against.
-/

/-! ## A072122.P5515056569251138599

`eq[12, A078719(A028310(n))]`
-/

namespace A072122.P5515056569251138599
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078719 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A072122.P5515056569251138599

/-! ## A072122.P6165940532722777315

`A020725(eq[11, A006667(n+1)])`
-/

namespace A072122.P6165940532722777315
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006667 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A072122.P6165940532722777315

/-! ## A072122.P13255601805350348130

`eq[12, A078719(A060000(n+1))]`
-/

namespace A072122.P13255601805350348130
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078719 (A060000 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A072122.P13255601805350348130

/-! ## A072122.P15272489301594719333

`A354236(A155212(n+8)-3)`
-/

namespace A072122.P15272489301594719333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354236 (A155212 (n + 8) - 3).toNat

end

end A072122.P15272489301594719333

/-! ## A072122.P851139238465428089

`eq[11, A006667(A004277(n))]`
-/

namespace A072122.P851139238465428089
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006667 (A004277 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A072122.P851139238465428089

/-! ## A072122.P1213106686803604501

`eq[11, A006667(A008574(n))]`
-/

namespace A072122.P1213106686803604501
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006667 (A008574 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A072122.P1213106686803604501

/-!
# A072123: Remainder when Fibonacci(n) is divided by prime(n).

The programs for A072123, the canonical program `A072123.P4796038655168487234` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072123 has offset 1).

The definition of A072123 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A072123.P4796038655168487234

`A000045(n+1)%A000040(n+1)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A072123

/-- `A000045(n+1)%A000040(n+1)` -/
def P4796038655168487234.Spec : Prop :=
  ∀ n, P4796038655168487234.a n = A072123 (n + 1)

theorem P4796038655168487234.correct : P4796038655168487234.Spec := by
  intro n
  simp only [A072123, Nat.add_sub_cancel]

end A072123

/-! ## A072123.P14808284791049504412

`∑[A212804(n)]%p?[A352844(n)]`
-/

namespace A072123.P14808284791049504412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352844 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n))

end

end A072123.P14808284791049504412

namespace A072123

/-- `∑[A212804(n)]%p?[A352844(n)]` -/
def P14808284791049504412.Spec : Prop :=
  ∀ n, P14808284791049504412.a n = A072123 (n + 1)

end A072123

/-! ## A072123.P18150756112346972985

`A000045(n+1)%Δ[A007504(n)]`
-/

namespace A072123.P18150756112346972985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000045 (n + 1)) (f1 (n + 1) - f1 n)

end

end A072123.P18150756112346972985

namespace A072123

/-- `A000045(n+1)%Δ[A007504(n)]` -/
def P18150756112346972985.Spec : Prop :=
  ∀ n, P18150756112346972985.a n = A072123 (n + 1)

end A072123

/-! ## A072123.P16193012739039963475

`A004397(n+1)%A000040(n+1)`
-/

namespace A072123.P16193012739039963475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004397 (n + 1)) (A000040 (n + 1))

end

end A072123.P16193012739039963475

namespace A072123

/-- `A004397(n+1)%A000040(n+1)` -/
def P16193012739039963475.Spec : Prop :=
  ∀ n, P16193012739039963475.a n = A072123 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16193012739039963475.correct : P16193012739039963475.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A072123] [A072123.P16193012739039963475.a, A072123.P4796038655168487234.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000045, A000045.P11838749114346432762.a, A004397, A004397.P5971588523546230997.a]

end A072123

/-! ## A072123.P13239726659641201636

`A212804(n+2)%A000040(n+1)`
-/

namespace A072123.P13239726659641201636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A212804 (n + 2)) (A000040 (n + 1))

end

end A072123.P13239726659641201636

namespace A072123

/-- `A212804(n+2)%A000040(n+1)` -/
def P13239726659641201636.Spec : Prop :=
  ∀ n, P13239726659641201636.a n = A072123 (n + 1)

end A072123

/-! ## A072123.P9431084931276075885

`(A000071(n+1)+1)%A000040(n+1)`
-/

namespace A072123.P9431084931276075885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000071 (n + 1) + 1) (A000040 (n + 1))

end

end A072123.P9431084931276075885

namespace A072123

/-- `(A000071(n+1)+1)%A000040(n+1)` -/
def P9431084931276075885.Spec : Prop :=
  ∀ n, P9431084931276075885.a n = A072123 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9431084931276075885.correct : P9431084931276075885.Spec := by
  intro n
  simp only [A072123, Nat.add_sub_cancel, A072123.P9431084931276075885.a, A072123.P4796038655168487234.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A072123

/-! ## A072123.P9818026637369816596

`(A001611(n+1)-1)%A000040(n+1)`
-/

namespace A072123.P9818026637369816596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001611 (n + 1) - 1) (A000040 (n + 1))

end

end A072123.P9818026637369816596

namespace A072123

/-- `(A001611(n+1)-1)%A000040(n+1)` -/
def P9818026637369816596.Spec : Prop :=
  ∀ n, P9818026637369816596.a n = A072123 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9818026637369816596.correct : P9818026637369816596.Spec := by
  intro n
  simp only [A072123, Nat.add_sub_cancel, A072123.P9818026637369816596.a, A072123.P4796038655168487234.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000045, A000045.P11838749114346432762.a, A001611, A001611.P16593652898942925329.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A072123

/-! ## A072123.P1665950934957919626

`A272912(2*n+1)%A000040(n+1)`
-/

namespace A072123.P1665950934957919626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A272912 (2 * n + 1)) (A000040 (n + 1))

end

end A072123.P1665950934957919626

namespace A072123

/-- `A272912(2*n+1)%A000040(n+1)` -/
def P1665950934957919626.Spec : Prop :=
  ∀ n, P1665950934957919626.a n = A072123 (n + 1)

end A072123

/-! ## A072123.P12384059369230928423

`A000045(n+1)-A000040(n+1)*A130732(n+1)`
-/

namespace A072123.P12384059369230928423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) - A000040 (n + 1) * A130732 (n + 1)

end

end A072123.P12384059369230928423

namespace A072123

/-- `A000045(n+1)-A000040(n+1)*A130732(n+1)` -/
def P12384059369230928423.Spec : Prop :=
  ∀ n, P12384059369230928423.a n = A072123 (n + 1)

end A072123

/-! ## A072123.P12107038042388696524

`A123231(2*n+1)%A000040(n+1)`
-/

namespace A072123.P12107038042388696524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A123231 (2 * n + 1)) (A000040 (n + 1))

end

end A072123.P12107038042388696524

namespace A072123

/-- `A123231(2*n+1)%A000040(n+1)` -/
def P12107038042388696524.Spec : Prop :=
  ∀ n, P12107038042388696524.a n = A072123 (n + 1)

end A072123

/-! ## A072123.P8253114166619755814

`A163227(2*n+1)%A000040(n+1)`
-/

namespace A072123.P8253114166619755814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A163227 (2 * n + 1)) (A000040 (n + 1))

end

end A072123.P8253114166619755814

namespace A072123

/-- `A163227(2*n+1)%A000040(n+1)` -/
def P8253114166619755814.Spec : Prop :=
  ∀ n, P8253114166619755814.a n = A072123 (n + 1)

end A072123

/-! ## A072123.P6308914592563544562

`Δ[A000071(n+2)]%A000040(n+1)`
-/

namespace A072123.P6308914592563544562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A000040 (n + 1))

end

end A072123.P6308914592563544562

namespace A072123

/-- `Δ[A000071(n+2)]%A000040(n+1)` -/
def P6308914592563544562.Spec : Prop :=
  ∀ n, P6308914592563544562.a n = A072123 (n + 1)

end A072123

/-! ## A072123.P13409505098785429308

`A138822(n+1)%A000040(n+1)`
-/

namespace A072123.P13409505098785429308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A138822 (n + 1)) (A000040 (n + 1))

end

end A072123.P13409505098785429308

namespace A072123

/-- `A138822(n+1)%A000040(n+1)` -/
def P13409505098785429308.Spec : Prop :=
  ∀ n, P13409505098785429308.a n = A072123 (n + 1)

end A072123

/-!
# A072125: Concatenation of first n entries (digits) of A007376 is not divisible by 3.

The programs for A072125, there is no canonical definition to state claims against.
-/

/-! ## A072125.P9118225860629396050

`eq[1, gcd(3, A054632(n))]`
-/

namespace A072125.P9118225860629396050
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 3 (A054632 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A072125.P9118225860629396050

/-! ## A072125.P13761725474669648697

`lt[0, A054632(n+1)²%3]+1`
-/

namespace A072125.P13761725474669648697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A054632 (n + 1) ^ 2) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A072125.P13761725474669648697

/-! ## A072125.P9921626840837880782

`eq[1, A054632(1+n)²%3]+1`
-/

namespace A072125.P9921626840837880782
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A054632 (1 + n) ^ 2) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A072125.P9921626840837880782

/-! ## A072125.P886652707529299747

`record[(n+1)/gcd(9, ∑[A007376(n+1)])]`
-/

namespace A072125.P886652707529299747
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007376 (n + 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.gcd 9 (∑ j ∈ Finset.range (n + 1), f2 j) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072125.P886652707529299747

/-! ## A072125.P2945536829509048412

`eq[1, A010142(A054632(n))]`
-/

namespace A072125.P2945536829509048412
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010142 (A054632 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A072125.P2945536829509048412

/-! ## A072125.P1508456893405371897

`eq[1, A010142(∑[A007376(n)])]`
-/

namespace A072125.P1508456893405371897
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007376 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010142 (∑ j ∈ Finset.range (n + 1), f3 j).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A072125.P1508456893405371897

/-! ## A072125.P1100789688756371964

`eq[A010177(A054632(n)), A057427(n)]`
-/

namespace A072125.P1100789688756371964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010177 (A054632 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A072125.P1100789688756371964

/-!
# A072126: Parity of the decimal digits of log(2).

The programs for A072126, there is no canonical definition to state claims against.
-/

/-! ## A072126.P5045826622328045034

`floor(A016655(n)/5)`
-/

namespace A072126.P5045826622328045034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A016655 (n + 1) : ℚ) / 5⌋

end

end A072126.P5045826622328045034

/-! ## A072126.P1058467074640770162

`A002162((n-1)%(n+1))%2`
-/

namespace A072126.P1058467074640770162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002162 (Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ)).toNat) 2

end

end A072126.P1058467074640770162

/-! ## A072126.P10334353021193504832

`A002162(A028310(n)-1)%2`
-/

namespace A072126.P10334353021193504832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002162 (A028310 n - 1).toNat) 2

end

end A072126.P10334353021193504832

/-! ## A072126.P9416361029659533409

`and(1, A002162(A016825(n)%(n+1)))`
-/

namespace A072126.P9416361029659533409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A002162 (Int.tmod (A016825 n) (n + 1 : ℤ)).toNat)

end

end A072126.P9416361029659533409

/-! ## A072126.P2258967090290046438

`and(1, A002162(A123108(2*n)-1))`
-/

namespace A072126.P2258967090290046438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A002162 (A123108 (2 * n) - 1).toNat)

end

end A072126.P2258967090290046438

/-!
# A072128: Number of pairs of complex Golay sequences of length n.

The programs for A072128, there is no canonical definition to state claims against.
-/

/-! ## A072128.P273422228179155102

`A364567((4*(n+1)-1)^3+1)`
-/

namespace A072128.P273422228179155102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364567 (((4 * (n + 1) : ℤ) - 1) ^ 3 + 1).toNat

end

end A072128.P273422228179155102

/-! ## A072128.P16134998049037188211

`A061142(6*(n+1)*2^(n+2))`
-/

namespace A072128.P16134998049037188211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (6 * (n + 1) * 2 ^ (n + 2))

end

end A072128.P16134998049037188211

/-!
# A072129: Number of distinct ways of arranging the squares {1,4,9,...,(2n)^2} in a circle so that the sum of each two adjacent entries is a prime.

The programs for A072129, there is no canonical definition to state claims against.
-/

/-! ## A072129.P8814436060915335829

`A122197(A025239(n+1))*A330054(n)`
-/

namespace A072129.P8814436060915335829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122197 (A025239 (n + 1)).toNat * A330054 n

end

end A072129.P8814436060915335829

/-! ## A072129.P9958136397279445012

`and(A253560(A000583(n+3)), A293742(n))`
-/

namespace A072129.P9958136397279445012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A253560 (A000583 (n + 3)).toNat) (A293742 n)

end

end A072129.P9958136397279445012

/-!
# A072130: a(n+1) - 3*a(n) + a(n-1) = (2/3)*(1+w^(n+1)+w^(2*n+2)); a(1) = 0, a(2) = 1; where w is the cubic root of unity.

The programs for A072130, the canonical program `A072130.P12128710866314497501` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072130 has offset 1).

The definition of A072130 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A072130.P16207999370520618395

`ogf((x+2x^2-x^4)/(1-3x+x^2-x^3+3x^4-x^5))`
-/

namespace A072130.P16207999370520618395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 2, 0, -1] [1, -3, 1, -1, 3, -1] n

end

end A072130.P16207999370520618395

namespace A072130

/-- `ogf((x+2x^2-x^4)/(1-3x+x^2-x^3+3x^4-x^5))` -/
def P16207999370520618395.Spec : Prop :=
  ∀ n, P16207999370520618395.a n = A072130 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16207999370520618395.correct : P16207999370520618395.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A072130, Nat.add_sub_cancel, A072130.P16207999370520618395.a, A072130.P12128710866314497501.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A072130

/-! ## A072130.P12128710866314497501

`3*a(n-1)-a(n-2)+a(n-3)-3*a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=5, a(3)=14, a(4)=37`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A072130

/-- `3*a(n-1)-a(n-2)+a(n-3)-3*a(n-4)+a(n-5)` -/
def P12128710866314497501.Spec : Prop :=
  ∀ n, P12128710866314497501.a n = A072130 (n + 1)

theorem P12128710866314497501.correct : P12128710866314497501.Spec := by
  intro n
  simp only [A072130, Nat.add_sub_cancel]

end A072130

/-! ## A072130.P1478879618786137949

`A245968(Δ[n²])`
-/

namespace A072130.P1478879618786137949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245968 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A072130.P1478879618786137949

namespace A072130

/-- `A245968(Δ[n²])` -/
def P1478879618786137949.Spec : Prop :=
  ∀ n, P1478879618786137949.a n = A072130 (n + 1)

end A072130

/-! ## A072130.P14042271319396624914

`A173495(Δ[n²])-1`
-/

namespace A072130.P14042271319396624914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173495 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A072130.P14042271319396624914

namespace A072130

/-- `A173495(Δ[n²])-1` -/
def P14042271319396624914.Spec : Prop :=
  ∀ n, P14042271319396624914.a n = A072130 (n + 1)

end A072130

/-! ## A072130.P6671930174558905211

`floor(∑[A000032(2*n)/2])-1`
-/

namespace A072130.P6671930174558905211
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 (2 * n) : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋ - 1

end

end A072130.P6671930174558905211

namespace A072130

/-- `floor(∑[A000032(2*n)/2])-1` -/
def P6671930174558905211.Spec : Prop :=
  ∀ n, P6671930174558905211.a n = A072130 (n + 1)

end A072130

/-! ## A072130.P7282273296184265620

`A173714(2*n)-A278718(2*n)`
-/

namespace A072130.P7282273296184265620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173714 (2 * n) - A278718 (2 * n)

end

end A072130.P7282273296184265620

namespace A072130

/-- `A173714(2*n)-A278718(2*n)` -/
def P7282273296184265620.Spec : Prop :=
  ∀ n, P7282273296184265620.a n = A072130 (n + 1)

end A072130

/-! ## A072130.P15759862905559395080

`A226956(2*n+1)-A010892(n)²`
-/

namespace A072130.P15759862905559395080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226956 (2 * n + 1) - A010892 n ^ 2

end

end A072130.P15759862905559395080

namespace A072130

/-- `A226956(2*n+1)-A010892(n)²` -/
def P15759862905559395080.Spec : Prop :=
  ∀ n, P15759862905559395080.a n = A072130 (n + 1)

end A072130

/-! ## A072130.P692324541300175855

`A173714(2*n)-Δ[A002264(n+1)]`
-/

namespace A072130.P692324541300175855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173714 (2 * n) - (f1 (n + 1) - f1 n)

end

end A072130.P692324541300175855

namespace A072130

/-- `A173714(2*n)-Δ[A002264(n+1)]` -/
def P692324541300175855.Spec : Prop :=
  ∀ n, P692324541300175855.a n = A072130 (n + 1)

end A072130

/-! ## A072130.P5936674378600219556

`A173714(2*n)-Δ[A008620(n+1)]`
-/

namespace A072130.P5936674378600219556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173714 (2 * n) - (f1 (n + 1) - f1 n)

end

end A072130.P5936674378600219556

namespace A072130

/-- `A173714(2*n)-Δ[A008620(n+1)]` -/
def P5936674378600219556.Spec : Prop :=
  ∀ n, P5936674378600219556.a n = A072130 (n + 1)

end A072130

/-! ## A072130.P16913362354742772408

`A293014(2*n)+∑[A000045(2*n)]`
-/

namespace A072130.P16913362354742772408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293014 (2 * n) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072130.P16913362354742772408

namespace A072130

/-- `A293014(2*n)+∑[A000045(2*n)]` -/
def P16913362354742772408.Spec : Prop :=
  ∀ n, P16913362354742772408.a n = A072130 (n + 1)

end A072130

/-! ## A072130.P5249650506150764176

`A004695(2*(n+1))+A004695(2*n)`
-/

namespace A072130.P5249650506150764176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004695 (2 * (n + 1)) + A004695 (2 * n)

end

end A072130.P5249650506150764176

namespace A072130

/-- `A004695(2*(n+1))+A004695(2*n)` -/
def P5249650506150764176.Spec : Prop :=
  ∀ n, P5249650506150764176.a n = A072130 (n + 1)

end A072130

/-! ## A072130.P3216245379134778132

`A173434(2*n+1)+A000045(2*n)`
-/

namespace A072130.P3216245379134778132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173434 (2 * n + 1) + A000045 (2 * n)

end

end A072130.P3216245379134778132

namespace A072130

/-- `A173434(2*n+1)+A000045(2*n)` -/
def P3216245379134778132.Spec : Prop :=
  ∀ n, P3216245379134778132.a n = A072130 (n + 1)

end A072130

/-! ## A072130.P11786667073813186734

`A201864(2*n+1)+A000045(2*n)`
-/

namespace A072130.P11786667073813186734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201864 (2 * n + 1) + A000045 (2 * n)

end

end A072130.P11786667073813186734

namespace A072130

/-- `A201864(2*n+1)+A000045(2*n)` -/
def P11786667073813186734.Spec : Prop :=
  ∀ n, P11786667073813186734.a n = A072130 (n + 1)

end A072130

/-! ## A072130.P6020368932073697284

`A147600(2*n)-A147997(2*n+1)`
-/

namespace A072130.P6020368932073697284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147600 (2 * n) - A147997 (2 * n + 1)

end

end A072130.P6020368932073697284

namespace A072130

/-- `A147600(2*n)-A147997(2*n+1)` -/
def P6020368932073697284.Spec : Prop :=
  ∀ n, P6020368932073697284.a n = A072130 (n + 1)

end A072130

/-! ## A072130.P12277339289418942578

`A279890(2*n+1)-A212804(2*n)`
-/

namespace A072130.P12277339289418942578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279890 (2 * n + 1) - A212804 (2 * n)

end

end A072130.P12277339289418942578

namespace A072130

/-- `A279890(2*n+1)-A212804(2*n)` -/
def P12277339289418942578.Spec : Prop :=
  ∀ n, P12277339289418942578.a n = A072130 (n + 1)

end A072130

/-! ## A072130.P8849919914587618638

`A108014(2*n)-2*A278718(2*n)`
-/

namespace A072130.P8849919914587618638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108014 (2 * n) - 2 * A278718 (2 * n)

end

end A072130.P8849919914587618638

namespace A072130

/-- `A108014(2*n)-2*A278718(2*n)` -/
def P8849919914587618638.Spec : Prop :=
  ∀ n, P8849919914587618638.a n = A072130 (n + 1)

end A072130

/-! ## A072130.P7938830597308761431

`A226956(2*n+1)-A128834(n+1)²`
-/

namespace A072130.P7938830597308761431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226956 (2 * n + 1) - A128834 (n + 1) ^ 2

end

end A072130.P7938830597308761431

namespace A072130

/-- `A226956(2*n+1)-A128834(n+1)²` -/
def P7938830597308761431.Spec : Prop :=
  ∀ n, P7938830597308761431.a n = A072130 (n + 1)

end A072130

/-! ## A072130.P3956942295734017040

`A173173(2*n+1)+A000045(2*n)-1`
-/

namespace A072130.P3956942295734017040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173173 (2 * n + 1) + (A000045 (2 * n) - 1)

end

end A072130.P3956942295734017040

namespace A072130

/-- `A173173(2*n+1)+A000045(2*n)-1` -/
def P3956942295734017040.Spec : Prop :=
  ∀ n, P3956942295734017040.a n = A072130 (n + 1)

end A072130

/-! ## A072130.P10605092327839477245

`A000045(2*n+1)+A293014(2*n)-1`
-/

namespace A072130.P10605092327839477245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n + 1) + (A293014 (2 * n) - 1)

end

end A072130.P10605092327839477245

namespace A072130

/-- `A000045(2*n+1)+A293014(2*n)-1` -/
def P10605092327839477245.Spec : Prop :=
  ∀ n, P10605092327839477245.a n = A072130 (n + 1)

end A072130

/-! ## A072130.P7447079339491474000

`A099517(2*n+1)-A000045(2*n+1)`
-/

namespace A072130.P7447079339491474000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099517 (2 * n + 1) - A000045 (2 * n + 1)

end

end A072130.P7447079339491474000

namespace A072130

/-- `A099517(2*n+1)-A000045(2*n+1)` -/
def P7447079339491474000.Spec : Prop :=
  ∀ n, P7447079339491474000.a n = A072130 (n + 1)

end A072130

/-!
# A072131: T_7(n) in the notation of Bergeron et al., u_k(n) in the notation of Gessel: Related to Young tableaux of bounded height.

The programs for A072131, there is no canonical definition to state claims against.
-/

/-! ## A072131.P4179503816549944903

`A047888(A000124(n+6)+6)`
-/

namespace A072131.P4179503816549944903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047888 (A000124 (n + 6) + 6).toNat

end

end A072131.P4179503816549944903

/-! ## A072131.P1264021791745977081

`A214015(A155212(n+5))`
-/

namespace A072131.P1264021791745977081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214015 (A155212 (n + 5)).toNat

end

end A072131.P1264021791745977081

/-! ## A072131.P3331495973226760509

`record[A214015(A056000(n+1)+2)]`
-/

namespace A072131.P3331495973226760509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214015 (A056000 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072131.P3331495973226760509

/-! ## A072131.P16294770054044906679

`record[A214015(A027379(n+3)-5)]`
-/

namespace A072131.P16294770054044906679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214015 (A027379 (n + 3) - 5).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072131.P16294770054044906679

/-! ## A072131.P15523670237177441697

`record[A214015(A155212(A008619(n)))]`
-/

namespace A072131.P15523670237177441697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214015 (A155212 (A008619 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072131.P15523670237177441697

/-! ## A072131.P9611923161631873668

`record[A214015(A155212(A028242(n)))]`
-/

namespace A072131.P9611923161631873668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214015 (A155212 (A028242 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072131.P9611923161631873668

/-!
# A072132: T_8(n) in the notation of Bergeron et al., u_k(n) in the notation of Gessel: Related to Young tableaux of bounded height.

The programs for A072132, there is no canonical definition to state claims against.
-/

/-! ## A072132.P10076086276422161408

`A047888(A000217(n+7)+8)`
-/

namespace A072132.P10076086276422161408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047888 (A000217 (n + 7) + 8).toNat

end

end A072132.P10076086276422161408

/-! ## A072132.P15068579379343762804

`record[A214015(A056000(n)+1)]`
-/

namespace A072132.P15068579379343762804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214015 (A056000 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072132.P15068579379343762804

/-! ## A072132.P18220841155925763193

`record[A214015(A155212(n)-1)]`
-/

namespace A072132.P18220841155925763193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214015 (A155212 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072132.P18220841155925763193

/-! ## A072132.P17833456578527348095

`record[A214015(A052905(n)+n)]`
-/

namespace A072132.P17833456578527348095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214015 (A052905 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072132.P17833456578527348095

/-! ## A072132.P13930492540951999332

`A214015(A000124(n+10)-10)`
-/

namespace A072132.P13930492540951999332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214015 (A000124 (n + 10) - 10).toNat

end

end A072132.P13930492540951999332

/-! ## A072132.P14400065812144967920

`record[A214015(A055999(n+1)-3)]`
-/

namespace A072132.P14400065812144967920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214015 (A055999 (n + 1) - 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072132.P14400065812144967920

/-!
# A072133: T_9(n) in the notation of Bergeron et al., u_k(n) in the notation of Gessel: Related to Young tableaux of bounded height.

The programs for A072133, there is no canonical definition to state claims against.
-/

/-! ## A072133.P753343262570251731

`A047888(A000217(n+7)+9)`
-/

namespace A072133.P753343262570251731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047888 (A000217 (n + 7) + 9).toNat

end

end A072133.P753343262570251731

/-! ## A072133.P6505559706261053366

`A214015(A056000(n+6))`
-/

namespace A072133.P6505559706261053366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214015 (A056000 (n + 6)).toNat

end

end A072133.P6505559706261053366

/-!
# A072134: Second generation sequence in which each number is skipped that can be written as sum of distinct previous entries. To make the first generation we start with all natural numbers: this gives the powers of 2 (A000079). For the second generation we start with the natural numbers from which are removed the numbers of the first generation.

The programs for A072134, the canonical program `A072134.P8768291983303801287` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072134 has offset 0).

The definition of A072134 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 334 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A072134.P12908128115089338640

`ogf((3+8x+2x^2-11x^3-9x^4-3x^5)/(1+x-3x^2-3x^3))`
-/

namespace A072134.P12908128115089338640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 8, 2, -11, -9, -3] [1, 1, -3, -3] n

end

end A072134.P12908128115089338640

namespace A072134

/-- `ogf((3+8x+2x^2-11x^3-9x^4-3x^5)/(1+x-3x^2-3x^3))` -/
def P12908128115089338640.Spec : Prop :=
  ∀ n, P12908128115089338640.a n = A072134 n

end A072134

/-! ## A072134.P12989639973351480257

`A062547(n)+C(2, A028310(n))`
-/

namespace A072134.P12989639973351480257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062547 n + (Nat.choose 2 (A028310 n).toNat : ℤ)

end

end A072134.P12989639973351480257

namespace A072134

/-- `A062547(n)+C(2, A028310(n))` -/
def P12989639973351480257.Spec : Prop :=
  ∀ n, P12989639973351480257.a n = A072134 n

end A072134

/-! ## A072134.P8768291983303801287

`C(2, ceil(2^(n-1)))+2*3^floor(n/2)-(-1)^n`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A072134

/-- `C(2, ceil(2^(n-1)))+2*3^floor(n/2)-(-1)^n` -/
def P8768291983303801287.Spec : Prop :=
  ∀ n, P8768291983303801287.a n = (A072134 n : ℚ)

end A072134

/-! ## A072134.P7633155563263546232

`A062547(n)+C(A029837(n+3), A274396(n+1))`
-/

namespace A072134.P7633155563263546232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062547 n + (Nat.choose (A029837 (n + 3)).toNat (A274396 (n + 1)).toNat : ℤ)

end

end A072134.P7633155563263546232

namespace A072134

/-- `A062547(n)+C(A029837(n+3), A274396(n+1))` -/
def P7633155563263546232.Spec : Prop :=
  ∀ n, P7633155563263546232.a n = A072134 n

end A072134

/-! ## A072134.P1302542643754932988

`A062547(n)+C(2, A000142(n))`
-/

namespace A072134.P1302542643754932988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062547 n + (Nat.choose 2 (A000142 n).toNat : ℤ)

end

end A072134.P1302542643754932988

namespace A072134

/-- `A062547(n)+C(2, A000142(n))` -/
def P1302542643754932988.Spec : Prop :=
  ∀ n, P1302542643754932988.a n = A072134 n

end A072134

/-!
# A072136: Position of the first zero in the fractional part of the base n expansion of Pi.

The programs for A072136, there is no canonical definition to state claims against.
-/

/-! ## A072136.P5948194624490447661

`∏{e}[a(n-1)*∑[∑[n]], #]` with `a(0)=3, a(1)=0, a(2)=2, a(3)=0, a(4)=2, a(5)=1`
-/

namespace A072136.P5948194624490447661
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 0, 2, 0, 2, 1] fun n f1 =>
  f1 (n - 1) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A072136.P5948194624490447661

/-! ## A072136.P755991483244029170

`A198317(or(7, ∑[n]))`
-/

namespace A072136.P755991483244029170
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198317 (Nat.lor 7 (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A072136.P755991483244029170

/-! ## A072136.P7183481074452413067

`ceil(A029893(n+1)/68)`
-/

namespace A072136.P7183481074452413067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A029893 (n + 1) : ℚ) / 68⌉

end

end A072136.P7183481074452413067

/-! ## A072136.P7294034862629519817

`A063925(a(n-2))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1, a(5)=1, a(6)=3`
-/

namespace A072136.P7294034862629519817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1, 1, 1, 3] fun n a =>
  A063925 (a (n - 2)).toNat

end

end A072136.P7294034862629519817

/-! ## A072136.P10288389072184267011

`1+floor(A000720((2^n+1)²)/210)`
-/

namespace A072136.P10288389072184267011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ⌊(A000720 ((2 ^ n + 1) ^ 2) : ℚ) / 210⌋

end

end A072136.P10288389072184267011

/-!
# A072137: Length of the preperiodic part of the 'Reverse and Subtract' trajectory of n.

The programs for A072137, there is no canonical definition to state claims against.
-/

/-! ## A072137.P17993874626057626153

`A399707(n)%A151963(n)`
-/

namespace A072137.P17993874626057626153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A399707 n) (A151963 n)

end

end A072137.P17993874626057626153

/-! ## A072137.P5072896136666362889

`A401020(n)%A151963(n)`
-/

namespace A072137.P5072896136666362889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A401020 n) (A151963 n)

end

end A072137.P5072896136666362889

/-!
# A072138: Smallest k whose 'Reverse and Subtract' trajectory has a preperiodic part of length n.

The programs for A072138, there is no canonical definition to state claims against.
-/

/-! ## A072138.P16805667928593986727

`A004184(A109891(n))`
-/

namespace A072138.P16805667928593986727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004184 (A109891 n).toNat

end

end A072138.P16805667928593986727

/-! ## A072138.P16937501420810352640

`A109891(A055647(n))`
-/

namespace A072138.P16937501420810352640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109891 (A055647 n).toNat

end

end A072138.P16937501420810352640

/-! ## A072138.P1735618942798955525

`A023443(A109891(n)+1)`
-/

namespace A072138.P1735618942798955525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A109891 n + 1).toNat

end

end A072138.P1735618942798955525

/-!
# A072140: The period length of the 'Reverse and Subtract' trajectory of n is greater than 1.

The programs for A072140, there is no canonical definition to state claims against.
-/

/-! ## A072140.P413428656102985160

`A317291(A306593(n+2)+A008621(n))`
-/

namespace A072140.P413428656102985160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317291 (A306593 (n + 2) + A008621 n).toNat

end

end A072140.P413428656102985160

/-!
# A072141: Numbers n such that two applications of 'Reverse and Subtract' lead to n, whereas one application does not lead to n.

The programs for A072141, there is no canonical definition to state claims against.
-/

/-! ## A072141.P13274764099647693278

`∪[A008918(n+1), A101704(n+2)]`
-/

namespace A072141.P13274764099647693278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008918 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101704 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A072141.P13274764099647693278

/-! ## A072141.P9646335344049648831

`∪[2*A001232(n+1), A101704(n+2)]`
-/

namespace A072141.P9646335344049648831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001232 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101704 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A072141.P9646335344049648831

/-! ## A072141.P15500127803014545415

`∪[6*A001232(n+1), A008918(n+1)]`
-/

namespace A072141.P15500127803014545415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A001232 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008918 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A072141.P15500127803014545415

/-! ## A072141.P2315844424474804998

`(3-A008919(n+1)%2)*A008919(n+1)`
-/

namespace A072141.P2315844424474804998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - Int.tmod (A008919 (n + 1)) 2) * A008919 (n + 1)

end

end A072141.P2315844424474804998

/-! ## A072141.P1681413698384148496

`∪[A008918(n+1), A285040(n+1)+A008918(n+1)]`
-/

namespace A072141.P1681413698384148496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008918 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285040 (n + 1) + A008918 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A072141.P1681413698384148496

/-! ## A072141.P14019712626662343653

`∪[A008918(n+1), A222815(n+1)-A008918(n+1)]`
-/

namespace A072141.P14019712626662343653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008918 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222815 (n + 1) - A008918 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A072141.P14019712626662343653

/-!
# A072146: Numbers n with property that n sets a new record for the length of the preperiodic part of the 'Reverse and Subtract' trajectory of n.

The programs for A072146, there is no canonical definition to state claims against.
-/

/-! ## A072146.P10759532472790747889

`A072138(A072147(n+1))`
-/

namespace A072146.P10759532472790747889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072138 (A072147 (n + 1)).toNat

end

end A072146.P10759532472790747889

/-! ## A072146.P16395519769344714060

`A109891(A072147(1+n))`
-/

namespace A072146.P16395519769344714060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109891 (A072147 (1 + n)).toNat

end

end A072146.P16395519769344714060

/-!
# A072147: Records for the length of the preperiodic part of the 'Reverse and Subtract' trajectories.

The programs for A072147, there is no canonical definition to state claims against.
-/

/-! ## A072147.P8842594556439083624

`eq[A004736(A091595(n)), A320536(n+2)]`
-/

namespace A072147.P8842594556439083624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (A091595 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320536 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A072147.P8842594556439083624

/-!
# A072149: Coordination sequence for AlPO_4-11 structure with respect to node (X) where decagon and two hexagons meet.

The programs for A072149, the canonical program `A072149.P4298413534709046719` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072149 has offset 0).

The definition of A072149 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1441 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A072149.P4298413534709046719

`ogf((1+3x+7x^2+10x^3+13x^4+14x^5+15x^6+16x^7+15x^8+14x^9+13x^10+10x^11+7x^12+3x^13+x^14)/(1+x^2-x^3-x^5-x^9-x^11+x^12+x^14))`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A072149

/-- `ogf((1+3x+7x^2+10x^3+13x^4+14x^5+15x^6+16x^7+15x^8+14x^9+13x^10+10x^11+7x^12+3x^13+x^14)/(1+x^2-x^3-x^5-x^9-x^11+x^12+x^14))` -/
def P4298413534709046719.Spec : Prop :=
  ∀ n, P4298413534709046719.a n = A072149 n

theorem P4298413534709046719.correct : P4298413534709046719.Spec := by
  intro n
  simp only [A072149]

end A072149

/-!
# A072150: Coordination sequence for AlPO_4-11 structure with respect to node (Y) where decagon, hexagon and square meet and is adjacent to node of type (X).

The programs for A072150, the canonical program `A072150.P7899580344826784914` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072150 has offset 0).

The definition of A072150 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7501 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A072150.P11203480880834418691

`ogf((1+3x+5x^2+7x^3+7x^4+8x^5+9x^6+8x^7+7x^8+7x^9+5x^10+3x^11+x^12)/(1-x^3-x^9+x^12))`
-/

namespace A072150.P11203480880834418691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 5, 7, 7, 8, 9, 8, 7, 7, 5, 3, 1] [1, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 1] n

end

end A072150.P11203480880834418691

namespace A072150

/-- `ogf((1+3x+5x^2+7x^3+7x^4+8x^5+9x^6+8x^7+7x^8+7x^9+5x^10+3x^11+x^12)/(1-x^3-x^9+x^12))` -/
def P11203480880834418691.Spec : Prop :=
  ∀ n, P11203480880834418691.a n = A072150 n

end A072150

/-! ## A072150.P7899580344826784914

`A008486(n)-A002264(A265667(n+1))`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A072150

/-- `A008486(n)-A002264(A265667(n+1))` -/
def P7899580344826784914.Spec : Prop :=
  ∀ n, P7899580344826784914.a n = A072150 n

theorem P7899580344826784914.correct : P7899580344826784914.Spec := by
  intro n
  simp only [A072150]

end A072150

/-! ## A072150.P8373136506316275305

`A008574(n)-A002264(A265667(n+1))-n`
-/

namespace A072150.P8373136506316275305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 n - A002264 (A265667 (n + 1)).toNat - (n : ℤ)

end

end A072150.P8373136506316275305

namespace A072150

/-- `A008574(n)-A002264(A265667(n+1))-n` -/
def P8373136506316275305.Spec : Prop :=
  ∀ n, P8373136506316275305.a n = A072150 n

end A072150

/-! ## A072150.P15844179925796700456

`A004275(n+1)-A002264(A265667(n+1))+n`
-/

namespace A072150.P15844179925796700456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (n + 1) - A002264 (A265667 (n + 1)).toNat + (n : ℤ)

end

end A072150.P15844179925796700456

namespace A072150

/-- `A004275(n+1)-A002264(A265667(n+1))+n` -/
def P15844179925796700456.Spec : Prop :=
  ∀ n, P15844179925796700456.a n = A072150 n

end A072150

/-! ## A072150.P9782410832333757817

`A004396(A315563(n))-A265187(n+1)`
-/

namespace A072150.P9782410832333757817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A315563 n).toNat - A265187 (n + 1)

end

end A072150.P9782410832333757817

namespace A072150

/-- `A004396(A315563(n))-A265187(n+1)` -/
def P9782410832333757817.Spec : Prop :=
  ∀ n, P9782410832333757817.a n = A072150 n

end A072150

/-! ## A072150.P8869969293685523715

`A004525(A008458(n))-A002264(A265667(n+1))`
-/

namespace A072150.P8869969293685523715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A008458 n).toNat - A002264 (A265667 (n + 1)).toNat

end

end A072150.P8869969293685523715

namespace A072150

/-- `A004525(A008458(n))-A002264(A265667(n+1))` -/
def P8869969293685523715.Spec : Prop :=
  ∀ n, P8869969293685523715.a n = A072150 n

end A072150

/-!
# A072151: Coordination sequence for AlPO_4-11 structure with respect to node (Z) where decagon, hexagon and square meet and is not adjacent to node of type (X).

The programs for A072151, the canonical program `A072151.P12562406519962327312` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072151 has offset 0).

The definition of A072151 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A072151.P12562406519962327312

`ogf((1+3x+6x^2+9x^3+13x^4+15x^5+16x^6+16x^7+16x^8+15x^9+13x^10+9x^11+6x^12+3x^13+x^14)/(1+x^2-x^3-x^5-x^9-x^11+x^12+x^14))`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A072151

/-- `ogf((1+3x+6x^2+9x^3+13x^4+15x^5+16x^6+16x^7+16x^8+15x^9+13x^10+9x^11+6x^12+3x^13+x^14)/(1+x^2-x^3-x^5-x^9-x^11+x^12+x^14))` -/
def P12562406519962327312.Spec : Prop :=
  ∀ n, P12562406519962327312.a n = A072151 n

theorem P12562406519962327312.correct : P12562406519962327312.Spec := by
  intro n
  simp only [A072151]

end A072151

/-! ## A072151.P17220322866111725663

`A124766(A301754(n+1))+A007094(2*n)`
-/

namespace A072151.P17220322866111725663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124766 (A301754 (n + 1)).toNat + A007094 (2 * n)

end

end A072151.P17220322866111725663

namespace A072151

/-- `A124766(A301754(n+1))+A007094(2*n)` -/
def P17220322866111725663.Spec : Prop :=
  ∀ n, P17220322866111725663.a n = A072151 n

end A072151

/-!
# A072153: Coordination sequence for VPl-5 structure with respect to node (Y) where 18-gon, hexagon and square meet.

The programs for A072153, the canonical program `A072153.P1267043142337686904` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072153 has offset 0).

The definition of A072153 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A072153.P1267043142337686904

`ogf((1+2x+3x^2+3x^3+3x^4+3x^5+3x^6+3x^7+3x^8+2x^9+x^10)/(1-x+x^2-x^3-x^7+x^8-x^9+x^10))`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A072153

/-- `ogf((1+2x+3x^2+3x^3+3x^4+3x^5+3x^6+3x^7+3x^8+2x^9+x^10)/(1-x+x^2-x^3-x^7+x^8-x^9+x^10))` -/
def P1267043142337686904.Spec : Prop :=
  ∀ n, P1267043142337686904.a n = A072153 n

theorem P1267043142337686904.correct : P1267043142337686904.Spec := by
  intro n
  simp only [A072153]

end A072153

/-! ## A072153.P15671203336583528979

`A004396(A315634(n))-A004525(3*n)`
-/

namespace A072153.P15671203336583528979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A315634 n).toNat - A004525 (3 * n)

end

end A072153.P15671203336583528979

namespace A072153

/-- `A004396(A315634(n))-A004525(3*n)` -/
def P15671203336583528979.Spec : Prop :=
  ∀ n, P15671203336583528979.a n = A072153 n

end A072153

/-!
# A072154: Coordination sequence for the planar net 4.6.12.

The programs for A072154, the canonical program `A072154.P2000532468975015435` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072154 has offset 0).

The definition of A072154 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4580 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A072154.P14308475836854297252

`ogf((1+2x+2x^2+2x^3+2x^4+2x^5+x^6)/(1-x-x^5+x^6))`
-/

namespace A072154.P14308475836854297252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 2, 2, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] n

end

end A072154.P14308475836854297252

namespace A072154

/-- `ogf((1+2x+2x^2+2x^3+2x^4+2x^5+x^6)/(1-x-x^5+x^6))` -/
def P14308475836854297252.Spec : Prop :=
  ∀ n, P14308475836854297252.a n = A072154 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14308475836854297252.correct : P14308475836854297252.Spec := by
  sequence_tactic Tactics.keepers_merged [A072154] [A072154.P14308475836854297252.a, A072154.P2000532468975015435.f1, A072154.P2000532468975015435.a] []

end A072154

/-! ## A072154.P7183603197158258034

`a(n-1)+a(n-5)-a(n-6)` with `a(0)=1, a(1)=3, a(2)=5, a(3)=7, a(4)=9, a(5)=12, a(6)=15`
-/

namespace A072154.P7183603197158258034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 5, 7, 9, 12, 15] fun n a =>
  a (n - 1) + a (n - 5) - a (n - 6)

end

end A072154.P7183603197158258034

namespace A072154

/-- `a(n-1)+a(n-5)-a(n-6)` -/
def P7183603197158258034.Spec : Prop :=
  ∀ n, P7183603197158258034.a n = A072154 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7183603197158258034.correct : P7183603197158258034.Spec := by
  sequence_tactic Tactics.keepers_merged [A072154] [A072154.P7183603197158258034.a, A072154.P2000532468975015435.f1, A072154.P2000532468975015435.a] []

end A072154

/-! ## A072154.P13738614352505545187

`comp[a(n-2)+7]+n` with `a(0)=0, a(1)=6, a(2)=8`
-/

namespace A072154.P13738614352505545187
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 6, 8] fun n f1 =>
  f1 (n - 2) + 7

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n

end

end A072154.P13738614352505545187

namespace A072154

/-- `comp[a(n-2)+7]+n` -/
def P13738614352505545187.Spec : Prop :=
  ∀ n, (P13738614352505545187.a n : ℤ) = A072154 n

end A072154

/-! ## A072154.P13387945203552988565

`comp[∑[gcd(2, n)²+1]]+1+n`
-/

namespace A072154.P13387945203552988565
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n ^ 2 + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1 + n

end

end A072154.P13387945203552988565

namespace A072154

/-- `comp[∑[gcd(2, n)²+1]]+1+n` -/
def P13387945203552988565.Spec : Prop :=
  ∀ n, (P13387945203552988565.a n : ℤ) = A072154 n

end A072154

/-! ## A072154.P2000532468975015435

`∑[floor(a(n-5))]` with `a(0)=1, a(1)=2, a(2)=2, a(3)=2, a(4)=2, a(5)=3, a(6)=3`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A072154

/-- `∑[floor(a(n-5))]` -/
def P2000532468975015435.Spec : Prop :=
  ∀ n, (P2000532468975015435.a n : ℤ) = A072154 n

theorem P2000532468975015435.correct : P2000532468975015435.Spec := by
  intro n
  simp only [A072154]

end A072154

/-! ## A072154.P8720876649816285389

`∑[runs[A310640(n+1)]]+n`
-/

namespace A072154.P8720876649816285389
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A310640 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A072154.P8720876649816285389

namespace A072154

/-- `∑[runs[A310640(n+1)]]+n` -/
def P8720876649816285389.Spec : Prop :=
  ∀ n, (P8720876649816285389.a n : ℤ) = A072154 n

end A072154

/-! ## A072154.P14870984654536168666

`A250120(n)-2*comp[Δ[lcm(3, n)]]`
-/

namespace A072154.P14870984654536168666
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250120 n - (2 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ)

end

end A072154.P14870984654536168666

namespace A072154

/-- `A250120(n)-2*comp[Δ[lcm(3, n)]]` -/
def P14870984654536168666.Spec : Prop :=
  ∀ n, P14870984654536168666.a n = A072154 n

end A072154

/-! ## A072154.P4639730574494049460

`comp[∑[A177499(2*(n+1))+1]]+1+n`
-/

namespace A072154.P4639730574494049460
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177499 (2 * (n + 1)) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1 + n

end

end A072154.P4639730574494049460

namespace A072154

/-- `comp[∑[A177499(2*(n+1))+1]]+1+n` -/
def P4639730574494049460.Spec : Prop :=
  ∀ n, (P4639730574494049460.a n : ℤ) = A072154 n

end A072154

/-! ## A072154.P6718149200171364229

`A301729(A047448(n+1))`
-/

namespace A072154.P6718149200171364229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301729 (A047448 (n + 1)).toNat

end

end A072154.P6718149200171364229

namespace A072154

/-- `A301729(A047448(n+1))` -/
def P6718149200171364229.Spec : Prop :=
  ∀ n, P6718149200171364229.a n = A072154 n

end A072154

/-! ## A072154.P11199180465071818130

`floor(A301730(n)/A040000(n))`
-/

namespace A072154.P11199180465071818130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A301730 n : ℚ) / (A040000 n : ℚ)⌋

end

end A072154.P11199180465071818130

namespace A072154

/-- `floor(A301730(n)/A040000(n))` -/
def P11199180465071818130.Spec : Prop :=
  ∀ n, P11199180465071818130.a n = A072154 n

end A072154

/-! ## A072154.P10385690808574062403

`A047363(n+1)+A028310(n)`
-/

namespace A072154.P10385690808574062403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047363 (n + 1) + A028310 n

end

end A072154.P10385690808574062403

namespace A072154

/-- `A047363(n+1)+A028310(n)` -/
def P10385690808574062403.Spec : Prop :=
  ∀ n, P10385690808574062403.a n = A072154 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10385690808574062403.correct : P10385690808574062403.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A072154] [A072154.P10385690808574062403.a, A072154.P2000532468975015435.f1, A072154.P2000532468975015435.a] [A028310, A028310.P18130301328277559831.a, A047363, A047363.P7486090247302327639.a]

end A072154

/-! ## A072154.P16801938164882806958

`A008574(n)-A047486(n+1)`
-/

namespace A072154.P16801938164882806958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 n - A047486 (n + 1)

end

end A072154.P16801938164882806958

namespace A072154

/-- `A008574(n)-A047486(n+1)` -/
def P16801938164882806958.Spec : Prop :=
  ∀ n, P16801938164882806958.a n = A072154 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16801938164882806958.correct : P16801938164882806958.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A072154] [A072154.P16801938164882806958.a, A072154.P2000532468975015435.f1, A072154.P2000532468975015435.a] [A008574, A008574.P1300280032690682112.a, A047486, A047486.P6506762595393263252.a]

end A072154

/-! ## A072154.P5656680355890142781

`A250120(n)-A151988(2*n)`
-/

namespace A072154.P5656680355890142781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250120 n - A151988 (2 * n)

end

end A072154.P5656680355890142781

namespace A072154

/-- `A250120(n)-A151988(2*n)` -/
def P5656680355890142781.Spec : Prop :=
  ∀ n, P5656680355890142781.a n = A072154 n

end A072154

/-! ## A072154.P969180453161572618

`2*A265078(n)-A299258(n)`
-/

namespace A072154.P969180453161572618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A265078 n - A299258 n

end

end A072154.P969180453161572618

namespace A072154

/-- `2*A265078(n)-A299258(n)` -/
def P969180453161572618.Spec : Prop :=
  ∀ n, P969180453161572618.a n = A072154 n

end A072154

/-! ## A072154.P13284840209751515572

`∪[A092242(n+1), A136290(n)]`
-/

namespace A072154.P13284840209751515572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092242 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136290 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A072154.P13284840209751515572

namespace A072154

/-- `∪[A092242(n+1), A136290(n)]` -/
def P13284840209751515572.Spec : Prop :=
  ∀ n, (P13284840209751515572.a n : ℤ) = A072154 n

end A072154

/-! ## A072154.P5223304961890716129

`∪[A263536(n+1), A136290(n)]`
-/

namespace A072154.P5223304961890716129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263536 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136290 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A072154.P5223304961890716129

namespace A072154

/-- `∪[A263536(n+1), A136290(n)]` -/
def P5223304961890716129.Spec : Prop :=
  ∀ n, (P5223304961890716129.a n : ℤ) = A072154 n

end A072154

/-! ## A072154.P10693000405953128014

`A250120(n)-2*A047263(n+1)`
-/

namespace A072154.P10693000405953128014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250120 n - 2 * A047263 (n + 1)

end

end A072154.P10693000405953128014

namespace A072154

/-- `A250120(n)-2*A047263(n+1)` -/
def P10693000405953128014.Spec : Prop :=
  ∀ n, P10693000405953128014.a n = A072154 n

end A072154

/-! ## A072154.P7926962264471068691

`A047309(n+1)+A004273(n)-n`
-/

namespace A072154.P7926962264471068691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047309 (n + 1) + (A004273 n - (n : ℤ))

end

end A072154.P7926962264471068691

namespace A072154

/-- `A047309(n+1)+A004273(n)-n` -/
def P7926962264471068691.Spec : Prop :=
  ∀ n, P7926962264471068691.a n = A072154 n

end A072154

/-! ## A072154.P4578588112916666806

`A047363(n+1)+A004277(n)-n`
-/

namespace A072154.P4578588112916666806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047363 (n + 1) + (A004277 n - (n : ℤ))

end

end A072154.P4578588112916666806

namespace A072154

/-- `A047363(n+1)+A004277(n)-n` -/
def P4578588112916666806.Spec : Prop :=
  ∀ n, P4578588112916666806.a n = A072154 n

end A072154

/-! ## A072154.P6390550768647612867

`A008486(n)-A047486(n+1)+n`
-/

namespace A072154.P6390550768647612867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 n - A047486 (n + 1) + (n : ℤ)

end

end A072154.P6390550768647612867

namespace A072154

/-- `A008486(n)-A047486(n+1)+n` -/
def P6390550768647612867.Spec : Prop :=
  ∀ n, P6390550768647612867.a n = A072154 n

end A072154

/-!
# A072155: Denominator of Sum_{k=1..n} phi(k)/k.

The programs for A072155, there is no canonical definition to state claims against.
-/

/-! ## A072155.P16975539651265128350

`(A250034(n+1)+A071708(n+1))/(n+2)`
-/

namespace A072155.P16975539651265128350
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250034 (n + 1) + A071708 (n + 1) : ℚ) / (n + 2 : ℚ)

end

end A072155.P16975539651265128350

/-! ## A072155.P10928919369950227157

`gcd((n+1)*A250033(n+1), A250033(n+2))`
-/

namespace A072155.P10928919369950227157
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n + 1 : ℤ) * A250033 (n + 1)) (A250033 (n + 2))

end

end A072155.P10928919369950227157

/-! ## A072155.P3249230419945389252

`gcd(A083346(A002805(n+1)), A250033(n+2))`
-/

namespace A072155.P3249230419945389252
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A083346 (A002805 (n + 1)).toNat) (A250033 (n + 2))

end

end A072155.P3249230419945389252

/-! ## A072155.P10379983764922604268

`A007913(∏[A210437(n+1)])`
-/

namespace A072155.P10379983764922604268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210437 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A072155.P10379983764922604268

/-! ## A072155.P16876263528006206827

`A083346(A002805(n+1)*A112857(n))`
-/

namespace A072155.P16876263528006206827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083346 (A002805 (n + 1) * A112857 n).toNat

end

end A072155.P16876263528006206827

/-!
# A072156: Numerator of Sum_{k=1..n} phi(k)/k^2.

The programs for A072156, there is no canonical definition to state claims against.
-/

/-! ## A072156.P1362483006773529556

`A051724(A125796(n)+A036234(2*(n+1)))`
-/

namespace A072156.P1362483006773529556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051724 (A125796 n + A036234 (2 * (n + 1))).toNat

end

end A072156.P1362483006773529556

/-!
# A072157: Denominator of Sum_{k=1..n} phi(k)/k^2.

The programs for A072157, there is no canonical definition to state claims against.
-/

/-! ## A072157.P16983885763033016055

`A064549(∏[A332881(n+1)])`
-/

namespace A072157.P16983885763033016055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332881 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064549 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A072157.P16983885763033016055

/-! ## A072157.P11985592131466622965

`lcm(A000027(a(n-1)), A065642(n+1))` with `a(0)=1`
-/

namespace A072157.P11985592131466622965
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.lcm (A000027 (a (n - 1))) (A065642 (n + 1))

end

end A072157.P11985592131466622965

/-! ## A072157.P11454299043967499758

`∏{p}[A055772(2*n+3), #]*A003418(n+1)`
-/

namespace A072157.P11454299043967499758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055772 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, p : ℕ) : ℤ) * A003418 (n + 1)

end

end A072157.P11454299043967499758

/-! ## A072157.P9382988611499499331

`A034386(A032559(n+1))*A058312(n+1)`
-/

namespace A072157.P9382988611499499331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034386 (A032559 (n + 1)).toNat * A058312 (n + 1)

end

end A072157.P9382988611499499331

/-! ## A072157.P8515056454211921681

`A007947(A253901(n+2))*A058312(n+1)`
-/

namespace A072157.P8515056454211921681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A253901 (n + 2)).toNat * A058312 (n + 1)

end

end A072157.P8515056454211921681

/-!
# A072159: Denominator of Sum_{k=1..n} phi(k)/k^3.

The programs for A072159, there is no canonical definition to state claims against.
-/

/-! ## A072159.P3955615237940124505

`A000290(A002805(n+1))*A034386(n+1)`
-/

namespace A072159.P3955615237940124505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A002805 (n + 1)).toNat * A034386 (n + 1)

end

end A072159.P3955615237940124505

/-! ## A072159.P7879555914885622863

`A019555(A002805(n+1))*A068589(n+1)`
-/

namespace A072159.P7879555914885622863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019555 (A002805 (n + 1)).toNat * A068589 (n + 1)

end

end A072159.P7879555914885622863

/-! ## A072159.P5068326043687677443

`A019555(A058312(n+1))*A103931(n+1)`
-/

namespace A072159.P5068326043687677443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019555 (A058312 (n + 1)).toNat * A103931 (n + 1)

end

end A072159.P5068326043687677443

/-! ## A072159.P8959514064067631557

`A019555(A069047(n+1))*A103931(n+1)`
-/

namespace A072159.P8959514064067631557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019555 (A069047 (n + 1)).toNat * A103931 (n + 1)

end

end A072159.P8959514064067631557

/-! ## A072159.P2835450120171309382

`A019555(A213999(∑[n+2]-1))*A068589(n+1)`
-/

namespace A072159.P2835450120171309382
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019555 (A213999 (∑ j ∈ Finset.range (n + 1), f1 j - 1)).toNat * A068589 (n + 1)

end

end A072159.P2835450120171309382

/-!
# A072161: Denominator of Sum_{k=1..n} phi(k)/k^4.

The programs for A072161, there is no canonical definition to state claims against.
-/

/-! ## A072161.P16175000271667840621

`∏{p}[A002805(n+1), #]*A069045(n+1)`
-/

namespace A072161.P16175000271667840621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002805 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, p : ℕ) : ℤ) * A069045 (n + 1)

end

end A072161.P16175000271667840621

/-! ## A072161.P3895082164029335241

`A058312(n+1)²*A236563(A058312(n+1))`
-/

namespace A072161.P3895082164029335241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058312 (n + 1) ^ 2 * A236563 (A058312 (n + 1)).toNat

end

end A072161.P3895082164029335241

/-! ## A072161.P18006716394923437156

`A085911(n+1)²*A236563(A085911(n+1))`
-/

namespace A072161.P18006716394923437156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085911 (n + 1) ^ 2 * A236563 (A085911 (n + 1)).toNat

end

end A072161.P18006716394923437156

/-!
# A072162: (Prime(n)+prime(n+1)+prime(n+2))/(n+1) is an integer; sequence gives prime(n).

The programs for A072162, there is no canonical definition to state claims against.
-/

/-! ## A072162.P13545942863984118037

`A141637(A123891(n))`
-/

namespace A072162.P13545942863984118037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141637 (A123891 n).toNat

end

end A072162.P13545942863984118037

/-!
# A072163: a(n)-th factorial is the smallest factorial containing exactly n 2's, or 0 if no such number exists.

The programs for A072163, there is no canonical definition to state claims against.
-/

/-! ## A072163.P11856060023474308678

`fo[A079714(n)-1]`
-/

namespace A072163.P11856060023474308678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079714 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A072163.P11856060023474308678

/-!
# A072164: Numbers k >= 1 such that f(k) = k^k - (k-1)^(k-1) is prime.

The programs for A072164, there is no canonical definition to state claims against.
-/

/-! ## A072164.P18085856846586533766

`A140669(n+1)+1`
-/

namespace A072164.P18085856846586533766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140669 (n + 1) + 1

end

end A072164.P18085856846586533766

/-! ## A072164.P13747304251467078472

`A020725(A140669(n+1))`
-/

namespace A072164.P13747304251467078472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A140669 (n + 1)).toNat

end

end A072164.P13747304251467078472

/-! ## A072164.P11671116804415171887

`A173933(A191828(n))+1`
-/

namespace A072164.P11671116804415171887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173933 (A191828 n).toNat + 1

end

end A072164.P11671116804415171887

/-!
# A072165: Values of Moebius function of the products of two (not necessarily distinct) primes (semiprimes or 2-almost primes, A001358).

The programs for A072165, the canonical program `A072165.P14513375344439937773` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072165 has offset 1).

The definition of A072165 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001358, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A072165.P14513375344439937773

`A008683(A001358(n+1))`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A072165

/-- `A008683(A001358(n+1))` -/
def P14513375344439937773.Spec : Prop :=
  ∀ n, P14513375344439937773.a n = A072165 (n + 1)

theorem P14513375344439937773.correct : P14513375344439937773.Spec := by
  intro n
  simp only [A072165, Nat.add_sub_cancel]

end A072165

/-! ## A072165.P4809920348512906712

`log2(gcd(2, A083681(1+n)))`
-/

namespace A072165.P4809920348512906712
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.gcd 2 (A083681 (1 + n)) : ℝ)

end

end A072165.P4809920348512906712

namespace A072165

/-- `log2(gcd(2, A083681(1+n)))` -/
def P4809920348512906712.Spec : Prop :=
  ∀ n, P4809920348512906712.a n = (A072165 (n + 1) : ℝ)

end A072165

/-! ## A072165.P8021289837637009237

`char[lt[0, A176506(n+1)]]`
-/

namespace A072165.P8021289837637009237
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176506 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A072165.P8021289837637009237

namespace A072165

/-- `char[lt[0, A176506(n+1)]]` -/
def P8021289837637009237.Spec : Prop :=
  ∀ n, (P8021289837637009237.a n : ℤ) = A072165 (n + 1)

end A072165

/-! ## A072165.P17417826113596945817

`char[lt[1, A138510(n+1)]]`
-/

namespace A072165.P17417826113596945817
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138510 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A072165.P17417826113596945817

namespace A072165

/-- `char[lt[1, A138510(n+1)]]` -/
def P17417826113596945817.Spec : Prop :=
  ∀ n, (P17417826113596945817.a n : ℤ) = A072165 (n + 1)

end A072165

/-! ## A072165.P12867512363435360351

`2-∏{e}[A001358(n+1), #]`
-/

namespace A072165.P12867512363435360351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p : ℕ) : ℤ)

end

end A072165.P12867512363435360351

namespace A072165

/-- `2-∏{e}[A001358(n+1), #]` -/
def P12867512363435360351.Spec : Prop :=
  ∀ n, P12867512363435360351.a n = A072165 (n + 1)

end A072165

/-! ## A072165.P1945731517092678653

`A057427(A176506(n+1))`
-/

namespace A072165.P1945731517092678653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A176506 (n + 1)).toNat

end

end A072165.P1945731517092678653

namespace A072165

/-- `A057427(A176506(n+1))` -/
def P1945731517092678653.Spec : Prop :=
  ∀ n, P1945731517092678653.a n = A072165 (n + 1)

end A072165

/-! ## A072165.P5436274748090818872

`A359834(A075818(n+1))`
-/

namespace A072165.P5436274748090818872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359834 (A075818 (n + 1)).toNat

end

end A072165.P5436274748090818872

namespace A072165

/-- `A359834(A075818(n+1))` -/
def P5436274748090818872.Spec : Prop :=
  ∀ n, P5436274748090818872.a n = A072165 (n + 1)

end A072165

/-! ## A072165.P6819896062670790459

`A138532(C(2, A138510(n+1)))`
-/

namespace A072165.P6819896062670790459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138532 (Nat.choose 2 (A138510 (n + 1)).toNat)

end

end A072165.P6819896062670790459

namespace A072165

/-- `A138532(C(2, A138510(n+1)))` -/
def P6819896062670790459.Spec : Prop :=
  ∀ n, P6819896062670790459.a n = A072165 (n + 1)

end A072165

/-! ## A072165.P5374606276077597609

`A001221(A075818(n+1)/2)-1`
-/

namespace A072165.P5374606276077597609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (SequenceMachineLib.roundAway ((A075818 (n + 1) : ℚ) / 2)).toNat - 1

end

end A072165.P5374606276077597609

namespace A072165

/-- `A001221(A075818(n+1)/2)-1` -/
def P5374606276077597609.Spec : Prop :=
  ∀ n, P5374606276077597609.a n = A072165 (n + 1)

end A072165

/-! ## A072165.P13547272084590582646

`A176506(n+1)-A089994(n+1)`
-/

namespace A072165.P13547272084590582646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176506 (n + 1) - A089994 (n + 1)

end

end A072165.P13547272084590582646

namespace A072165

/-- `A176506(n+1)-A089994(n+1)` -/
def P13547272084590582646.Spec : Prop :=
  ∀ n, P13547272084590582646.a n = A072165 (n + 1)

end A072165

/-! ## A072165.P872540643600289198

`A008966(A001358(2*n+1-n))`
-/

namespace A072165.P872540643600289198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (A001358 (2 * n + 1 - n)).toNat

end

end A072165.P872540643600289198

namespace A072165

/-- `A008966(A001358(2*n+1-n))` -/
def P872540643600289198.Spec : Prop :=
  ∀ n, P872540643600289198.a n = A072165 (n + 1)

end A072165

/-! ## A072165.P2949618598457745045

`1-∑{e}[A001358(n+1), A001222(#)]`
-/

namespace A072165.P2949618598457745045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A001222 (Nat.factorization (f1 n).natAbs p)

end

end A072165.P2949618598457745045

namespace A072165

/-- `1-∑{e}[A001358(n+1), A001222(#)]` -/
def P2949618598457745045.Spec : Prop :=
  ∀ n, P2949618598457745045.a n = A072165 (n + 1)

end A072165

/-! ## A072165.P2943212633655599965

`A001221(eq[2, A001222(n+1)]+1)-1`
-/

namespace A072165.P2943212633655599965
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) - 1

end

end A072165.P2943212633655599965

namespace A072165

/-- `A001221(eq[2, A001222(n+1)]+1)-1` -/
def P2943212633655599965.Spec : Prop :=
  ∀ n, P2943212633655599965.a n = A072165 (n + 1)

end A072165

/-! ## A072165.P14963511236735955506

`A000005(eq[2, A001222(n+1)]+1)-3`
-/

namespace A072165.P14963511236735955506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) - 3

end

end A072165.P14963511236735955506

namespace A072165

/-- `A000005(eq[2, A001222(n+1)]+1)-3` -/
def P14963511236735955506.Spec : Prop :=
  ∀ n, P14963511236735955506.a n = A072165 (n + 1)

end A072165

/-! ## A072165.P14982550298816430287

`A001222(A020639(A138510(n+1)))`
-/

namespace A072165.P14982550298816430287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A020639 (A138510 (n + 1)).toNat).toNat

end

end A072165.P14982550298816430287

namespace A072165

/-- `A001222(A020639(A138510(n+1)))` -/
def P14982550298816430287.Spec : Prop :=
  ∀ n, P14982550298816430287.a n = A072165 (n + 1)

end A072165

/-! ## A072165.P10052935028852165389

`A002100(A000005(A001358(n+1))²)`
-/

namespace A072165.P10052935028852165389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002100 (A000005 (A001358 (n + 1)).toNat ^ 2).toNat

end

end A072165.P10052935028852165389

namespace A072165

/-- `A002100(A000005(A001358(n+1))²)` -/
def P10052935028852165389.Spec : Prop :=
  ∀ n, P10052935028852165389.a n = A072165 (n + 1)

end A072165

/-! ## A072165.P14149618968499616248

`A010060(A101296(A001358(n+1))²)`
-/

namespace A072165.P14149618968499616248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A101296 (A001358 (n + 1)).toNat ^ 2).toNat

end

end A072165.P14149618968499616248

namespace A072165

/-- `A010060(A101296(A001358(n+1))²)` -/
def P14149618968499616248.Spec : Prop :=
  ∀ n, P14149618968499616248.a n = A072165 (n + 1)

end A072165

/-! ## A072165.P4175348676328746389

`A057427(A109313(n+1))`
-/

namespace A072165.P4175348676328746389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A109313 (n + 1)).toNat

end

end A072165.P4175348676328746389

namespace A072165

/-- `A057427(A109313(n+1))` -/
def P4175348676328746389.Spec : Prop :=
  ∀ n, P4175348676328746389.a n = A072165 (n + 1)

end A072165

/-! ## A072165.P2919183454387383911

`A072670(A074206(A001358(n+1))²)`
-/

namespace A072165.P2919183454387383911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072670 (A074206 (A001358 (n + 1)).toNat ^ 2).toNat

end

end A072165.P2919183454387383911

namespace A072165

/-- `A072670(A074206(A001358(n+1))²)` -/
def P2919183454387383911.Spec : Prop :=
  ∀ n, P2919183454387383911.a n = A072165 (n + 1)

end A072165

/-! ## A072165.P9491686277621116036

`A111748(A176193(n+1))`
-/

namespace A072165.P9491686277621116036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111748 (A176193 (n + 1)).toNat

end

end A072165.P9491686277621116036

namespace A072165

/-- `A111748(A176193(n+1))` -/
def P9491686277621116036.Spec : Prop :=
  ∀ n, P9491686277621116036.a n = A072165 (n + 1)

end A072165

/-!
# A072166: Triangle in which first row is {1}; to get n-th row take first n numbers greater than last number in previous row which are congruent to 1 (mod n).

The programs for A072166, the canonical program `A072166.P2760346320925595557` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072166 has offset 1).

The definition of A072166 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A072166.P2760346320925595557

`A057427(n)+A033291(n+1)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A072166

/-- `A057427(n)+A033291(n+1)` -/
def P2760346320925595557.Spec : Prop :=
  ∀ n, P2760346320925595557.a n = A072166 (n + 1)

theorem P2760346320925595557.correct : P2760346320925595557.Spec := by
  intro n
  simp only [A072166, Nat.add_sub_cancel]

end A072166

/-! ## A072166.P16034714734016740387

`A033291(n+1)-A057428(n)`
-/

namespace A072166.P16034714734016740387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033291 (n + 1) - A057428 n

end

end A072166.P16034714734016740387

namespace A072166

/-- `A033291(n+1)-A057428(n)` -/
def P16034714734016740387.Spec : Prop :=
  ∀ n, P16034714734016740387.a n = A072166 (n + 1)

end A072166

/-! ## A072166.P5416803085237599437

`A033291(n+1)%A134465(n+1)+1`
-/

namespace A072166.P5416803085237599437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033291 (n + 1)) (A134465 (n + 1)) + 1

end

end A072166.P5416803085237599437

namespace A072166

/-- `A033291(n+1)%A134465(n+1)+1` -/
def P5416803085237599437.Spec : Prop :=
  ∀ n, P5416803085237599437.a n = A072166 (n + 1)

end A072166

/-! ## A072166.P2728638875014837651

`A033291(n+1)+A010051(A020639(n+1))`
-/

namespace A072166.P2728638875014837651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033291 (n + 1) + A010051 (A020639 (n + 1)).toNat

end

end A072166.P2728638875014837651

namespace A072166

/-- `A033291(n+1)+A010051(A020639(n+1))` -/
def P2728638875014837651.Spec : Prop :=
  ∀ n, P2728638875014837651.a n = A072166 (n + 1)

end A072166

/-! ## A072166.P1299942408644017671

`A033291(n+1)+A001221(A034444(n+1))`
-/

namespace A072166.P1299942408644017671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033291 (n + 1) + A001221 (A034444 (n + 1)).toNat

end

end A072166.P1299942408644017671

namespace A072166

/-- `A033291(n+1)+A001221(A034444(n+1))` -/
def P1299942408644017671.Spec : Prop :=
  ∀ n, P1299942408644017671.a n = A072166 (n + 1)

end A072166

/-! ## A072166.P17859587825091321134

`A033291(n+1)+char[A049773(n+1)]`
-/

namespace A072166.P17859587825091321134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049773 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033291 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A072166.P17859587825091321134

namespace A072166

/-- `A033291(n+1)+char[A049773(n+1)]` -/
def P17859587825091321134.Spec : Prop :=
  ∀ n, P17859587825091321134.a n = A072166 (n + 1)

end A072166

/-! ## A072166.P8967141934230429607

`A065475(A033291(n+1))`
-/

namespace A072166.P8967141934230429607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (A033291 (n + 1)).toNat

end

end A072166.P8967141934230429607

namespace A072166

/-- `A065475(A033291(n+1))` -/
def P8967141934230429607.Spec : Prop :=
  ∀ n, P8967141934230429607.a n = A072166 (n + 1)

end A072166

/-! ## A072166.P8550203681995585913

`A181440(A033291(n+1)+1)`
-/

namespace A072166.P8550203681995585913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181440 (A033291 (n + 1) + 1).toNat

end

end A072166.P8550203681995585913

namespace A072166

/-- `A181440(A033291(n+1)+1)` -/
def P8550203681995585913.Spec : Prop :=
  ∀ n, P8550203681995585913.a n = A072166 (n + 1)

end A072166

/-! ## A072166.P9733594912077787251

`A184985(A033291(n+1)+1)`
-/

namespace A072166.P9733594912077787251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184985 (A033291 (n + 1) + 1).toNat

end

end A072166.P9733594912077787251

namespace A072166

/-- `A184985(A033291(n+1)+1)` -/
def P9733594912077787251.Spec : Prop :=
  ∀ n, P9733594912077787251.a n = A072166 (n + 1)

end A072166

/-! ## A072166.P4015611232818129682

`A033291(n+1)+A000035(A106856(n+1))`
-/

namespace A072166.P4015611232818129682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033291 (n + 1) + A000035 (A106856 (n + 1)).toNat

end

end A072166.P4015611232818129682

namespace A072166

/-- `A033291(n+1)+A000035(A106856(n+1))` -/
def P4015611232818129682.Spec : Prop :=
  ∀ n, P4015611232818129682.a n = A072166 (n + 1)

end A072166

/-! ## A072166.P17512587873180747937

`A033291(n+1)+A000035(A075239(n+1))`
-/

namespace A072166.P17512587873180747937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033291 (n + 1) + A000035 (A075239 (n + 1)).toNat

end

end A072166.P17512587873180747937

namespace A072166

/-- `A033291(n+1)+A000035(A075239(n+1))` -/
def P17512587873180747937.Spec : Prop :=
  ∀ n, P17512587873180747937.a n = A072166 (n + 1)

end A072166

/-!
# A072167: T_10(n) in the notation of Bergeron et al., u_10(n) in the notation of Gessel: Related to Young tableaux of bounded height.

The programs for A072167, there is no canonical definition to state claims against.
-/

/-! ## A072167.P681920454684081862

`A047888(A161680(n+10)+10)`
-/

namespace A072167.P681920454684081862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047888 (A161680 (n + 10) + 10).toNat

end

end A072167.P681920454684081862

/-! ## A072167.P14755118856911197228

`A214015(eq[11, A193592(n)])`
-/

namespace A072167.P14755118856911197228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214015 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A072167.P14755118856911197228

/-!
# A072168: Floor of ratio of volume of n-dimensional cube of side 2 to volume of n-dimensional ball of radius 1.

The programs for A072168, there is no canonical definition to state claims against.
-/

/-! ## A072168.P11688469855975236805

`A057649(n)-A010051(A193472(n))`
-/

namespace A072168.P11688469855975236805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057649 n - A010051 (A193472 n).toNat

end

end A072168.P11688469855975236805

/-! ## A072168.P18440354467079595605

`A171481(A350969(n+1)+A330052(n))-A010051(A193472(n))`
-/

namespace A072168.P18440354467079595605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171481 (A350969 (n + 1) + A330052 n).toNat - A010051 (A193472 n).toNat

end

end A072168.P18440354467079595605

/-! ## A072168.P9166659789243116490

`A057649(n%A196418(n+1))`
-/

namespace A072168.P9166659789243116490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057649 (Int.tmod (n : ℤ) (A196418 (n + 1))).toNat

end

end A072168.P9166659789243116490

/-! ## A072168.P4847471699725098784

`gcd(A057649(n), A161716(A007051(n)))`
-/

namespace A072168.P4847471699725098784
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A057649 n) (A161716 (A007051 n).toNat)

end

end A072168.P4847471699725098784

/-! ## A072168.P650523910673048555

`A088847(A057649(n))`
-/

namespace A072168.P650523910673048555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088847 (A057649 n).toNat

end

end A072168.P650523910673048555

/-!
# A072169: Commuting permutations: number of ordered triples of permutations f, g, h in Symm(n) which all commute.

The programs for A072169, there is no canonical definition to state claims against.
-/

/-! ## A072169.P8300050575062570931

`A061256(n)*n!`
-/

namespace A072169.P8300050575062570931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061256 n * (Nat.factorial n : ℤ)

end

end A072169.P8300050575062570931

/-! ## A072169.P14239195426569686534

`A000142(n)*A061256(n)`
-/

namespace A072169.P14239195426569686534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A061256 n

end

end A072169.P14239195426569686534

/-! ## A072169.P16234563999993501212

`A061256(n)*A075263(A000217(n))`
-/

namespace A072169.P16234563999993501212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061256 n * A075263 (A000217 n).toNat

end

end A072169.P16234563999993501212

/-! ## A072169.P16911074627802869622

`A053529(n)/A000041(n)*A061256(n)`
-/

namespace A072169.P16911074627802869622
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053529 n : ℚ) / (A000041 n : ℚ) * (A061256 n : ℚ)

end

end A072169.P16911074627802869622

/-! ## A072169.P1132618699397291077

`n!*A321876(∑[n+2]-1)`
-/

namespace A072169.P1132618699397291077
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A321876 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A072169.P1132618699397291077

/-! ## A072169.P8843697966071272978

`A000142(n)*A321876(∑[n+2]-1)`
-/

namespace A072169.P8843697966071272978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A321876 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A072169.P8843697966071272978

/-!
# A072170: Square array T(n,k) (n >= 0, k >= 2) read by antidiagonals, where T(n,k) is the number of ways of writing n as Sum_{i>=0} c_i 2^i, c_i in {0,1,...,k-1}.

The programs for A072170, there is no canonical definition to state claims against.
-/

/-! ## A072170.P6859941578889486067

`A401014(4*A330964(n))`
-/

namespace A072170.P6859941578889486067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401014 (4 * A330964 n).toNat

end

end A072170.P6859941578889486067

/-! ## A072170.P3119144828706404748

`A105446(A107030(n)+log2(gcd(2, n)))`
-/

namespace A072170.P3119144828706404748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105446 (SequenceMachineLib.roundAway ((A107030 n : ℝ) + Real.logb 2 (Nat.gcd 2 n : ℝ))).toNat

end

end A072170.P3119144828706404748

/-! ## A072170.P6899029335387306361

`A080942(A274741(n))`
-/

namespace A072170.P6899029335387306361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080942 (A274741 n).toNat

end

end A072170.P6899029335387306361

/-! ## A072170.P4685093897616085243

`A393027(A369227(n+1))`
-/

namespace A072170.P4685093897616085243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393027 (A369227 (n + 1)).toNat

end

end A072170.P4685093897616085243

/-! ## A072170.P17945010661343274734

`A209337(n+1)%A219347(n)+1`
-/

namespace A072170.P17945010661343274734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A209337 (n + 1)) (A219347 n) + 1

end

end A072170.P17945010661343274734

/-!
# A072171: Number of stars of visual magnitude n.

The programs for A072171, there is no canonical definition to state claims against.
-/

/-! ## A072171.P16249391923876556380

`A328077(A292333(n+1))`
-/

namespace A072171.P16249391923876556380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328077 (A292333 (n + 1)).toNat

end

end A072171.P16249391923876556380

/-!
# A072172: a(n) = (2*n+1)*5^(2*n+1).

The programs for A072172, the canonical program `A072172.P14508796257515314613` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072172 has offset 0).

The definition of A072172 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*n+1)*5^(2*n+1)` (program `A072172.P14508796257515314613`, by `A072172.P14508796257515314613.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A072172.P843885050689045139

`ogf((5+125x)/(1-50x+625x^2))`
-/

namespace A072172.P843885050689045139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 125] [1, -50, 625] n

end

end A072172.P843885050689045139

namespace A072172

/-- `ogf((5+125x)/(1-50x+625x^2))` -/
def P843885050689045139.Spec : Prop :=
  ∀ n, P843885050689045139.a n = A072172 n

/-- Found by the tactic `generating_function`. -/
theorem P843885050689045139.correct : P843885050689045139.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A072172, Nat.add_sub_cancel, A072172.P843885050689045139.a, A072172.P14508796257515314613.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A072172

/-! ## A072172.P14508796257515314613

`(2*n+1)*5^(2*n+1)`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A072172

/-- `(2*n+1)*5^(2*n+1)` -/
def P14508796257515314613.Spec : Prop :=
  ∀ n, (P14508796257515314613.a n : ℤ) = A072172 n

theorem P14508796257515314613.correct : P14508796257515314613.Spec := by
  intro n
  simp only [A072172]

end A072172

/-! ## A072172.P17056846701901434513

`50*a(n-1)-625*a(n-2)` with `a(0)=5, a(1)=375`
-/

namespace A072172.P17056846701901434513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 375] fun n a =>
  50 * a (n - 1) - 625 * a (n - 2)

end

end A072172.P17056846701901434513

namespace A072172

/-- `50*a(n-1)-625*a(n-2)` -/
def P17056846701901434513.Spec : Prop :=
  ∀ n, P17056846701901434513.a n = A072172 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17056846701901434513.correct : P17056846701901434513.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A072172, Nat.add_sub_cancel, A072172.P17056846701901434513.a, A072172.P14508796257515314613.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A072172, Nat.add_sub_cancel, A072172.P17056846701901434513.a, A072172.P14508796257515314613.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A072172

/-! ## A072172.P4786993050451029499

`filter[n*5^n, #%2]`
-/

namespace A072172.P4786993050451029499
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * 5 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => f1 j % 2 = 1) n)

end

end A072172.P4786993050451029499

namespace A072172

/-- `filter[n*5^n, #%2]` -/
def P4786993050451029499.Spec : Prop :=
  ∀ n, (P4786993050451029499.a n : ℤ) = A072172 n

end A072172

/-! ## A072172.P9952652037959799206

`record[(n+1)*5^xor(1, n)]`
-/

namespace A072172.P9952652037959799206
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * 5 ^ Nat.xor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072172.P9952652037959799206

namespace A072172

/-- `record[(n+1)*5^xor(1, n)]` -/
def P9952652037959799206.Spec : Prop :=
  ∀ n, (P9952652037959799206.a n : ℤ) = A072172 n

end A072172

/-! ## A072172.P13986860121388780891

`record[-((n+1)*(-5)^(n+1))]`
-/

namespace A072172.P13986860121388780891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((n + 1 : ℤ) * (-5) ^ (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072172.P13986860121388780891

namespace A072172

/-- `record[-((n+1)*(-5)^(n+1))]` -/
def P13986860121388780891.Spec : Prop :=
  ∀ n, P13986860121388780891.a n = A072172 n

end A072172

/-! ## A072172.P13698507477142002899

`(2*n+1)*5^runs[fp[n²]]`
-/

namespace A072172.P13698507477142002899
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * 5 ^ (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A072172.P13698507477142002899

namespace A072172

/-- `(2*n+1)*5^runs[fp[n²]]` -/
def P13698507477142002899.Spec : Prop :=
  ∀ n, (P13698507477142002899.a n : ℤ) = A072172 n

end A072172

/-! ## A072172.P16888298049967533422

`(2*n+1)*record[-(5*a(n-1))]` with `a(0)=5`
-/

namespace A072172.P16888298049967533422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5] fun n f1 =>
  -(5 * f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072172.P16888298049967533422

namespace A072172

/-- `(2*n+1)*record[-(5*a(n-1))]` -/
def P16888298049967533422.Spec : Prop :=
  ∀ n, P16888298049967533422.a n = A072172 n

end A072172

/-! ## A072172.P13956063682826970894

`A036291(Δ[n²])`
-/

namespace A072172.P13956063682826970894
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036291 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A072172.P13956063682826970894

namespace A072172

/-- `A036291(Δ[n²])` -/
def P13956063682826970894.Spec : Prop :=
  ∀ n, P13956063682826970894.a n = A072172 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P13956063682826970894.correct : P13956063682826970894.Spec := by
  sequence_tactic Tactics.offset_window_closers [A072172] [A072172.P13956063682826970894.f1, A072172.P13956063682826970894.a, A072172.P14508796257515314613.a] []

end A072172

/-! ## A072172.P16109238100261858127

`A050916(Δ[n²])-1`
-/

namespace A072172.P16109238100261858127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050916 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A072172.P16109238100261858127

namespace A072172

/-- `A050916(Δ[n²])-1` -/
def P16109238100261858127.Spec : Prop :=
  ∀ n, P16109238100261858127.a n = A072172 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16109238100261858127.correct : P16109238100261858127.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A072172] [A072172.P16109238100261858127.f1, A072172.P16109238100261858127.a, A072172.P14508796257515314613.a] [A050916, A050916.P966275114646513705.a]

end A072172

/-!
# A072174: Maximum path length of a crippled knight on an n X n board.

The programs for A072174, there is no canonical definition to state claims against.
-/

/-! ## A072174.P5445548217189030431

`or(n², A044949(2*(n+1)))`
-/

namespace A072174.P5445548217189030431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n ^ 2 : ℤ) (A044949 (2 * (n + 1)))

end

end A072174.P5445548217189030431

/-! ## A072174.P13358955923445069099

`or(n², A215887(2*(n+1)))`
-/

namespace A072174.P13358955923445069099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n ^ 2 : ℤ) (A215887 (2 * (n + 1)))

end

end A072174.P13358955923445069099

/-! ## A072174.P3228757426464279887

`or(n², (A075771(n+1)+n)%3)`
-/

namespace A072174.P3228757426464279887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n ^ 2 : ℤ) (Int.tmod (A075771 (n + 1) + (n : ℤ)) 3)

end

end A072174.P3228757426464279887

/-! ## A072174.P6549412013438021521

`(A001222(n+1)+1+n)%3+n²`
-/

namespace A072174.P6549412013438021521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001222 (n + 1) + 1 + (n : ℤ)) 3 + (n ^ 2 : ℤ)

end

end A072174.P6549412013438021521

/-! ## A072174.P7529710710362788861

`(val(A165851(n+1), 2)+n+1)%3+n²`
-/

namespace A072174.P7529710710362788861
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (A165851 (n + 1)).toNat 2 + (n + 1)) % 3 + n ^ 2

end

end A072174.P7529710710362788861

/-!
# A072175: a(1)=1, a(2)=2, a(n) = a(n-1) + 1 - 2*sign(a(n-2)) for n>2.

The programs for A072175, the canonical program `A072175.P2504350055507988243` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072175 has offset 0).

The definition of A072175 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A072175.P2504350055507988243

`gcd(1-a(n-2), a(n-1))+a(n-1)-a(n-2)` with `a(0)=1, a(1)=2, a(2)=1`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A072175

/-- `gcd(1-a(n-2), a(n-1))+a(n-1)-a(n-2)` -/
def P2504350055507988243.Spec : Prop :=
  ∀ n, P2504350055507988243.a n = A072175 n

theorem P2504350055507988243.correct : P2504350055507988243.Spec := by
  intro n
  simp only [A072175]

end A072175

/-!
# A072176: Unimodal analog of Fibonacci numbers: a(n+1) = Sum_{k=0..floor(n/2)} A071922(n-k,k).

The programs for A072176, the canonical program `A072176.P14881051853867027260` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072176 has offset 1).

The definition of A072176 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A072176.P15151725507704052988

`ogf((1-x-x^2)/(1-2x-x^2+2x^3+x^4-x^5))`
-/

namespace A072176.P15151725507704052988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -1] [1, -2, -1, 2, 1, -1] n

end

end A072176.P15151725507704052988

namespace A072176

/-- `ogf((1-x-x^2)/(1-2x-x^2+2x^3+x^4-x^5))` -/
def P15151725507704052988.Spec : Prop :=
  ∀ n, P15151725507704052988.a n = A072176 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15151725507704052988.correct : P15151725507704052988.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A072176, Nat.add_sub_cancel, A072176.P15151725507704052988.a, A072176.P14881051853867027260.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A072176

/-! ## A072176.P14881051853867027260

`2*a(n-1)+a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=5`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A072176

/-- `2*a(n-1)+a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P14881051853867027260.Spec : Prop :=
  ∀ n, P14881051853867027260.a n = A072176 (n + 1)

theorem P14881051853867027260.correct : P14881051853867027260.Spec := by
  intro n
  simp only [A072176, Nat.add_sub_cancel]

end A072176

/-! ## A072176.P16892460769501020672

`∑{#}[floor(n/2), A071922(C(n-#+1, 2)+#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A072176.P16892460769501020672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A071922 (Nat.choose ((n : ℤ) - (k : ℤ) + 1).toNat 2 + k)

end

end A072176.P16892460769501020672

namespace A072176

/-- `∑{#}[floor(n/2), A071922(C(n-#+1, 2)+#)]` -/
def P16892460769501020672.Spec : Prop :=
  ∀ n, P16892460769501020672.a n = A072176 (n + 1)

end A072176

/-! ## A072176.P17230815522692223278

`A079974(2*n)`
-/

namespace A072176.P17230815522692223278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079974 (2 * n)

end

end A072176.P17230815522692223278

namespace A072176

/-- `A079974(2*n)` -/
def P17230815522692223278.Spec : Prop :=
  ∀ n, P17230815522692223278.a n = A072176 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17230815522692223278.correct : P17230815522692223278.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A072176] [A072176.P17230815522692223278.a, A072176.P14881051853867027260.a] [A079974, A079974.P10582196304377272659.a]

end A072176

/-! ## A072176.P1548557572783401848

`∑[A017898(2*n)]`
-/

namespace A072176.P1548557572783401848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017898 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072176.P1548557572783401848

namespace A072176

/-- `∑[A017898(2*n)]` -/
def P1548557572783401848.Spec : Prop :=
  ∀ n, P1548557572783401848.a n = A072176 (n + 1)

end A072176

/-! ## A072176.P17880942156916590921

`A226517(4*(n+1))+1`
-/

namespace A072176.P17880942156916590921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226517 (4 * (n + 1)) + 1

end

end A072176.P17880942156916590921

namespace A072176

/-- `A226517(4*(n+1))+1` -/
def P17880942156916590921.Spec : Prop :=
  ∀ n, P17880942156916590921.a n = A072176 (n + 1)

end A072176

/-! ## A072176.P7255274030949543728

`A017898(n+n)+a(n-1)` with `a(0)=1`
-/

namespace A072176.P7255274030949543728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017898 (n + n) + a (n - 1)

end

end A072176.P7255274030949543728

namespace A072176

/-- `A017898(n+n)+a(n-1)` -/
def P7255274030949543728.Spec : Prop :=
  ∀ n, P7255274030949543728.a n = A072176 (n + 1)

end A072176

/-! ## A072176.P11334931569210543289

`A052535(n-2)+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A072176.P11334931569210543289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A052535 (n - 2) + a (n - 1)

end

end A072176.P11334931569210543289

namespace A072176

/-- `A052535(n-2)+a(n-1)` -/
def P11334931569210543289.Spec : Prop :=
  ∀ n, P11334931569210543289.a n = A072176 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11334931569210543289.correct : P11334931569210543289.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A072176] [A072176.P11334931569210543289.a, A072176.P14881051853867027260.a] [A052535, A052535.P13167928089564966110.a]

end A072176

/-! ## A072176.P12338233933092222394

`∑[∑[A122789(2*n+1)-A122789(2*n)]]`
-/

namespace A072176.P12338233933092222394
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122789 (2 * n + 1) - A122789 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072176.P12338233933092222394

namespace A072176

/-- `∑[∑[A122789(2*n+1)-A122789(2*n)]]` -/
def P12338233933092222394.Spec : Prop :=
  ∀ n, P12338233933092222394.a n = A072176 (n + 1)

end A072176

/-! ## A072176.P3360860637017871819

`∑[A003269(2*n+1)-A003269(2*n)]`
-/

namespace A072176.P3360860637017871819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003269 (2 * n + 1) - A003269 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072176.P3360860637017871819

namespace A072176

/-- `∑[A003269(2*n+1)-A003269(2*n)]` -/
def P3360860637017871819.Spec : Prop :=
  ∀ n, P3360860637017871819.a n = A072176 (n + 1)

end A072176

/-! ## A072176.P17176494149764961613

`A193146(2*n)-∑[A003269(2*n)]`
-/

namespace A072176.P17176494149764961613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003269 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193146 (2 * n) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072176.P17176494149764961613

namespace A072176

/-- `A193146(2*n)-∑[A003269(2*n)]` -/
def P17176494149764961613.Spec : Prop :=
  ∀ n, P17176494149764961613.a n = A072176 (n + 1)

end A072176

/-! ## A072176.P4704755137097057850

`∑[A103632(2*n)]-A103632(2*n+1)`
-/

namespace A072176.P4704755137097057850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103632 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A103632 (2 * n + 1)

end

end A072176.P4704755137097057850

namespace A072176

/-- `∑[A103632(2*n)]-A103632(2*n+1)` -/
def P4704755137097057850.Spec : Prop :=
  ∀ n, P4704755137097057850.a n = A072176 (n + 1)

end A072176

/-!
# A072177: a(n)-th factorial is the smallest factorial containing exactly n 3's, or 0 if no such number exists.

The programs for A072177, there is no canonical definition to state claims against.
-/

/-! ## A072177.P6810244904171309939

`fo[A079684(n)-1]`
-/

namespace A072177.P6810244904171309939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079684 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A072177.P6810244904171309939

/-!
# A072179: Numbers n such that n^(n+1) - (n+1)^n is prime.

The programs for A072179, there is no canonical definition to state claims against.
-/

/-! ## A072179.P10686148002678388932

`A343112(A059167(n)+n)`
-/

namespace A072179.P10686148002678388932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343112 (A059167 n + (n : ℤ)).toNat

end

end A072179.P10686148002678388932

/-! ## A072179.P5793619598123027512

`A325647(A148204(n))+A008486(n+1)`
-/

namespace A072179.P5793619598123027512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325647 (A148204 n).toNat + A008486 (n + 1)

end

end A072179.P5793619598123027512

/-!
# A072181: a(1) = 1; for n >= 2, suppose a(n-1) = Product p_i^e_i and n = Product p_i^f_i, then a(n) = Product p_i^(e_i*f_i).

The programs for A072181, there is no canonical definition to state claims against.
-/

/-! ## A072181.P17674218170743696893

`A394655(A043316(n+1))`
-/

namespace A072181.P17674218170743696893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394655 (A043316 (n + 1)).toNat

end

end A072181.P17674218170743696893

/-! ## A072181.P13055182204597930276

`A268385(A308819(n+1))`
-/

namespace A072181.P13055182204597930276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268385 (A308819 (n + 1)).toNat

end

end A072181.P13055182204597930276

/-!
# A072182: A Wallis pair (x,y) satisfies sigma(x^2) = sigma(y^2); sequence gives x's for Wallis pairs with x < y (ordered by values of x, then y).

The programs for A072182, there is no canonical definition to state claims against.
-/

/-! ## A072182.P6406755836356897224

`A277896(A251535(n+1))`
-/

namespace A072182.P6406755836356897224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277896 (A251535 (n + 1)).toNat

end

end A072182.P6406755836356897224

/-! ## A072182.P11701752492031401077

`A195199(A045572(n+1))`
-/

namespace A072182.P11701752492031401077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195199 (A045572 (n + 1)).toNat

end

end A072182.P11701752492031401077

/-! ## A072182.P6710162974835688356

`filter[A195199(2*n+1), A011558(#)]`
-/

namespace A072182.P6710162974835688356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195199 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011558 (f1 j).toNat = 1) n)

end

end A072182.P6710162974835688356

/-! ## A072182.P7582417431929007237

`filter[A195199(2*n+1), A168184(#)]`
-/

namespace A072182.P7582417431929007237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195199 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168184 (f1 j).toNat = 1) n)

end

end A072182.P7582417431929007237

/-!
# A072183: Sequence arising from factorization of the Fibonacci numbers.

The programs for A072183, the canonical program `A072183.P11564982511114208187` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072183 has offset 1).

The definition of A072183 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 244 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A072183.P11564982511114208187

`A061446(A000034(n+1)*A283971(n+1))`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A072183

/-- `A061446(A000034(n+1)*A283971(n+1))` -/
def P11564982511114208187.Spec : Prop :=
  ∀ n, P11564982511114208187.a n = A072183 (n + 1)

theorem P11564982511114208187.correct : P11564982511114208187.Spec := by
  intro n
  simp only [A072183, Nat.add_sub_cancel]

end A072183

/-! ## A072183.P17012597079352355072

`ratio[lcm(a(n-1), A005013(n))]` with `a(0)=1`
-/

namespace A072183.P17012597079352355072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Int.lcm (f1 (n - 1) : ℤ) (A005013 n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ)

end

end A072183.P17012597079352355072

namespace A072183

/-- `ratio[lcm(a(n-1), A005013(n))]` -/
def P17012597079352355072.Spec : Prop :=
  ∀ n, P17012597079352355072.a n = (A072183 (n + 1) : ℚ)

end A072183

/-!
# A072185: Primes p = x1x2x3...xn in base 10 such that x1^p1 + x2^p2 + x3^p3 + ... + xn^pn is a prime, where pn is the n-th prime.

The programs for A072185, there is no canonical definition to state claims against.
-/

/-! ## A072185.P9555405617347114206

`p?[A088134(∑[A333737(n)])]`
-/

namespace A072185.P9555405617347114206
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333737 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088134 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A072185.P9555405617347114206

/-! ## A072185.P8850493010673813036

`∩[A088134(n+1), A386352(n+1)]`
-/

namespace A072185.P8850493010673813036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088134 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386352 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A072185.P8850493010673813036

/-! ## A072185.P5547396218086348070

`filter[A084354(n+2), A103842(#)]`
-/

namespace A072185.P5547396218086348070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084354 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A103842 (f1 j).toNat = 1) n)

end

end A072185.P5547396218086348070

/-! ## A072185.P357198080703659293

`p?[xor(A104144(n), A164932(n+1))]`
-/

namespace A072185.P357198080703659293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A104144 n) (A164932 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A072185.P357198080703659293

/-! ## A072185.P5873912937677555032

`∩[A048342(n+1), A084354(n+1)]`
-/

namespace A072185.P5873912937677555032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048342 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084354 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A072185.P5873912937677555032

/-!
# A072186: A Wallis pair (x,y) satisfies sigma(x^2) = sigma(y^2); sequence gives y's for Wallis pairs with x < y (ordered by values of x).

The programs for A072186, there is no canonical definition to state claims against.
-/

/-! ## A072186.P5873339168259054785

`A001068(A072182(n+1)%A327624(n+1))`
-/

namespace A072186.P5873339168259054785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001068 (Int.tmod (A072182 (n + 1)) (A327624 (n + 1))).toNat

end

end A072186.P5873339168259054785

/-! ## A072186.P11287207617757366766

`record[lcm(10, A132016(n+1))/2]`
-/

namespace A072186.P11287207617757366766
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 10 (A132016 (n + 1)) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072186.P11287207617757366766

/-! ## A072186.P7161745749519863328

`A122124(A251536(n+2))`
-/

namespace A072186.P7161745749519863328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122124 (A251536 (n + 2)).toNat

end

end A072186.P7161745749519863328

/-!
# A072187: Number of up-down involutions of length n.

The programs for A072187, there is no canonical definition to state claims against.
-/

/-! ## A072187.P10266673764549189386

`A304872(5*(a(n-2)-a(n-4)))+1` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=2, a(5)=3, a(6)=6`
-/

namespace A072187.P10266673764549189386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1, 2, 3, 6] fun n a =>
  A304872 (5 * (a (n - 2) - a (n - 4))).toNat + 1

end

end A072187.P10266673764549189386

/-! ## A072187.P202283517105368001

`A003005(A007827(n))`
-/

namespace A072187.P202283517105368001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003005 (A007827 n).toNat

end

end A072187.P202283517105368001

/-! ## A072187.P10799311652070756560

`A122921(A054423(n))`
-/

namespace A072187.P10799311652070756560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122921 (A054423 n).toNat

end

end A072187.P10799311652070756560

/-! ## A072187.P7278082299871817691

`A229300(A002992(n))`
-/

namespace A072187.P7278082299871817691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229300 (A002992 n).toNat

end

end A072187.P7278082299871817691

/-!
# A072188: Numbers k that divide sigma(k-1)+sigma(k)+sigma(k+1), where sigma() is the "sum of integer divisors" function.

The programs for A072188, there is no canonical definition to state claims against.
-/

/-! ## A072188.P17547032193742390108

`A318082(A002293(n))+A001787(A318082(n+1))`
-/

namespace A072188.P17547032193742390108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318082 (A002293 n).toNat + A001787 (A318082 (n + 1)).toNat

end

end A072188.P17547032193742390108

/-!
# A072190: Indices of primes with primitive root 2.

The programs for A072190, there is no canonical definition to state claims against.
-/

/-! ## A072190.P8070048905004890416

`eq[2, A001918(1+n)]+1`
-/

namespace A072190.P8070048905004890416
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001918 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A072190.P8070048905004890416

/-! ## A072190.P16368322543353396151

`eq[2, A002233(1+n)]+1`
-/

namespace A072190.P16368322543353396151
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002233 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A072190.P16368322543353396151

/-! ## A072190.P16466384041758177498

`eq[2, A122028(1+n)]+1`
-/

namespace A072190.P16466384041758177498
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122028 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A072190.P16466384041758177498

/-! ## A072190.P16219858400180136928

`eq[2, A127807(n+1)]+1`
-/

namespace A072190.P16219858400180136928
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127807 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A072190.P16219858400180136928

/-! ## A072190.P6895548007467606259

`eq[2, A229709(n+1)]+1`
-/

namespace A072190.P6895548007467606259
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229709 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A072190.P6895548007467606259

/-! ## A072190.P8798705603481021180

`eq[2, A236306(n+1)]+1`
-/

namespace A072190.P8798705603481021180
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236306 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A072190.P8798705603481021180

/-! ## A072190.P1202594239606604867

`eq[2, A268616(n+1)]+1`
-/

namespace A072190.P1202594239606604867
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268616 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A072190.P1202594239606604867

/-! ## A072190.P5656460862121983113

`eq[1, A001917(n+2)]+2`
-/

namespace A072190.P5656460862121983113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001917 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A072190.P5656460862121983113

/-! ## A072190.P12235548707963690372

`eq[1, A054505(n+2)]+2`
-/

namespace A072190.P12235548707963690372
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054505 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A072190.P12235548707963690372

/-! ## A072190.P8337659848587298067

`lt[2, A060084(n+1)]+1`
-/

namespace A072190.P8337659848587298067
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060084 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A072190.P8337659848587298067

/-! ## A072190.P10782161827676691187

`lt[A122028(n+1), 3]+1`
-/

namespace A072190.P10782161827676691187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122028 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A072190.P10782161827676691187

/-! ## A072190.P12315974698042289773

`eq[2, A122028(n)/A001222(a(n-1))!]` with `a(0)=1`
-/

namespace A072190.P12315974698042289773
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f2 =>
  (A122028 n : ℚ) / (Nat.factorial (A001222 (SequenceMachineLib.roundAway (f2 (n - 1))).toNat).toNat : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n

end

end A072190.P12315974698042289773

/-! ## A072190.P7506153490115274457

`lt[A319351(p?[2*n+1])², 10]+2`
-/

namespace A072190.P7506153490115274457
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319351 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)) ^ 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n + 2

end

end A072190.P7506153490115274457

/-! ## A072190.P15554818498695902417

`A000720(A001122(n+1))`
-/

namespace A072190.P15554818498695902417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A001122 (n + 1)).toNat

end

end A072190.P15554818498695902417

/-! ## A072190.P12584320903899366440

`A099802(A051733(n+1))`
-/

namespace A072190.P12584320903899366440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099802 (A051733 (n + 1)).toNat

end

end A072190.P12584320903899366440

/-! ## A072190.P11624241584113164817

`A061009(A217948(n+1))`
-/

namespace A072190.P11624241584113164817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061009 (A217948 (n + 1)).toNat

end

end A072190.P11624241584113164817

/-! ## A072190.P16731558878547761151

`eq[2, A103309(A008578(n+1))]`
-/

namespace A072190.P16731558878547761151
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103309 (A008578 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A072190.P16731558878547761151

/-! ## A072190.P16010241188913666454

`eq[2, A046145(A000040(n+1))]+1`
-/

namespace A072190.P16010241188913666454
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046145 (A000040 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A072190.P16010241188913666454

/-!
# A072191: a(n) = a(n-1)^2 + 2.

The programs for A072191, the canonical program `A072191.P16816023296553632793` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072191 has offset 0).

The definition of A072191 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)²+2` (program `A072191.P16816023296553632793`, by `A072191.P16816023296553632793.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A072191.P17980937136084988822

`2+a(n-1)²` with `a(0)=0`
-/

namespace A072191.P17980937136084988822
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  2 + a (n - 1) ^ 2

end

end A072191.P17980937136084988822

namespace A072191

/-- `2+a(n-1)²` -/
def P17980937136084988822.Spec : Prop :=
  ∀ n, (P17980937136084988822.a n : ℤ) = A072191 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17980937136084988822.correct : P17980937136084988822.Spec := by
  intro n
  simp only [A072191, Nat.add_sub_cancel, A072191.P17980937136084988822.a, A072191.P16816023296553632793.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A072191

/-! ## A072191.P16816023296553632793

`a(n-1)²+2` with `a(0)=0`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A072191

/-- `a(n-1)²+2` -/
def P16816023296553632793.Spec : Prop :=
  ∀ n, (P16816023296553632793.a n : ℤ) = A072191 n

theorem P16816023296553632793.correct : P16816023296553632793.Spec := by
  intro n
  simp only [A072191]

end A072191

/-! ## A072191.P16363780309655893855

`record[2+T(n-1,k)²]` with `a(0)=0`
-/

namespace A072191.P16363780309655893855
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  2 + SequenceMachineLib.triUp f1 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072191.P16363780309655893855

namespace A072191

/-- `record[2+T(n-1,k)²]` -/
def P16363780309655893855.Spec : Prop :=
  ∀ n, (P16363780309655893855.a n : ℤ) = A072191 n

end A072191

/-! ## A072191.P6825059338590133036

`record[2+T(n-1,k-1)²]` with `a(0)=0`
-/

namespace A072191.P6825059338590133036
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  2 + SequenceMachineLib.triUpLeft f1 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072191.P6825059338590133036

namespace A072191

/-- `record[2+T(n-1,k-1)²]` -/
def P6825059338590133036.Spec : Prop :=
  ∀ n, (P6825059338590133036.a n : ℤ) = A072191 n

end A072191

/-! ## A072191.P195888783485812289

`record[xor(2, T(n-1,k)²)]` with `a(0)=0`
-/

namespace A072191.P195888783485812289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  Nat.xor 2 (SequenceMachineLib.triUp f1 n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072191.P195888783485812289

namespace A072191

/-- `record[xor(2, T(n-1,k)²)]` -/
def P195888783485812289.Spec : Prop :=
  ∀ n, (P195888783485812289.a n : ℤ) = A072191 n

end A072191

/-!
# A072192: Indices of Sophie Germain primes: p and 2p+1 are primes.

The programs for A072192, the canonical program `A072192.P10191982082423407970` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072192 has offset 1).

The definition of A072192 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A005384, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A072192.P10191982082423407970

`A000720(A005384(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A072192

/-- `A000720(A005384(n+1))` -/
def P10191982082423407970.Spec : Prop :=
  ∀ n, P10191982082423407970.a n = A072192 (n + 1)

theorem P10191982082423407970.correct : P10191982082423407970.Spec := by
  intro n
  simp only [A072192, Nat.add_sub_cancel]

end A072192

/-! ## A072192.P2905609114819872379

`lt[0, A058888(n+1)]+1`
-/

namespace A072192.P2905609114819872379
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058888 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A072192.P2905609114819872379

namespace A072192

/-- `lt[0, A058888(n+1)]+1` -/
def P2905609114819872379.Spec : Prop :=
  ∀ n, (P2905609114819872379.a n : ℤ) = A072192 (n + 1)

end A072192

/-! ## A072192.P11009691148277947249

`eq[1, A059787(n+1)]+1`
-/

namespace A072192.P11009691148277947249
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059787 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A072192.P11009691148277947249

namespace A072192

/-- `eq[1, A059787(n+1)]+1` -/
def P11009691148277947249.Spec : Prop :=
  ∀ n, (P11009691148277947249.a n : ℤ) = A072192 (n + 1)

end A072192

/-! ## A072192.P13846618352614645125

`eq[1, A079295(n+1)]+1`
-/

namespace A072192.P13846618352614645125
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079295 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A072192.P13846618352614645125

namespace A072192

/-- `eq[1, A079295(n+1)]+1` -/
def P13846618352614645125.Spec : Prop :=
  ∀ n, (P13846618352614645125.a n : ℤ) = A072192 (n + 1)

end A072192

/-! ## A072192.P3777395102707293419

`eq[1, A117673(n+1)]+1`
-/

namespace A072192.P3777395102707293419
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117673 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A072192.P3777395102707293419

namespace A072192

/-- `eq[1, A117673(n+1)]+1` -/
def P3777395102707293419.Spec : Prop :=
  ∀ n, (P3777395102707293419.a n : ℤ) = A072192 (n + 1)

end A072192

/-! ## A072192.P3261048915144656443

`eq[2, A072056(n+1)]+1`
-/

namespace A072192.P3261048915144656443
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072056 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A072192.P3261048915144656443

namespace A072192

/-- `eq[2, A072056(n+1)]+1` -/
def P3261048915144656443.Spec : Prop :=
  ∀ n, (P3261048915144656443.a n : ℤ) = A072192 (n + 1)

end A072192

/-! ## A072192.P6448061822524083061

`lt[1, A181697(n+1)]+1`
-/

namespace A072192.P6448061822524083061
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181697 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A072192.P6448061822524083061

namespace A072192

/-- `lt[1, A181697(n+1)]+1` -/
def P6448061822524083061.Spec : Prop :=
  ∀ n, (P6448061822524083061.a n : ℤ) = A072192 (n + 1)

end A072192

/-! ## A072192.P18130747896186943127

`eq[2, A248596(n+1)]+1`
-/

namespace A072192.P18130747896186943127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248596 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A072192.P18130747896186943127

namespace A072192

/-- `eq[2, A248596(n+1)]+1` -/
def P18130747896186943127.Spec : Prop :=
  ∀ n, (P18130747896186943127.a n : ℤ) = A072192 (n + 1)

end A072192

/-! ## A072192.P15559087047844524175

`lt[A023595(n+1), 2]+1`
-/

namespace A072192.P15559087047844524175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023595 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A072192.P15559087047844524175

namespace A072192

/-- `lt[A023595(n+1), 2]+1` -/
def P15559087047844524175.Spec : Prop :=
  ∀ n, (P15559087047844524175.a n : ℤ) = A072192 (n + 1)

end A072192

/-! ## A072192.P3003930130216927182

`lt[A219433(n+1), 3]+1`
-/

namespace A072192.P3003930130216927182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219433 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A072192.P3003930130216927182

namespace A072192

/-- `lt[A219433(n+1), 3]+1` -/
def P3003930130216927182.Spec : Prop :=
  ∀ n, (P3003930130216927182.a n : ℤ) = A072192 (n + 1)

end A072192

/-! ## A072192.P4496598073642949802

`filter[A133677(n+1), A079295(#)]`
-/

namespace A072192.P4496598073642949802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133677 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079295 (f1 j).toNat = 1) n)

end

end A072192.P4496598073642949802

namespace A072192

/-- `filter[A133677(n+1), A079295(#)]` -/
def P4496598073642949802.Spec : Prop :=
  ∀ n, P4496598073642949802.a n = A072192 (n + 1)

end A072192

/-! ## A072192.P7978200398455385007

`filter[A192188(n+1), A079295(#)]`
-/

namespace A072192.P7978200398455385007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192188 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079295 (f1 j).toNat = 1) n)

end

end A072192.P7978200398455385007

namespace A072192

/-- `filter[A192188(n+1), A079295(#)]` -/
def P7978200398455385007.Spec : Prop :=
  ∀ n, P7978200398455385007.a n = A072192 (n + 1)

end A072192

/-! ## A072192.P5811776072819390381

`filter[A305901(n+1), A079295(#)]`
-/

namespace A072192.P5811776072819390381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305901 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079295 (f1 j).toNat = 1) n)

end

end A072192.P5811776072819390381

namespace A072192

/-- `filter[A305901(n+1), A079295(#)]` -/
def P5811776072819390381.Spec : Prop :=
  ∀ n, P5811776072819390381.a n = A072192 (n + 1)

end A072192

/-! ## A072192.P9109992436309874757

`filter[A305902(n+1), A079295(#)]`
-/

namespace A072192.P9109992436309874757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305902 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079295 (f1 j).toNat = 1) n)

end

end A072192.P9109992436309874757

namespace A072192

/-- `filter[A305902(n+1), A079295(#)]` -/
def P9109992436309874757.Spec : Prop :=
  ∀ n, P9109992436309874757.a n = A072192 (n + 1)

end A072192

/-! ## A072192.P6159190535261443787

`filter[A138153(n+1), A079295(#)]`
-/

namespace A072192.P6159190535261443787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138153 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079295 (f1 j).toNat = 1) n)

end

end A072192.P6159190535261443787

namespace A072192

/-- `filter[A138153(n+1), A079295(#)]` -/
def P6159190535261443787.Spec : Prop :=
  ∀ n, P6159190535261443787.a n = A072192 (n + 1)

end A072192

/-! ## A072192.P17917317186006445301

`filter[A038459(n+1), A079295(#)]`
-/

namespace A072192.P17917317186006445301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079295 (f1 j).toNat = 1) n)

end

end A072192.P17917317186006445301

namespace A072192

/-- `filter[A038459(n+1), A079295(#)]` -/
def P17917317186006445301.Spec : Prop :=
  ∀ n, P17917317186006445301.a n = A072192 (n + 1)

end A072192

/-! ## A072192.P14672046723978357294

`A087794(A174838(n+1))`
-/

namespace A072192.P14672046723978357294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087794 (A174838 (n + 1)).toNat

end

end A072192.P14672046723978357294

namespace A072192

/-- `A087794(A174838(n+1))` -/
def P14672046723978357294.Spec : Prop :=
  ∀ n, P14672046723978357294.a n = A072192 (n + 1)

end A072192

/-! ## A072192.P1263102376462437502

`A219109(A176045(n+1))`
-/

namespace A072192.P1263102376462437502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219109 (A176045 (n + 1)).toNat

end

end A072192.P1263102376462437502

namespace A072192

/-- `A219109(A176045(n+1))` -/
def P1263102376462437502.Spec : Prop :=
  ∀ n, P1263102376462437502.a n = A072192 (n + 1)

end A072192

/-! ## A072192.P1359379665888257486

`A347494(A077065(n+1)/2)`
-/

namespace A072192.P1359379665888257486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347494 (SequenceMachineLib.roundAway ((A077065 (n + 1) : ℚ) / 2)).toNat

end

end A072192.P1359379665888257486

namespace A072192

/-- `A347494(A077065(n+1)/2)` -/
def P1359379665888257486.Spec : Prop :=
  ∀ n, P1359379665888257486.a n = A072192 (n + 1)

end A072192

/-!
# A072193: Irregular triangle read by rows of continued fraction expansions of the rational numbers 1/2, 1/3, 2/3, 1/4, 2/4, 3/4, 1/5, 2/5, ... A002260(k) / A003057(k+1).

The programs for A072193, there is no canonical definition to state claims against.
-/

/-! ## A072193.P7966079522434778754

`A177025(2*n+7)+A035186(A220123(n))`
-/

namespace A072193.P7966079522434778754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177025 (2 * n + 7) + A035186 (A220123 n).toNat

end

end A072193.P7966079522434778754

/-! ## A072193.P2415265198703069076

`A260390(A136753(n+1))+A109004(n+2)`
-/

namespace A072193.P2415265198703069076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260390 (A136753 (n + 1)).toNat + A109004 (n + 2)

end

end A072193.P2415265198703069076

/-! ## A072193.P11137761781783501508

`A380560(n+4)+A112606(A145547(n+1))`
-/

namespace A072193.P11137761781783501508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380560 (n + 4) + A112606 (A145547 (n + 1)).toNat

end

end A072193.P11137761781783501508

/-! ## A072193.P429271472516324138

`A306680(n+1)+A090174(A098122(2*n+1))`
-/

namespace A072193.P429271472516324138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306680 (n + 1) + A090174 (A098122 (2 * n + 1)).toNat

end

end A072193.P429271472516324138

/-!
# A072194: Replace all prime factors p of n with n-p.

The programs for A072194, there is no canonical definition to state claims against.
-/

/-! ## A072194.P17793631031510074004

`∏{e}[A259939(n), n-#]`
-/

namespace A072194.P17793631031510074004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259939 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, ((n : ℤ) - (Nat.factorization (f1 n).natAbs p : ℤ))

end

end A072194.P17793631031510074004

/-! ## A072194.P4959820116394820715

`∏{e}[A037019(n+1), n-#]`
-/

namespace A072194.P4959820116394820715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037019 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, ((n : ℤ) - (Nat.factorization (f1 n).natAbs p : ℤ))

end

end A072194.P4959820116394820715

/-! ## A072194.P4547722802889483241

`∏{e}[A318843(n+1), n-#]`
-/

namespace A072194.P4547722802889483241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318843 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, ((n : ℤ) - (Nat.factorization (f1 n).natAbs p : ℤ))

end

end A072194.P4547722802889483241

/-! ## A072194.P16353152858494154569

`∏{e}[A348199(n+1), n-#]`
-/

namespace A072194.P16353152858494154569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348199 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, ((n : ℤ) - (Nat.factorization (f1 n).natAbs p : ℤ))

end

end A072194.P16353152858494154569

/-! ## A072194.P17449981956634627119

`∏{e}[A018782(n+1), n-#]`
-/

namespace A072194.P17449981956634627119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, ((n : ℤ) - (Nat.factorization (f1 n).natAbs p : ℤ))

end

end A072194.P17449981956634627119

/-!
# A072195: Replace all prime factors p of n with n/p.

The programs for A072195, the canonical program `A072195.P5071985017407282734` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072195 has offset 1).

The definition of A072195 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A072195.P5071985017407282734

`(n+1)^(A001222(n+1)-1)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A072195

/-- `(n+1)^(A001222(n+1)-1)` -/
def P5071985017407282734.Spec : Prop :=
  ∀ n, P5071985017407282734.a n = (A072195 (n + 1) : ℚ)

end A072195

/-! ## A072195.P2133003289320291959

`(1+n)^(∑{e}[1+n, #]-1)`
-/

namespace A072195.P2133003289320291959
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) ^ (((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) - 1 : ℤ)

end

end A072195.P2133003289320291959

namespace A072195

/-- `(1+n)^(∑{e}[1+n, #]-1)` -/
def P2133003289320291959.Spec : Prop :=
  ∀ n, P2133003289320291959.a n = (A072195 (n + 1) : ℚ)

end A072195

/-! ## A072195.P9490956318574244556

`(n+1)^∑{e}[n+1, #]/(n+1)`
-/

namespace A072195.P9490956318574244556
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℚ) / (n + 1 : ℚ)

end

end A072195.P9490956318574244556

namespace A072195

/-- `(n+1)^∑{e}[n+1, #]/(n+1)` -/
def P9490956318574244556.Spec : Prop :=
  ∀ n, P9490956318574244556.a n = (A072195 (n + 1) : ℚ)

end A072195

/-! ## A072195.P1748102026355624269

`∏{e}[n+1, (n+1)^#]/(n+1)`
-/

namespace A072195.P1748102026355624269
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), (n + 1) ^ Nat.factorization (f1 n) p : ℕ) : ℚ) / (n + 1 : ℚ)

end

end A072195.P1748102026355624269

namespace A072195

/-- `∏{e}[n+1, (n+1)^#]/(n+1)` -/
def P1748102026355624269.Spec : Prop :=
  ∀ n, P1748102026355624269.a n = (A072195 (n + 1) : ℚ)

end A072195

/-! ## A072195.P8365631274547577190

`(n+1)^(val(∏{e}[n+1, 2^#], 2)-1)`
-/

namespace A072195.P8365631274547577190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ ((SequenceMachineLib.valuation (∏ p ∈ Nat.primeFactors (f1 n), 2 ^ Nat.factorization (f1 n) p) 2 : ℤ) - 1 : ℤ)

end

end A072195.P8365631274547577190

namespace A072195

/-- `(n+1)^(val(∏{e}[n+1, 2^#], 2)-1)` -/
def P8365631274547577190.Spec : Prop :=
  ∀ n, P8365631274547577190.a n = (A072195 (n + 1) : ℚ)

end A072195

/-! ## A072195.P636691291098282271

`A176029(n+1)/(n+1)`
-/

namespace A072195.P636691291098282271
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A176029 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A072195.P636691291098282271

namespace A072195

/-- `A176029(n+1)/(n+1)` -/
def P636691291098282271.Spec : Prop :=
  ∀ n, P636691291098282271.a n = (A072195 (n + 1) : ℚ)

end A072195

/-! ## A072195.P121489264814185308

`(n+1)^A252736(n+1)`
-/

namespace A072195.P121489264814185308
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A252736 (n + 1) : ℤ)

end

end A072195.P121489264814185308

namespace A072195

/-- `(n+1)^A252736(n+1)` -/
def P121489264814185308.Spec : Prop :=
  ∀ n, P121489264814185308.a n = (A072195 (n + 1) : ℚ)

end A072195

/-! ## A072195.P8260311419246487093

`(n+1)^(Δ[A022559(n)]-1)`
-/

namespace A072195.P8260311419246487093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (f1 (n + 1) - f1 n - 1 : ℤ)

end

end A072195.P8260311419246487093

namespace A072195

/-- `(n+1)^(Δ[A022559(n)]-1)` -/
def P8260311419246487093.Spec : Prop :=
  ∀ n, P8260311419246487093.a n = (A072195 (n + 1) : ℚ)

end A072195

/-! ## A072195.P16813077949828659399

`(n+1)^(A086436(n+1)-1)`
-/

namespace A072195.P16813077949828659399
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A086436 (n + 1) - 1 : ℤ)

end

end A072195.P16813077949828659399

namespace A072195

/-- `(n+1)^(A086436(n+1)-1)` -/
def P16813077949828659399.Spec : Prop :=
  ∀ n, P16813077949828659399.a n = (A072195 (n + 1) : ℚ)

end A072195

/-! ## A072195.P17595413591731634451

`(n+1)^(A073093(n+1)-2)`
-/

namespace A072195.P17595413591731634451
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A073093 (n + 1) - 2 : ℤ)

end

end A072195.P17595413591731634451

namespace A072195

/-- `(n+1)^(A073093(n+1)-2)` -/
def P17595413591731634451.Spec : Prop :=
  ∀ n, P17595413591731634451.a n = (A072195 (n + 1) : ℚ)

end A072195

/-! ## A072195.P4738875048012759907

`(n+1)^(n-A069345(n+1))`
-/

namespace A072195.P4738875048012759907
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ ((n : ℤ) - A069345 (n + 1) : ℤ)

end

end A072195.P4738875048012759907

namespace A072195

/-- `(n+1)^(n-A069345(n+1))` -/
def P4738875048012759907.Spec : Prop :=
  ∀ n, P4738875048012759907.a n = (A072195 (n + 1) : ℚ)

end A072195

/-! ## A072195.P16493584589154719875

`(n+1)^(val(A165825(n+1), 4)-1)`
-/

namespace A072195.P16493584589154719875
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ ((SequenceMachineLib.valuation (A165825 (n + 1)).toNat 4 : ℤ) - 1 : ℤ)

end

end A072195.P16493584589154719875

namespace A072195

/-- `(n+1)^(val(A165825(n+1), 4)-1)` -/
def P16493584589154719875.Spec : Prop :=
  ∀ n, P16493584589154719875.a n = (A072195 (n + 1) : ℚ)

end A072195

/-! ## A072195.P6593488777566244159

`(n+1)^(A222312(n+1)-(n+1))`
-/

namespace A072195.P6593488777566244159
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A222312 (n + 1) - (n + 1 : ℤ) : ℤ)

end

end A072195.P6593488777566244159

namespace A072195

/-- `(n+1)^(A222312(n+1)-(n+1))` -/
def P6593488777566244159.Spec : Prop :=
  ∀ n, P6593488777566244159.a n = (A072195 (n + 1) : ℚ)

end A072195

/-! ## A072195.P5947067591777708758

`(n+1)^(n-1-A075795(n+1))`
-/

namespace A072195.P5947067591777708758
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ ((n : ℤ) - 1 - A075795 (n + 1) : ℤ)

end

end A072195.P5947067591777708758

namespace A072195

/-- `(n+1)^(n-1-A075795(n+1))` -/
def P5947067591777708758.Spec : Prop :=
  ∀ n, P5947067591777708758.a n = (A072195 (n + 1) : ℚ)

end A072195

/-! ## A072195.P16722881310035162710

`(n+1)^(A387470(n+1)/(n+1))`
-/

namespace A072195.P16722881310035162710
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) ^ ((A387470 (n + 1) : ℚ) / (n + 1 : ℚ) : ℝ)

end

end A072195.P16722881310035162710

namespace A072195

/-- `(n+1)^(A387470(n+1)/(n+1))` -/
def P16722881310035162710.Spec : Prop :=
  ∀ n, P16722881310035162710.a n = (A072195 (n + 1) : ℝ)

end A072195

/-! ## A072195.P15977663640458360225

`(n+1)^A001222(C(n+1, n))/(n+1)`
-/

namespace A072195.P15977663640458360225
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A001222 (Nat.choose (n + 1) n) : ℤ) / (n + 1 : ℚ)

end

end A072195.P15977663640458360225

namespace A072195

/-- `(n+1)^A001222(C(n+1, n))/(n+1)` -/
def P15977663640458360225.Spec : Prop :=
  ∀ n, P15977663640458360225.a n = (A072195 (n + 1) : ℚ)

end A072195

/-! ## A072195.P3984939408829578944

`A304404(n+1)*A363919(n+1)`
-/

namespace A072195.P3984939408829578944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304404 (n + 1) * A363919 (n + 1)

end

end A072195.P3984939408829578944

namespace A072195

/-- `A304404(n+1)*A363919(n+1)` -/
def P3984939408829578944.Spec : Prop :=
  ∀ n, P3984939408829578944.a n = A072195 (n + 1)

end A072195

/-! ## A072195.P12606532413740528934

`A363923(n+1)/A003557(n+1)`
-/

namespace A072195.P12606532413740528934
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A363923 (n + 1) : ℚ) / (A003557 (n + 1) : ℚ)

end

end A072195.P12606532413740528934

namespace A072195

/-- `A363923(n+1)/A003557(n+1)` -/
def P12606532413740528934.Spec : Prop :=
  ∀ n, P12606532413740528934.a n = (A072195 (n + 1) : ℚ)

end A072195

/-! ## A072195.P2354523452691671100

`(n+1)^A001222(A032742(n+1))`
-/

namespace A072195.P2354523452691671100
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A001222 (A032742 (n + 1)).toNat : ℤ)

end

end A072195.P2354523452691671100

namespace A072195

/-- `(n+1)^A001222(A032742(n+1))` -/
def P2354523452691671100.Spec : Prop :=
  ∀ n, P2354523452691671100.a n = (A072195 (n + 1) : ℚ)

end A072195

/-!
# A072196: Multiples of 3 which on one operation of the Collatz function T (N -> 3N+1/2^r) yield the number 5.

The programs for A072196, the canonical program `A072196.P16893771847394059206` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072196 has offset 1).

The definition of A072196 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A072196.P13459477760193514820

`ogf((3+18x)/(1-65x+64x^2))`
-/

namespace A072196.P13459477760193514820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 18] [1, -65, 64] n

end

end A072196.P13459477760193514820

namespace A072196

/-- `ogf((3+18x)/(1-65x+64x^2))` -/
def P13459477760193514820.Spec : Prop :=
  ∀ n, P13459477760193514820.a n = A072196 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13459477760193514820.correct : P13459477760193514820.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A072196, Nat.add_sub_cancel, A072196.P13459477760193514820.a, A072196.P16893771847394059206.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A072196

/-! ## A072196.P16893771847394059206

`65*a(n-1)-64*a(n-2)` with `a(0)=3, a(1)=213`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A072196

/-- `65*a(n-1)-64*a(n-2)` -/
def P16893771847394059206.Spec : Prop :=
  ∀ n, P16893771847394059206.a n = A072196 (n + 1)

theorem P16893771847394059206.correct : P16893771847394059206.Spec := by
  intro n
  simp only [A072196, Nat.add_sub_cancel]

end A072196

/-! ## A072196.P11422019834980398207

`(10*64^n-1)/3`
-/

namespace A072196.P11422019834980398207
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 * 64 ^ n : ℤ) - 1 : ℚ) / 3

end

end A072196.P11422019834980398207

namespace A072196

/-- `(10*64^n-1)/3` -/
def P11422019834980398207.Spec : Prop :=
  ∀ n, P11422019834980398207.a n = (A072196 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P11422019834980398207.correct : P11422019834980398207.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A072196, Nat.add_sub_cancel, A072196.P11422019834980398207.a, A072196.P16893771847394059206.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A072196, Nat.add_sub_cancel, A072196.P11422019834980398207.a, A072196.P16893771847394059206.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A072196

/-! ## A072196.P9425906068816795636

`21+64*a(n-1)` with `a(0)=3`
-/

namespace A072196.P9425906068816795636
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  21 + 64 * a (n - 1)

end

end A072196.P9425906068816795636

namespace A072196

/-- `21+64*a(n-1)` -/
def P9425906068816795636.Spec : Prop :=
  ∀ n, (P9425906068816795636.a n : ℤ) = A072196 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9425906068816795636.correct : P9425906068816795636.Spec := by
  sequence_tactic Tactics.keepers_merged [A072196] [A072196.P9425906068816795636.a, A072196.P16893771847394059206.a] []

end A072196

/-! ## A072196.P11937846051534369255

`record[xor(-3, 8*a(n-1))]` with `a(0)=3`
-/

namespace A072196.P11937846051534369255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  Int.xor (-3) (8 * f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072196.P11937846051534369255

namespace A072196

/-- `record[xor(-3, 8*a(n-1))]` -/
def P11937846051534369255.Spec : Prop :=
  ∀ n, P11937846051534369255.a n = A072196 (n + 1)

end A072196

/-! ## A072196.P2321030840093655968

`A072197(3*n)`
-/

namespace A072196.P2321030840093655968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072197 (3 * n)

end

end A072196.P2321030840093655968

namespace A072196

/-- `A072197(3*n)` -/
def P2321030840093655968.Spec : Prop :=
  ∀ n, P2321030840093655968.a n = A072196 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2321030840093655968.correct : P2321030840093655968.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A072196] [A072196.P2321030840093655968.a, A072196.P16893771847394059206.a] [A072197, A072197.P15341297638914803562.a]

end A072196

/-! ## A072196.P14151065978296509456

`A159290(6*n)`
-/

namespace A072196.P14151065978296509456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159290 (6 * n)

end

end A072196.P14151065978296509456

namespace A072196

/-- `A159290(6*n)` -/
def P14151065978296509456.Spec : Prop :=
  ∀ n, P14151065978296509456.a n = A072196 (n + 1)

end A072196

/-! ## A072196.P9730290277095136052

`A321421(3*n)+2`
-/

namespace A072196.P9730290277095136052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321421 (3 * n) + 2

end

end A072196.P9730290277095136052

namespace A072196

/-- `A321421(3*n)+2` -/
def P9730290277095136052.Spec : Prop :=
  ∀ n, P9730290277095136052.a n = A072196 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9730290277095136052.correct : P9730290277095136052.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A072196] [A072196.P9730290277095136052.a, A072196.P16893771847394059206.a] [A321421, A321421.P8386024441041371331.a]

end A072196

/-! ## A072196.P895707558269477189

`A283323(6*n+1)`
-/

namespace A072196.P895707558269477189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283323 (6 * n + 1)

end

end A072196.P895707558269477189

namespace A072196

/-- `A283323(6*n+1)` -/
def P895707558269477189.Spec : Prop :=
  ∀ n, P895707558269477189.a n = A072196 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P895707558269477189.correct : P895707558269477189.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A072196] [A072196.P895707558269477189.a, A072196.P16893771847394059206.a] [A283323, A283323.P13096286243482224154.a]

end A072196

/-! ## A072196.P7855939441516486382

`A048573(A016921(n))`
-/

namespace A072196.P7855939441516486382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048573 (A016921 n).toNat

end

end A072196.P7855939441516486382

namespace A072196

/-- `A048573(A016921(n))` -/
def P7855939441516486382.Spec : Prop :=
  ∀ n, P7855939441516486382.a n = A072196 (n + 1)

end A072196

/-!
# A072197: a(n) = 4*a(n-1) + 1 with a(0) = 3.

The programs for A072197, the canonical program `A072197.P15341297638914803562` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A072197 has offset 0).

The definition of A072197 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)+1` (program `A072197.P15341297638914803562`, by `A072197.P15341297638914803562.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A072197.P13616012461184513992

`ogf((3-2x)/(1-5x+4x^2))`
-/

namespace A072197.P13616012461184513992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -2] [1, -5, 4] n

end

end A072197.P13616012461184513992

namespace A072197

/-- `ogf((3-2x)/(1-5x+4x^2))` -/
def P13616012461184513992.Spec : Prop :=
  ∀ n, P13616012461184513992.a n = A072197 n

/-- Found by the tactic `generating_function`. -/
theorem P13616012461184513992.correct : P13616012461184513992.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A072197, Nat.add_sub_cancel, A072197.P13616012461184513992.a, A072197.P15341297638914803562.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A072197

/-! ## A072197.P15341297638914803562

`4*a(n-1)+1` with `a(0)=3`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A072197

/-- `4*a(n-1)+1` -/
def P15341297638914803562.Spec : Prop :=
  ∀ n, (P15341297638914803562.a n : ℤ) = A072197 n

theorem P15341297638914803562.correct : P15341297638914803562.Spec := by
  intro n
  simp only [A072197]

end A072197

/-! ## A072197.P13203508718922844627

`2^(2*(n+1))-(2^(2*n+1)+1)/3`
-/

namespace A072197.P13203508718922844627
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ (2 * (n + 1)) : ℚ) - (2 ^ (2 * n + 1) + 1 : ℚ) / 3

end

end A072197.P13203508718922844627

namespace A072197

/-- `2^(2*(n+1))-(2^(2*n+1)+1)/3` -/
def P13203508718922844627.Spec : Prop :=
  ∀ n, P13203508718922844627.a n = (A072197 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P13203508718922844627.correct : P13203508718922844627.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A072197, Nat.add_sub_cancel, A072197.P13203508718922844627.a, A072197.P15341297638914803562.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A072197, Nat.add_sub_cancel, A072197.P13203508718922844627.a, A072197.P15341297638914803562.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A072197

/-! ## A072197.P5226226860068973869

`record[1+4*T(n-1,k)]` with `a(0)=3`
-/

namespace A072197.P5226226860068973869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  1 + 4 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072197.P5226226860068973869

namespace A072197

/-- `record[1+4*T(n-1,k)]` -/
def P5226226860068973869.Spec : Prop :=
  ∀ n, (P5226226860068973869.a n : ℤ) = A072197 n

end A072197

/-! ## A072197.P8399734468742880110

`record[1+4*T(n-1,k-1)]` with `a(0)=3`
-/

namespace A072197.P8399734468742880110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  1 + 4 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072197.P8399734468742880110

namespace A072197

/-- `record[1+4*T(n-1,k-1)]` -/
def P8399734468742880110.Spec : Prop :=
  ∀ n, (P8399734468742880110.a n : ℤ) = A072197 n

end A072197

/-! ## A072197.P7193053741859457296

`1+lcm(4, a(n-1))` with `a(0)=3`
-/

namespace A072197.P7193053741859457296
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  1 + Nat.lcm 4 (a (n - 1))

end

end A072197.P7193053741859457296

namespace A072197

/-- `1+lcm(4, a(n-1))` -/
def P7193053741859457296.Spec : Prop :=
  ∀ n, (P7193053741859457296.a n : ℤ) = A072197 n

end A072197

/-! ## A072197.P16231212862775896154

`or(1, 4*a(n-1))` with `a(0)=3`
-/

namespace A072197.P16231212862775896154
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  Nat.lor 1 (4 * a (n - 1))

end

end A072197.P16231212862775896154

namespace A072197

/-- `or(1, 4*a(n-1))` -/
def P16231212862775896154.Spec : Prop :=
  ∀ n, (P16231212862775896154.a n : ℤ) = A072197 n

end A072197

/-! ## A072197.P4756534255064002207

`xor(1, 4*a(n-1))` with `a(0)=3`
-/

namespace A072197.P4756534255064002207
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  Nat.xor 1 (4 * a (n - 1))

end

end A072197.P4756534255064002207

namespace A072197

/-- `xor(1, 4*a(n-1))` -/
def P4756534255064002207.Spec : Prop :=
  ∀ n, (P4756534255064002207.a n : ℤ) = A072197 n

end A072197

/-! ## A072197.P2683763781258405533

`∑[4*a(n-1)]` with `a(0)=3, a(1)=10`
-/

namespace A072197.P2683763781258405533
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 10] fun n f1 =>
  4 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A072197.P2683763781258405533

namespace A072197

/-- `∑[4*a(n-1)]` -/
def P2683763781258405533.Spec : Prop :=
  ∀ n, (P2683763781258405533.a n : ℤ) = A072197 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2683763781258405533.correct : P2683763781258405533.Spec := by
  sequence_tactic Tactics.keepers_merged [A072197] [A072197.P2683763781258405533.f1, A072197.P2683763781258405533.a, A072197.P15341297638914803562.a] []

end A072197

/-! ## A072197.P17566366054563395822

`or(2*4^n, ∑[4^n])`
-/

namespace A072197.P17566366054563395822
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (2 * 4 ^ n) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A072197.P17566366054563395822

namespace A072197

/-- `or(2*4^n, ∑[4^n])` -/
def P17566366054563395822.Spec : Prop :=
  ∀ n, (P17566366054563395822.a n : ℤ) = A072197 n

end A072197

/-! ## A072197.P12126967387323723888

`xor(2*4^n, ∑[4^n])`
-/

namespace A072197.P12126967387323723888
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * 4 ^ n) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A072197.P12126967387323723888

namespace A072197

/-- `xor(2*4^n, ∑[4^n])` -/
def P12126967387323723888.Spec : Prop :=
  ∀ n, (P12126967387323723888.a n : ℤ) = A072197 n

end A072197

/-! ## A072197.P7157006320363024

`5-4*(1-a(n-1))` with `a(0)=3`
-/

namespace A072197.P7157006320363024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  5 - 4 * (1 - a (n - 1))

end

end A072197.P7157006320363024

namespace A072197

/-- `5-4*(1-a(n-1))` -/
def P7157006320363024.Spec : Prop :=
  ∀ n, P7157006320363024.a n = A072197 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7157006320363024.correct : P7157006320363024.Spec := by
  sequence_tactic Tactics.keepers_merged [A072197] [A072197.P7157006320363024.a, A072197.P15341297638914803562.a] []

end A072197

/-! ## A072197.P5109139063802609178

`a(n-1)/(1/2)²+1` with `a(0)=3`
-/

namespace A072197.P5109139063802609178
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) / ((1 : ℚ) / 2) ^ 2 + 1

end

end A072197.P5109139063802609178

namespace A072197

/-- `a(n-1)/(1/2)²+1` -/
def P5109139063802609178.Spec : Prop :=
  ∀ n, P5109139063802609178.a n = (A072197 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P5109139063802609178.correct : P5109139063802609178.Spec := by
  sequence_tactic Tactics.offset_window_closers [A072197] [A072197.P5109139063802609178.a, A072197.P15341297638914803562.a] []

end A072197

/-! ## A072197.P708800664088649991

`1-a(n-1)/(3/4-1)` with `a(0)=3`
-/

namespace A072197.P708800664088649991
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [3] fun n a =>
  1 - a (n - 1) / ((3 : ℚ) / 4 - 1)

end

end A072197.P708800664088649991

namespace A072197

/-- `1-a(n-1)/(3/4-1)` -/
def P708800664088649991.Spec : Prop :=
  ∀ n, P708800664088649991.a n = (A072197 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P708800664088649991.correct : P708800664088649991.Spec := by
  sequence_tactic Tactics.offset_window_closers [A072197] [A072197.P708800664088649991.a, A072197.P15341297638914803562.a] []

end A072197

/-! ## A072197.P12470344360846126353

`Δ[A172447(n)]`
-/

namespace A072197.P12470344360846126353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172447 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A072197.P12470344360846126353

namespace A072197

/-- `Δ[A172447(n)]` -/
def P12470344360846126353.Spec : Prop :=
  ∀ n, P12470344360846126353.a n = A072197 n

end A072197

/-! ## A072197.P5101669958445307384

`A159290(2*n)`
-/

namespace A072197.P5101669958445307384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159290 (2 * n)

end

end A072197.P5101669958445307384

namespace A072197

/-- `A159290(2*n)` -/
def P5101669958445307384.Spec : Prop :=
  ∀ n, P5101669958445307384.a n = A072197 n

end A072197

/-! ## A072197.P15086604406926443025

`A048573(Δ[n²])`
-/

namespace A072197.P15086604406926443025
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048573 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A072197.P15086604406926443025

namespace A072197

/-- `A048573(Δ[n²])` -/
def P15086604406926443025.Spec : Prop :=
  ∀ n, P15086604406926443025.a n = A072197 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15086604406926443025.correct : P15086604406926443025.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A072197] [A072197.P15086604406926443025.f1, A072197.P15086604406926443025.a, A072197.P15341297638914803562.a] [A048573, A048573.P2715505086605759479.a]

end A072197

/-! ## A072197.P8564699945781010981

`A283323(Δ[n²])`
-/

namespace A072197.P8564699945781010981
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283323 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A072197.P8564699945781010981

namespace A072197

/-- `A283323(Δ[n²])` -/
def P8564699945781010981.Spec : Prop :=
  ∀ n, P8564699945781010981.a n = A072197 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8564699945781010981.correct : P8564699945781010981.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A072197] [A072197.P8564699945781010981.f1, A072197.P8564699945781010981.a, A072197.P15341297638914803562.a] [A283323, A283323.P13096286243482224154.a]

end A072197

/-! ## A072197.P8203806757374114868

`record[A096773(n+2)]`
-/

namespace A072197.P8203806757374114868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096773 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072197.P8203806757374114868

namespace A072197

/-- `record[A096773(n+2)]` -/
def P8203806757374114868.Spec : Prop :=
  ∀ n, P8203806757374114868.a n = A072197 n

end A072197

/-! ## A072197.P10079740309937727272

`A081254(2*(n+1))`
-/

namespace A072197.P10079740309937727272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081254 (2 * (n + 1))

end

end A072197.P10079740309937727272

namespace A072197

/-- `A081254(2*(n+1))` -/
def P10079740309937727272.Spec : Prop :=
  ∀ n, P10079740309937727272.a n = A072197 n

end A072197

/-!
# A072198: E12 range of preferred resistor values in electronic engineering.

The programs for A072198, there is no canonical definition to state claims against.
-/

/-! ## A072198.P10765120071830873426

`A072554(Δ[n²])`
-/

namespace A072198.P10765120071830873426
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072554 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A072198.P10765120071830873426

/-! ## A072198.P2091709333531297098

`record[(-1)^n*A072554(n+1)]`
-/

namespace A072198.P2091709333531297098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A072554 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072198.P2091709333531297098

/-! ## A072198.P12317710212538982740

`record[A072554((n+1)/2^val(n+1, 2))]`
-/

namespace A072198.P12317710212538982740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072554 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072198.P12317710212538982740

/-! ## A072198.P11060794686405228079

`record[A072554(A099375(n))]`
-/

namespace A072198.P11060794686405228079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072554 (A099375 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A072198.P11060794686405228079

/-!
# A072199: a(n)-th factorial is the smallest factorial containing exactly n 5's, or 0 if no such number exists.

The programs for A072199, there is no canonical definition to state claims against.
-/

/-! ## A072199.P10746571000796001864

`fo[A079690(n)-1]`
-/

namespace A072199.P10746571000796001864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079690 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A072199.P10746571000796001864

