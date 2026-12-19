import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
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
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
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
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C001
import Seq.B007.C000
import Seq.B008.C000
import Seq.B009.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A238300: Fourth convolution of A107841.

The programs for A238300, there is no canonical definition to state claims against.
-/

/-! ## A238300.P3230456381817761213

`A004524(Δ[A091167(n+1)]-n)`
-/

namespace A238300.P3230456381817761213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091167 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (f1 (n + 1) - f1 n - (n : ℤ)).toNat

end

end A238300.P3230456381817761213

/-!
# A238302: E.g.f. satisfies: A'(x) = 1/(1 - x*A(x))^3 with A(0)=1.

The programs for A238302, there is no canonical definition to state claims against.
-/

/-! ## A238302.P15593610487995039741

`A133620(A230316(n)+2)`
-/

namespace A238302.P15593610487995039741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133620 (A230316 n + 2).toNat

end

end A238302.P15593610487995039741

/-! ## A238302.P9082983489392930805

`A036018(n)+A000378(A213357(n))`
-/

namespace A238302.P9082983489392930805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036018 n + A000378 (A213357 n).toNat

end

end A238302.P9082983489392930805

/-!
# A238303: Triangle T(n,k), 0<=k<=n, read by rows given by T(n,0) = 1, T(n,k) = 2 if k>0.

The programs for A238303, the canonical program `A238303.P5851478287775386904` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238303 has offset 0).

The definition of A238303 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A238303.P9510711703489942820

`gcd(2, T(n-1,k))` with `a(0)=1`
-/

namespace A238303.P9510711703489942820
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.gcd 2 (SequenceMachineLib.triUp a n)

end

end A238303.P9510711703489942820

namespace A238303

/-- `gcd(2, T(n-1,k))` -/
def P9510711703489942820.Spec : Prop :=
  ∀ n, (P9510711703489942820.a n : ℤ) = A238303 n

end A238303

/-! ## A238303.P5851478287775386904

`2-char[∑[n]]`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238303

/-- `2-char[∑[n]]` -/
def P5851478287775386904.Spec : Prop :=
  ∀ n, P5851478287775386904.a n = A238303 n

theorem P5851478287775386904.correct : P5851478287775386904.Spec := by
  intro n
  simp only [A238303]

end A238303

/-! ## A238303.P2262425898340387751

`ceil(acot(char[∑[n]]))`
-/

namespace A238303.P2262425898340387751
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈SequenceMachineLib.acot ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)⌉

end

end A238303.P2262425898340387751

namespace A238303

/-- `ceil(acot(char[∑[n]]))` -/
def P2262425898340387751.Spec : Prop :=
  ∀ n, P2262425898340387751.a n = A238303 n

end A238303

/-! ## A238303.P201508111353225013

`round(acot(char[∑[n]]))`
-/

namespace A238303.P201508111353225013
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (SequenceMachineLib.acot ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))

end

end A238303.P201508111353225013

namespace A238303

/-- `round(acot(char[∑[n]]))` -/
def P201508111353225013.Spec : Prop :=
  ∀ n, P201508111353225013.a n = A238303 n

end A238303

/-! ## A238303.P18410036064617674597

`lcm(2, T(n-1,k-1))!` with `a(0)=1`
-/

namespace A238303.P18410036064617674597
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.factorial (Nat.lcm 2 (SequenceMachineLib.triUpLeft a n))

end

end A238303.P18410036064617674597

namespace A238303

/-- `lcm(2, T(n-1,k-1))!` -/
def P18410036064617674597.Spec : Prop :=
  ∀ n, (P18410036064617674597.a n : ℤ) = A238303 n

end A238303

/-! ## A238303.P15531482821501143303

`row(2+T(n-1,k-1))` with `a(0)=1`
-/

namespace A238303.P15531482821501143303
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triRow (2 + SequenceMachineLib.triUpLeft a n)

end

end A238303.P15531482821501143303

namespace A238303

/-- `row(2+T(n-1,k-1))` -/
def P15531482821501143303.Spec : Prop :=
  ∀ n, (P15531482821501143303.a n : ℤ) = A238303 n

end A238303

/-! ## A238303.P10997942570245803516

`row(T(n,k-1)+2)` with `a(0)=1`
-/

namespace A238303.P10997942570245803516
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triRow (SequenceMachineLib.triLeft a n + 2)

end

end A238303.P10997942570245803516

namespace A238303

/-- `row(T(n,k-1)+2)` -/
def P10997942570245803516.Spec : Prop :=
  ∀ n, (P10997942570245803516.a n : ℤ) = A238303 n

end A238303

/-! ## A238303.P4126816219525577100

`2^row(T(n-1,k-1))` with `a(0)=1`
-/

namespace A238303.P4126816219525577100
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 ^ SequenceMachineLib.triRow (SequenceMachineLib.triUpLeft a n)

end

end A238303.P4126816219525577100

namespace A238303

/-- `2^row(T(n-1,k-1))` -/
def P4126816219525577100.Spec : Prop :=
  ∀ n, (P4126816219525577100.a n : ℤ) = A238303 n

end A238303

/-! ## A238303.P7296177640149153435

`dr(xor(11, char[∑[n]]))`
-/

namespace A238303.P7296177640149153435
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (Nat.xor 11 (if ∃ j, f1 j = n then 1 else 0) : ℤ)

end

end A238303.P7296177640149153435

namespace A238303

/-- `dr(xor(11, char[∑[n]]))` -/
def P7296177640149153435.Spec : Prop :=
  ∀ n, (P7296177640149153435.a n : ℤ) = A238303 n

end A238303

/-! ## A238303.P7257623662237992084

`floor(exp(cos(char[∑[n]])))`
-/

namespace A238303.P7257623662237992084
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.exp (Real.cos ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))⌋

end

end A238303.P7257623662237992084

namespace A238303

/-- `floor(exp(cos(char[∑[n]])))` -/
def P7257623662237992084.Spec : Prop :=
  ∀ n, P7257623662237992084.a n = A238303 n

end A238303

/-! ## A238303.P10350689923791388685

`ceil(acos(char[∑[n]]))!`
-/

namespace A238303.P10350689923791388685
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial ⌈Real.arccos ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)⌉.toNat

end

end A238303.P10350689923791388685

namespace A238303

/-- `ceil(acos(char[∑[n]]))!` -/
def P10350689923791388685.Spec : Prop :=
  ∀ n, (P10350689923791388685.a n : ℤ) = A238303 n

end A238303

/-! ## A238303.P14194448880439584217

`round(acos(char[∑[n]]))!`
-/

namespace A238303.P14194448880439584217
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.roundAway (Real.arccos ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))).toNat

end

end A238303.P14194448880439584217

namespace A238303

/-- `round(acos(char[∑[n]]))!` -/
def P14194448880439584217.Spec : Prop :=
  ∀ n, (P14194448880439584217.a n : ℤ) = A238303 n

end A238303

/-! ## A238303.P11208271783523653217

`ceil(cosh(char[comp[∑[n]]]))`
-/

namespace A238303.P11208271783523653217
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cosh ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)⌉

end

end A238303.P11208271783523653217

namespace A238303

/-- `ceil(cosh(char[comp[∑[n]]]))` -/
def P11208271783523653217.Spec : Prop :=
  ∀ n, P11208271783523653217.a n = A238303 n

end A238303

/-! ## A238303.P1781585718352828673

`round(cosh(char[comp[∑[n]]]))`
-/

namespace A238303.P1781585718352828673
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cosh ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))

end

end A238303.P1781585718352828673

namespace A238303

/-- `round(cosh(char[comp[∑[n]]]))` -/
def P1781585718352828673.Spec : Prop :=
  ∀ n, P1781585718352828673.a n = A238303 n

end A238303

/-! ## A238303.P10565051309840605419

`ceil(tan(cos(char[∑[n]])))`
-/

namespace A238303.P10565051309840605419
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.tan (Real.cos ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))⌉

end

end A238303.P10565051309840605419

namespace A238303

/-- `ceil(tan(cos(char[∑[n]])))` -/
def P10565051309840605419.Spec : Prop :=
  ∀ n, P10565051309840605419.a n = A238303 n

end A238303

/-! ## A238303.P1201422804869890227

`round(tan(cos(char[∑[n]])))`
-/

namespace A238303.P1201422804869890227
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.tan (Real.cos ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)))

end

end A238303.P1201422804869890227

namespace A238303

/-- `round(tan(cos(char[∑[n]])))` -/
def P1201422804869890227.Spec : Prop :=
  ∀ n, P1201422804869890227.a n = A238303 n

end A238303

/-! ## A238303.P6175283686803739998

`ceil(asin(cos(char[∑[n]])))`
-/

namespace A238303.P6175283686803739998
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arcsin (Real.cos ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))⌉

end

end A238303.P6175283686803739998

namespace A238303

/-- `ceil(asin(cos(char[∑[n]])))` -/
def P6175283686803739998.Spec : Prop :=
  ∀ n, P6175283686803739998.a n = A238303 n

end A238303

/-! ## A238303.P6424243402922746570

`ceil(acos(sin(char[∑[n]])))`
-/

namespace A238303.P6424243402922746570
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arccos (Real.sin ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))⌉

end

end A238303.P6424243402922746570

namespace A238303

/-- `ceil(acos(sin(char[∑[n]])))` -/
def P6424243402922746570.Spec : Prop :=
  ∀ n, P6424243402922746570.a n = A238303 n

end A238303

/-! ## A238303.P16277054466434161

`round(asin(cos(char[∑[n]])))`
-/

namespace A238303.P16277054466434161
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.arcsin (Real.cos ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)))

end

end A238303.P16277054466434161

namespace A238303

/-- `round(asin(cos(char[∑[n]])))` -/
def P16277054466434161.Spec : Prop :=
  ∀ n, P16277054466434161.a n = A238303 n

end A238303

/-! ## A238303.P16238600479639725990

`round(acos(sin(char[∑[n]])))`
-/

namespace A238303.P16238600479639725990
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.arccos (Real.sin ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)))

end

end A238303.P16238600479639725990

namespace A238303

/-- `round(acos(sin(char[∑[n]])))` -/
def P16238600479639725990.Spec : Prop :=
  ∀ n, P16238600479639725990.a n = A238303 n

end A238303

/-!
# A238304: Number of monic quartic polynomials with coefficients from {1..n} and maximum coefficient equal to n, for which all four roots are integers.

The programs for A238304, there is no canonical definition to state claims against.
-/

/-! ## A238304.P6983270991477463558

`A011681(record[A064189(n)])`
-/

namespace A238304.P6983270991477463558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064189 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011681 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A238304.P6983270991477463558

/-! ## A238304.P13360562535669980502

`A327297(A074288(n+1))%4`
-/

namespace A238304.P13360562535669980502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A327297 (A074288 (n + 1)).toNat) 4

end

end A238304.P13360562535669980502

/-! ## A238304.P3083293389935793038

`A363741(gcd(A016813(n), A055234(n+1)))`
-/

namespace A238304.P3083293389935793038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363741 (Int.gcd (A016813 n) (A055234 (n + 1)))

end

end A238304.P3083293389935793038

/-! ## A238304.P6898609327567488799

`A267463(A000110(n)%A000930(n+4))`
-/

namespace A238304.P6898609327567488799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267463 (Int.tmod (A000110 n) (A000930 (n + 4))).toNat

end

end A238304.P6898609327567488799

/-! ## A238304.P13580728927462445629

`A186733(lt[A301368(n+1), A335458(n)])`
-/

namespace A238304.P13580728927462445629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301368 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335458 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186733 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A238304.P13580728927462445629

/-!
# A238306: Number of (n+1) X (1+1) 0..3 arrays with the maximum minus the lower median of every 2 X 2 subblock differing from its horizontal and vertical neighbors by exactly one.

The programs for A238306, there is no canonical definition to state claims against.
-/

/-! ## A238306.P16281950245987218669

`A238311(∑[n]+1)`
-/

namespace A238306.P16281950245987218669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238311 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A238306.P16281950245987218669

/-! ## A238306.P4050817469802234737

`record[root(A238311(n+1), A013613(n))]`
-/

namespace A238306.P4050817469802234737
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A238311 (n + 1) : ℝ) ^ (1 / (A013613 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238306.P4050817469802234737

/-! ## A238306.P11788888360652247850

`record[gcd(A002262(n), A238311(n+1))]`
-/

namespace A238306.P11788888360652247850
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A238311 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238306.P11788888360652247850

/-! ## A238306.P5855594156577934863

`record[lcm(A197870(n), A238311(n+1))]`
-/

namespace A238306.P5855594156577934863
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A197870 n) (A238311 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238306.P5855594156577934863

/-!
# A238307: Number of (n+1)X(2+1) 0..3 arrays with the maximum minus the lower median of every 2X2 subblock differing from its horizontal and vertical neighbors by exactly one.

The programs for A238307, there is no canonical definition to state claims against.
-/

/-! ## A238307.P10523079934544000666

`A238311(∑[n+1]+2)`
-/

namespace A238307.P10523079934544000666
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238311 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A238307.P10523079934544000666

/-! ## A238307.P9039716065160848739

`record[root(A238311(n+2), A013613(n))]`
-/

namespace A238307.P9039716065160848739
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A238311 (n + 2) : ℝ) ^ (1 / (A013613 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238307.P9039716065160848739

/-! ## A238307.P15204672065386742118

`record[gcd(A002262(n), A238311(n+2))]`
-/

namespace A238307.P15204672065386742118
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A238311 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238307.P15204672065386742118

/-! ## A238307.P9458848316204916731

`record[lcm(A197870(n), A238311(n+2))]`
-/

namespace A238307.P9458848316204916731
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A197870 n) (A238311 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238307.P9458848316204916731

/-! ## A238307.P11563959756311396123

`record[A238311(A198453(n+1))]`
-/

namespace A238307.P11563959756311396123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238311 (A198453 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238307.P11563959756311396123

/-!
# A238308: Number of (n+1)X(3+1) 0..3 arrays with the maximum minus the lower median of every 2X2 subblock differing from its horizontal and vertical neighbors by exactly one.

The programs for A238308, there is no canonical definition to state claims against.
-/

/-! ## A238308.P16145641311591333546

`A238311(∑[n+2]+4)`
-/

namespace A238308.P16145641311591333546
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238311 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A238308.P16145641311591333546

/-!
# A238309: Number of (n+1)X(4+1) 0..3 arrays with the maximum minus the lower median of every 2X2 subblock differing from its horizontal and vertical neighbors by exactly one.

The programs for A238309, there is no canonical definition to state claims against.
-/

/-! ## A238309.P17014114419384108290

`A238311(A374004(n+1))`
-/

namespace A238309.P17014114419384108290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238311 (A374004 (n + 1)).toNat

end

end A238309.P17014114419384108290

/-! ## A238309.P15837435882418884394

`A238311(A141214(n+1))`
-/

namespace A238309.P15837435882418884394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238311 (A141214 (n + 1)).toNat

end

end A238309.P15837435882418884394

/-!
# A238310: Number of (n+1)X(5+1) 0..3 arrays with the maximum minus the lower median of every 2X2 subblock differing from its horizontal and vertical neighbors by exactly one.

The programs for A238310, there is no canonical definition to state claims against.
-/

/-! ## A238310.P5946868176088296366

`A238311(A374005(n+1))`
-/

namespace A238310.P5946868176088296366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238311 (A374005 (n + 1)).toNat

end

end A238310.P5946868176088296366

/-!
# A238312: Square row sums of the table A072233 (A008284).

The programs for A238312, there is no canonical definition to state claims against.
-/

/-! ## A238312.P6680953225607439087

`A380125(n)-A380124(n)`
-/

namespace A238312.P6680953225607439087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380125 n - A380124 n

end

end A238312.P6680953225607439087

/-! ## A238312.P5437683000070207977

`A380125(n)+A387259(n)-A380126(n)`
-/

namespace A238312.P5437683000070207977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380125 n + (A387259 n - A380126 n)

end

end A238312.P5437683000070207977

/-! ## A238312.P8014448163064930987

`A005843(A387259(n))-A000041(n)`
-/

namespace A238312.P8014448163064930987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A387259 n).toNat - A000041 n

end

end A238312.P8014448163064930987

/-! ## A238312.P10779629603002621669

`A325367(A304912(n))`
-/

namespace A238312.P10779629603002621669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325367 (A304912 n).toNat

end

end A238312.P10779629603002621669

/-! ## A238312.P8962280120310994214

`A115180(A095064(n+2))`
-/

namespace A238312.P8962280120310994214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115180 (A095064 (n + 2)).toNat

end

end A238312.P8962280120310994214

/-!
# A238314: Binomial transform of the squared rows of the table A072233 (A008284).

The programs for A238314, there is no canonical definition to state claims against.
-/

/-! ## A238314.P16328760628171581623

`A317132(n)+A089852(A326632(3*n+4))`
-/

namespace A238314.P16328760628171581623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317132 n + A089852 (A326632 (3 * n + 4)).toNat

end

end A238314.P16328760628171581623

/-!
# A238315: An oscillating sequence: a(n) = n^2 + 2^(n-1) - 2*a(n-1), n>0, with a(1) = 1.

The programs for A238315, the canonical program `A238315.P830381701898597956` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238315 has offset 1).

The definition of A238315 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)²+2^n-2*a(n-1)` (program `A238315.P830381701898597956`, by `A238315.P830381701898597956.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A238315.P830381701898597956

`(n+1)²+2^n-2*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238315

/-- `(n+1)²+2^n-2*a(n-1)` -/
def P830381701898597956.Spec : Prop :=
  ∀ n, P830381701898597956.a n = A238315 (n + 1)

theorem P830381701898597956.correct : P830381701898597956.Spec := by
  intro n
  simp only [A238315, Nat.add_sub_cancel]

end A238315

/-! ## A238315.P7401116399135158652

`ogf((1+x-8x^2+6x^3-2x^4)/(1-3x-x^2+11x^3-12x^4+4x^5))`
-/

namespace A238315.P7401116399135158652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -8, 6, -2] [1, -3, -1, 11, -12, 4] n

end

end A238315.P7401116399135158652

namespace A238315

/-- `ogf((1+x-8x^2+6x^3-2x^4)/(1-3x-x^2+11x^3-12x^4+4x^5))` -/
def P7401116399135158652.Spec : Prop :=
  ∀ n, P7401116399135158652.a n = A238315 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7401116399135158652.correct : P7401116399135158652.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238315, Nat.add_sub_cancel, A238315.P7401116399135158652.a, A238315.P830381701898597956.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A238315

/-! ## A238315.P16866031146581998469

`4*a(n-2)-(1-n)²+2` with `a(0)=1, a(1)=4`
-/

namespace A238315.P16866031146581998469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  4 * a (n - 2) - (1 - (n : ℤ)) ^ 2 + 2

end

end A238315.P16866031146581998469

namespace A238315

/-- `4*a(n-2)-(1-n)²+2` -/
def P16866031146581998469.Spec : Prop :=
  ∀ n, P16866031146581998469.a n = A238315 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16866031146581998469.correct : P16866031146581998469.Spec := by
  sequence_tactic Tactics.keepers_merged [A238315] [A238315.P16866031146581998469.a, A238315.P830381701898597956.a] []

end A238315

/-! ## A238315.P17012432959451532479

`2^n+n*(n+2)-(2*a(n-1)-1)` with `a(0)=1`
-/

namespace A238315.P17012432959451532479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 ^ n + n * (n + 2) : ℤ) - (2 * a (n - 1) - 1)

end

end A238315.P17012432959451532479

namespace A238315

/-- `2^n+n*(n+2)-(2*a(n-1)-1)` -/
def P17012432959451532479.Spec : Prop :=
  ∀ n, P17012432959451532479.a n = A238315 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P17012432959451532479.correct : P17012432959451532479.Spec := by
  intro n
  simp only [A238315, Nat.add_sub_cancel, A238315.P17012432959451532479.a, A238315.P830381701898597956.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A238315

/-! ## A238315.P5454998613302243049

`A220425(n)+1-a(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A238315.P5454998613302243049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A220425 n + 1 - a (n - 1) - a (n - 1)

end

end A238315.P5454998613302243049

namespace A238315

/-- `A220425(n)+1-a(n-1)-a(n-1)` -/
def P5454998613302243049.Spec : Prop :=
  ∀ n, P5454998613302243049.a n = A238315 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5454998613302243049.correct : P5454998613302243049.Spec := by
  intro n
  simp only [A238315, Nat.add_sub_cancel, A238315.P5454998613302243049.a, A238315.P830381701898597956.a, A220425, A220425.P6800770314899877528.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A238315

/-! ## A238315.P625948864627257765

`A001580(n+1)-a(n-1)-a(n-1)-A000079(n)` with `a(0)=1`
-/

namespace A238315.P625948864627257765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001580 (n + 1) - a (n - 1) - a (n - 1) - A000079 n

end

end A238315.P625948864627257765

namespace A238315

/-- `A001580(n+1)-a(n-1)-a(n-1)-A000079(n)` -/
def P625948864627257765.Spec : Prop :=
  ∀ n, P625948864627257765.a n = A238315 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P625948864627257765.correct : P625948864627257765.Spec := by
  intro n
  simp only [A238315, Nat.add_sub_cancel, A238315.P625948864627257765.a, A238315.P830381701898597956.a, A000079, A000079.P10855139691139572931.a, A001580, A001580.P876701067235307781.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A238315

/-!
# A238316: Number of (n+1)X(n+1) 0..2 arrays with no element greater than all horizontal neighbors or less than all vertical neighbors.

The programs for A238316, there is no canonical definition to state claims against.
-/

/-! ## A238316.P11254687318122032019

`A238323((n+1)²+n²)`
-/

namespace A238316.P11254687318122032019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238323 ((n + 1) ^ 2 + n ^ 2)

end

end A238316.P11254687318122032019

/-!
# A238317: Number of (n+1)X(2+1) 0..2 arrays with no element greater than all horizontal neighbors or less than all vertical neighbors.

The programs for A238317, there is no canonical definition to state claims against.
-/

/-! ## A238317.P8821563623334896695

`A238323(∑[n+1]+2)`
-/

namespace A238317.P8821563623334896695
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238323 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A238317.P8821563623334896695

/-! ## A238317.P1330368851391868705

`record[A238323(A130297(n+1)+1)]`
-/

namespace A238317.P1330368851391868705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238323 (A130297 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238317.P1330368851391868705

/-! ## A238317.P16027786222588005679

`record[gcd(A089840(n), A238323(n+3))]`
-/

namespace A238317.P16027786222588005679
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A089840 n) (A238323 (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238317.P16027786222588005679

/-!
# A238318: Number of (n+1) X (3+1) 0..2 arrays with no element greater than all horizontal neighbors or less than all vertical neighbors.

The programs for A238318, there is no canonical definition to state claims against.
-/

/-! ## A238318.P3972940134620086512

`A238323(∑[n+2]+4)`
-/

namespace A238318.P3972940134620086512
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238323 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A238318.P3972940134620086512

/-! ## A238318.P10669793930469183004

`record[A238323(A167614(gcd(xor(1, n²), ∑[n])))]`
-/

namespace A238318.P10669793930469183004
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238323 (A167614 (Nat.gcd (Nat.xor 1 (n ^ 2)) (∑ j ∈ Finset.range (n + 1), f2 j))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238318.P10669793930469183004

/-! ## A238318.P10745403004607571968

`record[A238323(A167614(ceil(C(or(1, n), n)/2)))]`
-/

namespace A238318.P10745403004607571968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238323 (A167614 ⌈(Nat.choose (Nat.lor 1 n) n : ℚ) / 2⌉.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238318.P10745403004607571968

/-!
# A238319: Number of (n+1) X (4+1) 0..2 arrays with no element greater than all horizontal neighbors or less than all vertical neighbors.

The programs for A238319, there is no canonical definition to state claims against.
-/

/-! ## A238319.P10965994983474454686

`A238323(A374004(n+1))`
-/

namespace A238319.P10965994983474454686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238323 (A374004 (n + 1)).toNat

end

end A238319.P10965994983474454686

/-! ## A238319.P11164013103383589957

`A238323(A141214(n+1))`
-/

namespace A238319.P11164013103383589957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238323 (A141214 (n + 1)).toNat

end

end A238319.P11164013103383589957

/-!
# A238320: Number of (n+1)X(5+1) 0..2 arrays with no element greater than all horizontal neighbors or less than all vertical neighbors.

The programs for A238320, there is no canonical definition to state claims against.
-/

/-! ## A238320.P11816334008823902858

`A238323(∑[n+4]+11)`
-/

namespace A238320.P11816334008823902858
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238323 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A238320.P11816334008823902858

/-!
# A238321: Number of (n+1)X(6+1) 0..2 arrays with no element greater than all horizontal neighbors or less than all vertical neighbors.

The programs for A238321, there is no canonical definition to state claims against.
-/

/-! ## A238321.P10228438759361057071

`A238323(A374007(n+1))`
-/

namespace A238321.P10228438759361057071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238323 (A374007 (n + 1)).toNat

end

end A238321.P10228438759361057071

/-!
# A238322: Number of (n+1)X(7+1) 0..2 arrays with no element greater than all horizontal neighbors or less than all vertical neighbors.

The programs for A238322, there is no canonical definition to state claims against.
-/

/-! ## A238322.P16341649745774208257

`A238323(A374008(n+1))`
-/

namespace A238322.P16341649745774208257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238323 (A374008 (n + 1)).toNat

end

end A238322.P16341649745774208257

/-!
# A238324: a(1) = 1 and a(n+1) = if a(n) > 2*n+1 then a(n)-2*n-1 else a(n)+2*n+1.

The programs for A238324, the canonical program `A238324.P4287810870836058819` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238324 has offset 1).

The definition of A238324 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A238324.P4287810870836058819

`(a(n-1)+2*n)%(2*(2*n+1))+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238324

/-- `(a(n-1)+2*n)%(2*(2*n+1))+1` -/
def P4287810870836058819.Spec : Prop :=
  ∀ n, (P4287810870836058819.a n : ℤ) = A238324 (n + 1)

theorem P4287810870836058819.correct : P4287810870836058819.Spec := by
  intro n
  simp only [A238324, Nat.add_sub_cancel]

end A238324

/-! ## A238324.P13181822147739886030

`A004736(A001105(2*n+1)-a(n-1)+1)` with `a(0)=1`
-/

namespace A238324.P13181822147739886030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004736 (A001105 (2 * n + 1) - a (n - 1) + 1).toNat

end

end A238324.P13181822147739886030

namespace A238324

/-- `A004736(A001105(2*n+1)-a(n-1)+1)` -/
def P13181822147739886030.Spec : Prop :=
  ∀ n, P13181822147739886030.a n = A238324 (n + 1)

end A238324

/-!
# A238325: Array: row n gives the number of occurrences of each possible antidiagonal partition of n, arranged in reverse-Mathematica order.

The programs for A238325, there is no canonical definition to state claims against.
-/

/-! ## A238325.P4205425887095259484

`A238004(1+n)/2`
-/

namespace A238325.P4205425887095259484
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A238004 (1 + n) : ℚ) / 2

end

end A238325.P4205425887095259484

/-! ## A238325.P2629085498862725167

`Δ[∑[A238004(n)]/2]`
-/

namespace A238325.P2629085498862725167
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238004 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A238325.P2629085498862725167

/-! ## A238325.P11935181353785617284

`A001281(A238004(n+1))`
-/

namespace A238325.P11935181353785617284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A238004 (n + 1)).toNat

end

end A238325.P11935181353785617284

/-! ## A238325.P3284361546939254907

`Δ[A026741(∑[A238004(n)])]`
-/

namespace A238325.P3284361546939254907
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238004 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A238325.P3284361546939254907

/-! ## A238325.P15043985244684569671

`Δ[A110654(∑[A238004(n)])]`
-/

namespace A238325.P15043985244684569671
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238004 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A238325.P15043985244684569671

/-! ## A238325.P13591805285419206353

`A064727(A238004(n+1)²)`
-/

namespace A238325.P13591805285419206353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064727 (A238004 (n + 1) ^ 2).toNat

end

end A238325.P13591805285419206353

/-! ## A238325.P5482729031928934932

`A110654(A238004(n+1)-1)`
-/

namespace A238325.P5482729031928934932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A238004 (n + 1) - 1).toNat

end

end A238325.P5482729031928934932

/-! ## A238325.P2737238993393714209

`A110514(A238004(n+1)-2)`
-/

namespace A238325.P2737238993393714209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110514 (A238004 (n + 1) - 2).toNat

end

end A238325.P2737238993393714209

/-! ## A238325.P2413636707867598822

`A049206(A238004(2*(n+1)-(n+1)))`
-/

namespace A238325.P2413636707867598822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049206 (A238004 (2 * (n + 1) - (n + 1))).toNat

end

end A238325.P2413636707867598822

/-! ## A238325.P4964574341830852042

`∏[ratio[A238004(n)]^(A000040(n+1)%2)]`
-/

namespace A238325.P4964574341830852042
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238004 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f2 (n + 1) : ℚ) / (f2 n : ℚ)) ^ (Int.tmod (A000040 (n + 1)) 2 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A238325.P4964574341830852042

/-!
# A238327: Recursively defined by a(0) = 1, a(n + 1) = p + 2, where p is the least prime greater than a(n).

The programs for A238327, the canonical program `A238327.P12740972046169236437` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238327 has offset 0).

The definition of A238327 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A238327.P12740972046169236437

`A000040(A000720(a(n-1))+1)+2` with `a(0)=1`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A238327

/-- `A000040(A000720(a(n-1))+1)+2` -/
def P12740972046169236437.Spec : Prop :=
  ∀ n, P12740972046169236437.a n = A238327 n

theorem P12740972046169236437.correct : P12740972046169236437.Spec := by
  intro n
  simp only [A238327]

end A238327

/-! ## A238327.P9454119680439276293

`2+A151800(a(n-1))` with `a(0)=1`
-/

namespace A238327.P9454119680439276293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 + A151800 (a (n - 1)).toNat

end

end A238327.P9454119680439276293

namespace A238327

/-- `2+A151800(a(n-1))` -/
def P9454119680439276293.Spec : Prop :=
  ∀ n, P9454119680439276293.a n = A238327 n

end A238327

/-! ## A238327.P13503355497330652845

`A007429(A164921(n+2))`
-/

namespace A238327.P13503355497330652845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007429 (A164921 (n + 2)).toNat

end

end A238327.P13503355497330652845

namespace A238327

/-- `A007429(A164921(n+2))` -/
def P13503355497330652845.Spec : Prop :=
  ∀ n, P13503355497330652845.a n = A238327 n

end A238327

/-! ## A238327.P5090723632944028305

`A266620(a(n-1))+2` with `a(0)=1`
-/

namespace A238327.P5090723632944028305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A266620 (a (n - 1)).toNat + 2

end

end A238327.P5090723632944028305

namespace A238327

/-- `A266620(a(n-1))+2` -/
def P5090723632944028305.Spec : Prop :=
  ∀ n, P5090723632944028305.a n = A238327 n

end A238327

/-! ## A238327.P10667932185245999928

`A064778(a(n-1))+3` with `a(0)=1`
-/

namespace A238327.P10667932185245999928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A064778 (a (n - 1)).toNat + 3

end

end A238327.P10667932185245999928

namespace A238327

/-- `A064778(a(n-1))+3` -/
def P10667932185245999928.Spec : Prop :=
  ∀ n, P10667932185245999928.a n = A238327 n

end A238327

/-! ## A238327.P1772838986545325980

`A007918(1+a(n-1))+2` with `a(0)=1`
-/

namespace A238327.P1772838986545325980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A007918 (1 + a (n - 1)).toNat + 2

end

end A238327.P1772838986545325980

namespace A238327

/-- `A007918(1+a(n-1))+2` -/
def P1772838986545325980.Spec : Prop :=
  ∀ n, P1772838986545325980.a n = A238327 n

end A238327

/-! ## A238327.P15575098101937198475

`a(n-1)+A013632(a(n-1))+2` with `a(0)=1`
-/

namespace A238327.P15575098101937198475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A013632 (a (n - 1)).toNat + 2)

end

end A238327.P15575098101937198475

namespace A238327

/-- `a(n-1)+A013632(a(n-1))+2` -/
def P15575098101937198475.Spec : Prop :=
  ∀ n, P15575098101937198475.a n = A238327 n

end A238327

/-! ## A238327.P14402374600962800737

`2-(a(n-1)-A013634(a(n-1)))` with `a(0)=1`
-/

namespace A238327.P14402374600962800737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 - (a (n - 1) - A013634 (a (n - 1)).toNat)

end

end A238327.P14402374600962800737

namespace A238327

/-- `2-(a(n-1)-A013634(a(n-1)))` -/
def P14402374600962800737.Spec : Prop :=
  ∀ n, P14402374600962800737.a n = A238327 n

end A238327

/-! ## A238327.P17551003349599266858

`record[(A151800(n)+2)%A347538(n+3)]`
-/

namespace A238327.P17551003349599266858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A151800 n + 2) (A347538 (n + 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238327.P17551003349599266858

namespace A238327

/-- `record[(A151800(n)+2)%A347538(n+3)]` -/
def P17551003349599266858.Spec : Prop :=
  ∀ n, P17551003349599266858.a n = A238327 n

end A238327

/-! ## A238327.P16319331246156502867

`A003969(A164921(n+2))`
-/

namespace A238327.P16319331246156502867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003969 (A164921 (n + 2)).toNat

end

end A238327.P16319331246156502867

namespace A238327

/-- `A003969(A164921(n+2))` -/
def P16319331246156502867.Spec : Prop :=
  ∀ n, P16319331246156502867.a n = A238327 n

end A238327

/-! ## A238327.P1325093753295366683

`record[A151800(a(A047949(n+1)))+2]` with `a(0)=1`
-/

namespace A238327.P1325093753295366683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A151800 (f1 (A047949 (n + 1)).toNat).toNat + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238327.P1325093753295366683

namespace A238327

/-- `record[A151800(a(A047949(n+1)))+2]` -/
def P1325093753295366683.Spec : Prop :=
  ∀ n, P1325093753295366683.a n = A238327 n

end A238327

/-! ## A238327.P1860369953907025856

`A159477(a(n-1)+1)+2` with `a(0)=1`
-/

namespace A238327.P1860369953907025856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A159477 (a (n - 1) + 1).toNat + 2

end

end A238327.P1860369953907025856

namespace A238327

/-- `A159477(a(n-1)+1)+2` -/
def P1860369953907025856.Spec : Prop :=
  ∀ n, P1860369953907025856.a n = A238327 n

end A238327

/-!
# A238328: Sum of all the parts in the partitions of 4n into 4 parts.

The programs for A238328, the canonical program `A238328.P7282730348117426873` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238328 has offset 1).

The definition of A238328 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A238328.P6051062205464488364

`ogf((4+28x+72x^2+112x^3+92x^4+60x^5+16x^6)/(1-3x+3x^2-3x^3+6x^4-6x^5+3x^6-3x^7+3x^8-x^9))`
-/

namespace A238328.P6051062205464488364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 28, 72, 112, 92, 60, 16] [1, -3, 3, -3, 6, -6, 3, -3, 3, -1] n

end

end A238328.P6051062205464488364

namespace A238328

/-- `ogf((4+28x+72x^2+112x^3+92x^4+60x^5+16x^6)/(1-3x+3x^2-3x^3+6x^4-6x^5+3x^6-3x^7+3x^8-x^9))` -/
def P6051062205464488364.Spec : Prop :=
  ∀ n, P6051062205464488364.a n = A238328 (n + 1)

end A238328

/-! ## A238328.P7282730348117426873

`4*(n+1)*A238340(n+1)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A238328

/-- `4*(n+1)*A238340(n+1)` -/
def P7282730348117426873.Spec : Prop :=
  ∀ n, P7282730348117426873.a n = A238328 (n + 1)

theorem P7282730348117426873.correct : P7282730348117426873.Spec := by
  intro n
  simp only [A238328, Nat.add_sub_cancel]

end A238328

/-! ## A238328.P10915185998142050323

`A243011(n+1)+A238702(n+1)`
-/

namespace A238328.P10915185998142050323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243011 (n + 1) + A238702 (n + 1)

end

end A238328.P10915185998142050323

namespace A238328

/-- `A243011(n+1)+A238702(n+1)` -/
def P10915185998142050323.Spec : Prop :=
  ∀ n, P10915185998142050323.a n = A238328 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10915185998142050323.correct : P10915185998142050323.Spec := by
  intro n
  simp only [A238328, Nat.add_sub_cancel, A238328.P10915185998142050323.a, A238328.P7282730348117426873.a, A238340, A238340.P10150426947753049133.a, A238702, A238702.P10124650605527237991.a, A243011, A243011.P10761689159614172034.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A238328

/-! ## A238328.P14326571275821323331

`A243011(n+1)+∑[A238340(n+1)]`
-/

namespace A238328.P14326571275821323331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238340 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243011 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238328.P14326571275821323331

namespace A238328

/-- `A243011(n+1)+∑[A238340(n+1)]` -/
def P14326571275821323331.Spec : Prop :=
  ∀ n, P14326571275821323331.a n = A238328 (n + 1)

end A238328

/-! ## A238328.P9937652105355925552

`A243011(n+1)+A238706(n+2)-A238340(n+1)`
-/

namespace A238328.P9937652105355925552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243011 (n + 1) + (A238706 (n + 2) - A238340 (n + 1))

end

end A238328.P9937652105355925552

namespace A238328

/-- `A243011(n+1)+A238706(n+2)-A238340(n+1)` -/
def P9937652105355925552.Spec : Prop :=
  ∀ n, P9937652105355925552.a n = A238328 (n + 1)

end A238328

/-! ## A238328.P17937914794592327426

`4*A014126(2*n)*(n+1)`
-/

namespace A238328.P17937914794592327426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A014126 (2 * n) * (n + 1 : ℤ))

end

end A238328.P17937914794592327426

namespace A238328

/-- `4*A014126(2*n)*(n+1)` -/
def P17937914794592327426.Spec : Prop :=
  ∀ n, P17937914794592327426.a n = A238328 (n + 1)

end A238328

/-! ## A238328.P12445297727784220966

`∑[A007980(2*n)]*A008574(n+1)`
-/

namespace A238328.P12445297727784220966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007980 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A008574 (n + 1)

end

end A238328.P12445297727784220966

namespace A238328

/-- `∑[A007980(2*n)]*A008574(n+1)` -/
def P12445297727784220966.Spec : Prop :=
  ∀ n, P12445297727784220966.a n = A238328 (n + 1)

end A238328

/-! ## A238328.P10235383341125036048

`4*(n+1)*A001400(4*n)`
-/

namespace A238328.P10235383341125036048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((n + 1 : ℤ) * A001400 (4 * n))

end

end A238328.P10235383341125036048

namespace A238328

/-- `4*(n+1)*A001400(4*n)` -/
def P10235383341125036048.Spec : Prop :=
  ∀ n, P10235383341125036048.a n = A238328 (n + 1)

end A238328

/-! ## A238328.P8551194291603096620

`4*(n+1)*A026810(4*(n+1))`
-/

namespace A238328.P8551194291603096620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((n + 1 : ℤ) * A026810 (4 * (n + 1)))

end

end A238328.P8551194291603096620

namespace A238328

/-- `4*(n+1)*A026810(4*(n+1))` -/
def P8551194291603096620.Spec : Prop :=
  ∀ n, P8551194291603096620.a n = A238328 (n + 1)

end A238328

/-! ## A238328.P9235469822966357846

`A001400(A008574(n))*A008574(n+1)`
-/

namespace A238328.P9235469822966357846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001400 (A008574 n).toNat * A008574 (n + 1)

end

end A238328.P9235469822966357846

namespace A238328

/-- `A001400(A008574(n))*A008574(n+1)` -/
def P9235469822966357846.Spec : Prop :=
  ∀ n, P9235469822966357846.a n = A238328 (n + 1)

end A238328

/-! ## A238328.P11422876258192299476

`A001400(A008586(n))*A008586(n+1)`
-/

namespace A238328.P11422876258192299476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001400 (A008586 n).toNat * A008586 (n + 1)

end

end A238328.P11422876258192299476

namespace A238328

/-- `A001400(A008586(n))*A008586(n+1)` -/
def P11422876258192299476.Spec : Prop :=
  ∀ n, P11422876258192299476.a n = A238328 (n + 1)

end A238328

/-! ## A238328.P4531456730971963104

`A308775(4*(n+1))`
-/

namespace A238328.P4531456730971963104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308775 (4 * (n + 1))

end

end A238328.P4531456730971963104

namespace A238328

/-- `A308775(4*(n+1))` -/
def P4531456730971963104.Spec : Prop :=
  ∀ n, P4531456730971963104.a n = A238328 (n + 1)

end A238328

/-!
# A238329: Fibonacci numbers that have no prime factors of the form 4k+1.

The programs for A238329, there is no canonical definition to state claims against.
-/

/-! ## A238329.P12903308927739949846

`A000045(eq[96, lcm(96, n)])`
-/

namespace A238329.P12903308927739949846
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  96

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 96 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A238329.P12903308927739949846

/-! ## A238329.P3711497109273861379

`A079977(lcm(2, ∑[2^floor(n/2)]))`
-/

namespace A238329.P3711497109273861379
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079977 (Int.lcm 2 (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)))

end

end A238329.P3711497109273861379

/-! ## A238329.P926525855357661415

`A053602(A060482(n+1))`
-/

namespace A238329.P926525855357661415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 (A060482 (n + 1)).toNat

end

end A238329.P926525855357661415

/-! ## A238329.P616294881877113415

`A103609(A063759(n+1))`
-/

namespace A238329.P616294881877113415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (A063759 (n + 1)).toNat

end

end A238329.P616294881877113415

/-! ## A238329.P6566023779586878187

`A163227(A052955(n+1))`
-/

namespace A238329.P6566023779586878187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163227 (A052955 (n + 1)).toNat

end

end A238329.P6566023779586878187

/-!
# A238330: Numbers n such that rad(sigma(n)) = 2*rad(n), where the "radical" of n, rad(n), is A007947 and sigma(n) is the sum of the divisors of n.

The programs for A238330, there is no canonical definition to state claims against.
-/

/-! ## A238330.P2452109155269798156

`∩[floor(A027598(n+1)/2), A336554(n+1)]`
-/

namespace A238330.P2452109155269798156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A027598 (n + 1) : ℚ) / 2⌋

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336554 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238330.P2452109155269798156

/-! ## A238330.P5631207699496103250

`∩[A015706(n+1), A332208(n+1)]`
-/

namespace A238330.P5631207699496103250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015706 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332208 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238330.P5631207699496103250

/-! ## A238330.P17631757159580075849

`∩[A332208(n+1), A336554(n+1)]`
-/

namespace A238330.P17631757159580075849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332208 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336554 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238330.P17631757159580075849

/-! ## A238330.P1700511168337809650

`∩[A332208(n+1), A387159(n+1)]`
-/

namespace A238330.P1700511168337809650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332208 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387159 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238330.P1700511168337809650

/-!
# A238331: The prime(n)-th prime number ending in prime(n), or 0 if none exists.

The programs for A238331, there is no canonical definition to state claims against.
-/

/-! ## A238331.P4394184996297058135

`A330979(A325145(n+1))%A113711(A396814(2*n+3))`
-/

namespace A238331.P4394184996297058135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A330979 (A325145 (n + 1)).toNat) (A113711 (A396814 (2 * n + 3)).toNat)

end

end A238331.P4394184996297058135

/-!
# A238332: Primes whose digits, after the first, form a nonprime number not occurring earlier.

The programs for A238332, there is no canonical definition to state claims against.
-/

/-! ## A238332.P6413484296111483684

`A062584(∩[A032664(n+1), A140209(n+1)])`
-/

namespace A238332.P6413484296111483684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032664 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140209 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062584 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A238332.P6413484296111483684

/-! ## A238332.P10941119148916792666

`p?[lcm(A062584(n), A321485(n))]`
-/

namespace A238332.P10941119148916792666
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A062584 n) (A321485 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A238332.P10941119148916792666

/-! ## A238332.P18044426294602080867

`A321485(C(A238333(n+1), A061827(n+1)))`
-/

namespace A238332.P18044426294602080867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321485 (Nat.choose (A238333 (n + 1)).toNat (A061827 (n + 1)).toNat)

end

end A238332.P18044426294602080867

/-! ## A238332.P10928473235349673159

`A089754(A238333(n+1))`
-/

namespace A238332.P10928473235349673159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089754 (A238333 (n + 1)).toNat

end

end A238332.P10928473235349673159

/-!
# A238333: The nonprime numbers formed from the primes in A238332.

The programs for A238333, there is no canonical definition to state claims against.
-/

/-! ## A238333.P17611333815597554727

`A217657(A238332(n+1))`
-/

namespace A238333.P17611333815597554727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217657 (A238332 (n + 1)).toNat

end

end A238333.P17611333815597554727

/-! ## A238333.P14041379562400790759

`eq[1, A047813(A062584(n)-n)]`
-/

namespace A238333.P14041379562400790759
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047813 (A062584 n - (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A238333.P14041379562400790759

/-! ## A238333.P8420603220606533006

`eq[1, A092196(A062584(n)-n)]`
-/

namespace A238333.P8420603220606533006
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092196 (A062584 n - (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A238333.P8420603220606533006

/-! ## A238333.P667621368331304361

`∩[A032664(n+1), A140209(n+1)]`
-/

namespace A238333.P667621368331304361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032664 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140209 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238333.P667621368331304361

/-! ## A238333.P10699046848464836223

`∩[A032664(n+1), A347262(n+1)]`
-/

namespace A238333.P10699046848464836223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032664 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347262 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238333.P10699046848464836223

/-!
# A238334: Squares that do not contain a shorter substring that is a square.

The programs for A238334, there is no canonical definition to state claims against.
-/

/-! ## A238334.P9178291887083931912

`A238335(1+n)²`
-/

namespace A238334.P9178291887083931912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238335 (1 + n) ^ 2

end

end A238334.P9178291887083931912

/-! ## A238334.P12850839551313965703

`A238335(n+1)^2`
-/

namespace A238334.P12850839551313965703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238335 (n + 1) ^ 2

end

end A238334.P12850839551313965703

/-! ## A238334.P7334307422119429583

`A238335(A008620(3*n))*A238335(n+1)`
-/

namespace A238334.P7334307422119429583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238335 (A008620 (3 * n)).toNat * A238335 (n + 1)

end

end A238334.P7334307422119429583

/-! ## A238334.P5439603117356450663

`eq[1, A219032(n)]²`
-/

namespace A238334.P5439603117356450663
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219032 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2

end

end A238334.P5439603117356450663

/-! ## A238334.P13000382823405552341

`A000290(A238335(n+1))`
-/

namespace A238334.P13000382823405552341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A238335 (n + 1)).toNat

end

end A238334.P13000382823405552341

/-! ## A238334.P97838177149362037

`lt[A219032(A219032(n)²), 2]²`
-/

namespace A238334.P97838177149362037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219032 (A219032 n ^ 2).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n ^ 2

end

end A238334.P97838177149362037

/-!
# A238335: Square roots of numbers in A238334.

The programs for A238335, there is no canonical definition to state claims against.
-/

/-! ## A238335.P14056139818243043280

`sqrt(A238334(1+n))`
-/

namespace A238335.P14056139818243043280
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A238334 (1 + n) : ℝ)

end

end A238335.P14056139818243043280

/-! ## A238335.P18258938686940899177

`A238334(n+1)^(1/2)`
-/

namespace A238335.P18258938686940899177
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A238334 (n + 1) : ℝ) ^ ((1 : ℚ) / 2 : ℝ)

end

end A238335.P18258938686940899177

/-! ## A238335.P789958828082819120

`root(A238334(2*n+1-n), 2)`
-/

namespace A238335.P789958828082819120
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A238334 (2 * n + 1 - n) : ℝ) ^ (1 / (2 : ℝ))

end

end A238335.P789958828082819120

/-! ## A238335.P16132759563365042650

`eq[1, A219032(n)]`
-/

namespace A238335.P16132759563365042650
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219032 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A238335.P16132759563365042650

/-! ## A238335.P6256360630535577133

`lt[A235596(A219032(n)+1), 1]`
-/

namespace A238335.P6256360630535577133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235596 (A219032 n + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A238335.P6256360630535577133

/-!
# A238336: The first row of Pascal's triangle having exactly n distinct squarefree numbers, or -1 if no such row exists.

The programs for A238336, there is no canonical definition to state claims against.
-/

/-! ## A238336.P1965430385895205977

`fo[A238337(n)-1]`
-/

namespace A238336.P1965430385895205977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238337 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A238336.P1965430385895205977

/-!
# A238337: Number of distinct squarefree numbers in row n of Pascal's triangle.

The programs for A238337, there is no canonical definition to state claims against.
-/

/-! ## A238337.P1481042319903586256

`ceil(A048276(n)/2)`
-/

namespace A238337.P1481042319903586256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A048276 n : ℚ) / 2⌉

end

end A238337.P1481042319903586256

/-! ## A238337.P17648249487541972103

`floor((n-A048277(n))/2)+1`
-/

namespace A238337.P17648249487541972103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) - A048277 n : ℚ) / 2⌋ + 1

end

end A238337.P17648249487541972103

/-! ## A238337.P2464293811275252257

`A110654(A048276(n))`
-/

namespace A238337.P2464293811275252257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A048276 n).toNat

end

end A238337.P2464293811275252257

/-! ## A238337.P8162628866318917862

`A004526(A048276(n)+1)`
-/

namespace A238337.P8162628866318917862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A048276 n + 1).toNat

end

end A238337.P8162628866318917862

/-! ## A238337.P252442440947931234

`A123108(A048276(n)+1)`
-/

namespace A238337.P252442440947931234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A048276 n + 1).toNat

end

end A238337.P252442440947931234

/-! ## A238337.P10384442656654942087

`A008619(A048276(n)-1)`
-/

namespace A238337.P10384442656654942087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A048276 n - 1).toNat

end

end A238337.P10384442656654942087

/-! ## A238337.P14827801062964133500

`A008619(n)-A064460(n)`
-/

namespace A238337.P14827801062964133500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n - A064460 n

end

end A238337.P14827801062964133500

/-! ## A238337.P9633045794566274472

`A004526(n)+1-A064460(n)`
-/

namespace A238337.P9633045794566274472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n + (1 - A064460 n)

end

end A238337.P9633045794566274472

/-! ## A238337.P5200262999131974182

`∑[A091337(n+1)²]-A064460(n)`
-/

namespace A238337.P5200262999131974182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091337 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A064460 n

end

end A238337.P5200262999131974182

/-! ## A238337.P8731655209142502292

`∑[A057596(a(n-1))]-A064460(n)` with `a(0)=1`
-/

namespace A238337.P8731655209142502292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A057596 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A064460 n

end

end A238337.P8731655209142502292

/-!
# A238339: Square number array read by ascending antidiagonals: T(1,k) = 2*k + 1, and T(n,k) = (2*n^(k+1)-n-1)/(n-1) otherwise.

The programs for A238339, the canonical program `A238339.P7100770101169066220` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238339 has offset 0).

The definition of A238339 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4822 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A238339.P7100770101169066220

`or(1, T(n-2,k-1)+T(n-1,k)+(col(n)-row(n))*(T(n-2,k-1)-T(n-1,k-1)))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238339

/-- `or(1, T(n-2,k-1)+T(n-1,k)+(col(n)-row(n))*(T(n-2,k-1)-T(n-1,k-1)))` -/
def P7100770101169066220.Spec : Prop :=
  ∀ n, P7100770101169066220.a n = A238339 n

theorem P7100770101169066220.correct : P7100770101169066220.Spec := by
  intro n
  simp only [A238339]

end A238339

/-! ## A238339.P7451572473674999832

`2*A055129(A122797(1+n))-1`
-/

namespace A238339.P7451572473674999832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A055129 (A122797 (1 + n)).toNat - 1

end

end A238339.P7451572473674999832

namespace A238339

/-- `2*A055129(A122797(1+n))-1` -/
def P7451572473674999832.Spec : Prop :=
  ∀ n, P7451572473674999832.a n = A238339 n

end A238339

/-! ## A238339.P12463153529131755578

`1+2*A228275(A061579(n))`
-/

namespace A238339.P12463153529131755578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A228275 (A061579 n).toNat

end

end A238339.P12463153529131755578

namespace A238339

/-- `1+2*A228275(A061579(n))` -/
def P12463153529131755578.Spec : Prop :=
  ∀ n, P12463153529131755578.a n = A238339 n

end A238339

/-! ## A238339.P15417810132928069541

`A067066(1+n)-A095884(n+1)`
-/

namespace A238339.P15417810132928069541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067066 (1 + n) - A095884 (n + 1)

end

end A238339.P15417810132928069541

namespace A238339

/-- `A067066(1+n)-A095884(n+1)` -/
def P15417810132928069541.Spec : Prop :=
  ∀ n, P15417810132928069541.a n = A238339 n

end A238339

/-! ## A238339.P6998931075069415968

`2*A104881(n)-1`
-/

namespace A238339.P6998931075069415968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A104881 n - 1

end

end A238339.P6998931075069415968

namespace A238339

/-- `2*A104881(n)-1` -/
def P6998931075069415968.Spec : Prop :=
  ∀ n, P6998931075069415968.a n = A238339 n

end A238339

/-! ## A238339.P12166779530043644953

`A004273(A104881(n))`
-/

namespace A238339.P12166779530043644953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A104881 n).toNat

end

end A238339.P12166779530043644953

namespace A238339

/-- `A004273(A104881(n))` -/
def P12166779530043644953.Spec : Prop :=
  ∀ n, P12166779530043644953.a n = A238339 n

end A238339

/-! ## A238339.P17588522590755369510

`A005408(A104881(n)-1)`
-/

namespace A238339.P17588522590755369510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A104881 n - 1).toNat

end

end A238339.P17588522590755369510

namespace A238339

/-- `A005408(A104881(n)-1)` -/
def P17588522590755369510.Spec : Prop :=
  ∀ n, P17588522590755369510.a n = A238339 n

end A238339

/-! ## A238339.P3860470295697745232

`A005843(A104881(n)-1)+1`
-/

namespace A238339.P3860470295697745232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A104881 n - 1).toNat + 1

end

end A238339.P3860470295697745232

namespace A238339

/-- `A005843(A104881(n)-1)+1` -/
def P3860470295697745232.Spec : Prop :=
  ∀ n, P3860470295697745232.a n = A238339 n

end A238339

/-!
# A238340: Number of partitions of 4n into 4 parts.

The programs for A238340, the canonical program `A238340.P10150426947753049133` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238340 has offset 1).

The definition of A238340 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A238340.P1639702756326627856

`ogf((1+2x+3x^2+2x^3)/(1-3x+3x^2-2x^3+3x^4-3x^5+x^6))`
-/

namespace A238340.P1639702756326627856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 3, 2] [1, -3, 3, -2, 3, -3, 1] n

end

end A238340.P1639702756326627856

namespace A238340

/-- `ogf((1+2x+3x^2+2x^3)/(1-3x+3x^2-2x^3+3x^4-3x^5+x^6))` -/
def P1639702756326627856.Spec : Prop :=
  ∀ n, P1639702756326627856.a n = A238340 (n + 1)

end A238340

/-! ## A238340.P10150426947753049133

`round(((4*(n+1))^3+3*(4*(n+1))²)/144)`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238340

/-- `round(((4*(n+1))^3+3*(4*(n+1))²)/144)` -/
def P10150426947753049133.Spec : Prop :=
  ∀ n, P10150426947753049133.a n = A238340 (n + 1)

theorem P10150426947753049133.correct : P10150426947753049133.Spec := by
  intro n
  simp only [A238340, Nat.add_sub_cancel]

end A238340

/-! ## A238340.P13692697074600507663

`∑[∑[a(n-3)+8]]` with `a(0)=1, a(1)=3, a(2)=6`
-/

namespace A238340.P13692697074600507663
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 6] fun n f2 =>
  f2 (n - 3) + 8

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238340.P13692697074600507663

namespace A238340

/-- `∑[∑[a(n-3)+8]]` -/
def P13692697074600507663.Spec : Prop :=
  ∀ n, (P13692697074600507663.a n : ℤ) = A238340 (n + 1)

end A238340

/-! ## A238340.P5121345840299212863

`∑[∑[∑[floor(a(n-3))]]]` with `a(0)=1, a(1)=2, a(2)=3, a(3)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A238340.P5121345840299212863
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 3, 3] fun n f3 =>
  f3 (n - 3)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238340.P5121345840299212863

namespace A238340

/-- `∑[∑[∑[floor(a(n-3))]]]` -/
def P5121345840299212863.Spec : Prop :=
  ∀ n, (P5121345840299212863.a n : ℤ) = A238340 (n + 1)

end A238340

/-! ## A238340.P10846462392893304041

`∑[∑[∑[gcd(2, n%3)]-1+n]]`
-/

namespace A238340.P10846462392893304041
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (n % 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ) - 1 + (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238340.P10846462392893304041

namespace A238340

/-- `∑[∑[∑[gcd(2, n%3)]-1+n]]` -/
def P10846462392893304041.Spec : Prop :=
  ∀ n, P10846462392893304041.a n = A238340 (n + 1)

end A238340

/-! ## A238340.P14718149043213279945

`and(∑[round((4*n+3)²/12)], -1)`
-/

namespace A238340.P14718149043213279945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((4 * n + 3) ^ 2 : ℚ) / 12)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (∑ j ∈ Finset.range (n + 1), f1 j) (-1)

end

end A238340.P14718149043213279945

namespace A238340

/-- `and(∑[round((4*n+3)²/12)], -1)` -/
def P14718149043213279945.Spec : Prop :=
  ∀ n, P14718149043213279945.a n = A238340 (n + 1)

end A238340

/-! ## A238340.P2977904069166263104

`or(∑[round((4*n+3)²/12)], char[n^14])`
-/

namespace A238340.P2977904069166263104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((4 * n + 3) ^ 2 : ℚ) / 12)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 14

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (∑ j ∈ Finset.range (n + 1), f1 j) ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A238340.P2977904069166263104

namespace A238340

/-- `or(∑[round((4*n+3)²/12)], char[n^14])` -/
def P2977904069166263104.Spec : Prop :=
  ∀ n, P2977904069166263104.a n = A238340 (n + 1)

end A238340

/-! ## A238340.P89830828384217382

`∑[A238705(n+1)]`
-/

namespace A238340.P89830828384217382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238705 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238340.P89830828384217382

namespace A238340

/-- `∑[A238705(n+1)]` -/
def P89830828384217382.Spec : Prop :=
  ∀ n, P89830828384217382.a n = A238340 (n + 1)

end A238340

/-! ## A238340.P4250012093583350767

`A051462(n)+n²`
-/

namespace A238340.P4250012093583350767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051462 n + (n ^ 2 : ℤ)

end

end A238340.P4250012093583350767

namespace A238340

/-- `A051462(n)+n²` -/
def P4250012093583350767.Spec : Prop :=
  ∀ n, P4250012093583350767.a n = A238340 (n + 1)

end A238340

/-! ## A238340.P14413902928716224721

`∑[∑[A047400(n+1)]]`
-/

namespace A238340.P14413902928716224721
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047400 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238340.P14413902928716224721

namespace A238340

/-- `∑[∑[A047400(n+1)]]` -/
def P14413902928716224721.Spec : Prop :=
  ∀ n, P14413902928716224721.a n = A238340 (n + 1)

end A238340

/-! ## A238340.P6483885435389996157

`∑[A115285(n)]+n²`
-/

namespace A238340.P6483885435389996157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115285 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n ^ 2 : ℤ)

end

end A238340.P6483885435389996157

namespace A238340

/-- `∑[A115285(n)]+n²` -/
def P6483885435389996157.Spec : Prop :=
  ∀ n, P6483885435389996157.a n = A238340 (n + 1)

end A238340

/-! ## A238340.P1141040622298172226

`∑[A000212(n)+(n+1)²]`
-/

namespace A238340.P1141040622298172226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000212 n + ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238340.P1141040622298172226

namespace A238340

/-- `∑[A000212(n)+(n+1)²]` -/
def P1141040622298172226.Spec : Prop :=
  ∀ n, P1141040622298172226.a n = A238340 (n + 1)

end A238340

/-! ## A238340.P6173454593360474273

`A181286(n)+∑[(n+1)²]`
-/

namespace A238340.P6173454593360474273
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181286 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A238340.P6173454593360474273

namespace A238340

/-- `A181286(n)+∑[(n+1)²]` -/
def P6173454593360474273.Spec : Prop :=
  ∀ n, P6173454593360474273.a n = A238340 (n + 1)

end A238340

/-! ## A238340.P10680050974766839078

`∑[A256320(n)]+(n+1)²`
-/

namespace A238340.P10680050974766839078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256320 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ((n + 1) ^ 2 : ℤ)

end

end A238340.P10680050974766839078

namespace A238340

/-- `∑[A256320(n)]+(n+1)²` -/
def P10680050974766839078.Spec : Prop :=
  ∀ n, P10680050974766839078.a n = A238340 (n + 1)

end A238340

/-! ## A238340.P16163490745367345662

`A238328(n+1)/(4*(n+1))`
-/

namespace A238340.P16163490745367345662
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A238328 (n + 1) : ℚ) / (4 * (n + 1) : ℚ)

end

end A238340.P16163490745367345662

namespace A238340

/-- `A238328(n+1)/(4*(n+1))` -/
def P16163490745367345662.Spec : Prop :=
  ∀ n, P16163490745367345662.a n = (A238340 (n + 1) : ℚ)

end A238340

/-! ## A238340.P1623686690257177189

`A212982(n)+A000601(n)`
-/

namespace A238340.P1623686690257177189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212982 n + A000601 n

end

end A238340.P1623686690257177189

namespace A238340

/-- `A212982(n)+A000601(n)` -/
def P1623686690257177189.Spec : Prop :=
  ∀ n, P1623686690257177189.a n = A238340 (n + 1)

end A238340

/-! ## A238340.P4150678289214285066

`A212973(n)+A060999(n)`
-/

namespace A238340.P4150678289214285066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212973 n + A060999 n

end

end A238340.P4150678289214285066

namespace A238340

/-- `A212973(n)+A060999(n)` -/
def P4150678289214285066.Spec : Prop :=
  ∀ n, P4150678289214285066.a n = A238340 (n + 1)

end A238340

/-! ## A238340.P11814191034977095490

`A212983(n)+A181120(n)`
-/

namespace A238340.P11814191034977095490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212983 n + A181120 n

end

end A238340.P11814191034977095490

namespace A238340

/-- `A212983(n)+A181120(n)` -/
def P11814191034977095490.Spec : Prop :=
  ∀ n, P11814191034977095490.a n = A238340 (n + 1)

end A238340

/-! ## A238340.P10099034998118003967

`A256539(n)-A256316(n)`
-/

namespace A238340.P10099034998118003967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256539 n - A256316 n

end

end A238340.P10099034998118003967

namespace A238340

/-- `A256539(n)-A256316(n)` -/
def P10099034998118003967.Spec : Prop :=
  ∀ n, P10099034998118003967.a n = A238340 (n + 1)

end A238340

/-! ## A238340.P11050959780964741787

`A211004(n+1)+A001860(n)`
-/

namespace A238340.P11050959780964741787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211004 (n + 1) + A001860 n

end

end A238340.P11050959780964741787

namespace A238340

/-- `A211004(n+1)+A001860(n)` -/
def P11050959780964741787.Spec : Prop :=
  ∀ n, P11050959780964741787.a n = A238340 (n + 1)

end A238340

/-!
# A238341: Triangle T(n,k) read by rows: T(n,k) is the number of compositions of n with exactly k occurrences of the largest part, n>=0, 0<=k<=n.

The programs for A238341, there is no canonical definition to state claims against.
-/

/-! ## A238341.P12309730809851512324

`A296186(A244530(n+1))%20`
-/

namespace A238341.P12309730809851512324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A296186 (A244530 (n + 1)).toNat) 20

end

end A238341.P12309730809851512324

/-! ## A238341.P13552085561297824060

`A103298(A277031(n))-A002262(A238123(n))`
-/

namespace A238341.P13552085561297824060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103298 (A277031 n).toNat - A002262 (A238123 n).toNat

end

end A238341.P13552085561297824060

/-! ## A238341.P5200926039111060080

`A242451(n)-A056557(A184955(n))`
-/

namespace A238341.P5200926039111060080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242451 n - A056557 (A184955 n).toNat

end

end A238341.P5200926039111060080

/-! ## A238341.P7535250339618057254

`A159918(A242447(n)^A003992(n))`
-/

namespace A238341.P7535250339618057254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159918 (SequenceMachineLib.roundAway ((A242447 n : ℚ) ^ (A003992 n : ℤ))).toNat

end

end A238341.P7535250339618057254

/-! ## A238341.P10174536075450318675

`A333596(A277031(n))`
-/

namespace A238341.P10174536075450318675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333596 (A277031 n).toNat

end

end A238341.P10174536075450318675

/-!
# A238342: Triangle T(n,k) read by rows: T(n,k) is the number of compositions of n with exactly k occurrences of the smallest part, n>=0, 0<=k<=n.

The programs for A238342, there is no canonical definition to state claims against.
-/

/-! ## A238342.P7177957442059886487

`A135551(A080038(n+1)^A331332(n))`
-/

namespace A238342.P7177957442059886487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135551 (SequenceMachineLib.roundAway ((A080038 (n + 1) : ℚ) ^ (A331332 n : ℤ))).toNat

end

end A238342.P7177957442059886487

/-! ## A238342.P14360046020191158196

`∑{e}[A047073(A271423(n)), #]`
-/

namespace A238342.P14360046020191158196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047073 (A271423 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A238342.P14360046020191158196

/-! ## A238342.P14832825359548972898

`A084556(A001095(A242447(n))²)`
-/

namespace A238342.P14832825359548972898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084556 (A001095 (A242447 n).toNat ^ 2).toNat

end

end A238342.P14832825359548972898

/-! ## A238342.P17324893503990608345

`A242447(n)+A056557(A184955(n))`
-/

namespace A238342.P17324893503990608345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242447 n + A056557 (A184955 n).toNat

end

end A238342.P17324893503990608345

/-! ## A238342.P7432145205958331901

`A318921(A185284(2*(n+2)))+A242447(n)`
-/

namespace A238342.P7432145205958331901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318921 (A185284 (2 * (n + 2))).toNat + A242447 n

end

end A238342.P7432145205958331901

/-!
# A238343: Triangle T(n,k) read by rows: T(n,k) is the number of compositions of n with k descents, n>=0, 0<=k<=n.

The programs for A238343, there is no canonical definition to state claims against.
-/

/-! ## A238343.P11196727831472707244

`A259479(A055645(n)%A160927(n+1))`
-/

namespace A238343.P11196727831472707244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259479 (Int.tmod (A055645 n) (A160927 (n + 1))).toNat

end

end A238343.P11196727831472707244

/-! ## A238343.P659326833042224929

`A259479(n)+A232580(A283666(n+1))`
-/

namespace A238343.P659326833042224929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259479 n + A232580 (A283666 (n + 1)).toNat

end

end A238343.P659326833042224929

/-! ## A238343.P2015823778497233775

`A259479(n^(val(n+1, 17)+1))`
-/

namespace A238343.P2015823778497233775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259479 (n ^ (SequenceMachineLib.valuation (n + 1) 17 + 1))

end

end A238343.P2015823778497233775

/-!
# A238344: Irregular triangle T(n,k) read by rows: T(n,k) is the number of compositions of n with k descents, n>=0, 0<=k<=floor(n/3).

The programs for A238344, there is no canonical definition to state claims against.
-/

/-! ## A238344.P10509112103511734104

`A238343(lt[0, A238343(n)])`
-/

namespace A238344.P10509112103511734104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238343 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238343 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A238344.P10509112103511734104

/-! ## A238344.P9283274545491685987

`filter[A238343(n), A057427(#)]`
-/

namespace A238344.P9283274545491685987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238343 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A057427 (f1 j).toNat = 1) n)

end

end A238344.P9283274545491685987

/-!
# A238345: Triangle T(n,k) read by rows: T(n,k) is the number of compositions of n where the k-th part is the first occurrence of a largest part, n>=1, 1<=k<=n.

The programs for A238345, there is no canonical definition to state claims against.
-/

/-! ## A238345.P13033441889551165215

`A143361(n+1)-A020985(A207682(n+1)²)`
-/

namespace A238345.P13033441889551165215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143361 (n + 1) - A020985 (A207682 (n + 1) ^ 2).toNat

end

end A238345.P13033441889551165215

/-! ## A238345.P12667897797424162938

`A320003(3^A143361(n+1))`
-/

namespace A238345.P12667897797424162938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320003 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A143361 (n + 1) : ℤ))).toNat

end

end A238345.P12667897797424162938

/-!
# A238346: Triangle T(n,k) read by rows: T(n,k) is the number of compositions of n where the k-th part is the last occurrence of a largest part, n>=1, 1<=k<=n.

The programs for A238346, there is no canonical definition to state claims against.
-/

/-! ## A238346.P13235434510464366808

`A130259(A078122(n+1))`
-/

namespace A238346.P13235434510464366808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130259 (A078122 (n + 1)).toNat

end

end A238346.P13235434510464366808

/-! ## A238346.P11443860370700516702

`A000193(2*A078122(n+1))`
-/

namespace A238346.P11443860370700516702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000193 (2 * A078122 (n + 1)).toNat

end

end A238346.P11443860370700516702

/-! ## A238346.P11838310025108991900

`A057526(lcm(2, A078122(n+1)))`
-/

namespace A238346.P11838310025108991900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057526 (Int.lcm 2 (A078122 (n + 1)))

end

end A238346.P11838310025108991900

/-!
# A238347: Triangle T(n,k) read by rows: T(n,k) is the number of compositions of n where the k-th part is the first occurrence of a smallest part, n>=1, 1<=k<=n.

The programs for A238347, there is no canonical definition to state claims against.
-/

/-! ## A238347.P8702351614751776233

`round(A133545(n+1)/A133568(n+1))`
-/

namespace A238347.P8702351614751776233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A133545 (n + 1) : ℚ) / (A133568 (n + 1) : ℚ))

end

end A238347.P8702351614751776233

/-!
# A238348: Triangle T(n,k) read by rows: T(n,k) is the number of compositions of n where the k-th part is the last occurrence of a smallest part, n>=1, 1<=k<=n.

The programs for A238348, there is no canonical definition to state claims against.
-/

/-! ## A238348.P935831216306862751

`A139465(A319076(n))`
-/

namespace A238348.P935831216306862751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139465 (A319076 n).toNat

end

end A238348.P935831216306862751

/-! ## A238348.P8146988899732286357

`A296658(A139621(n+1))`
-/

namespace A238348.P8146988899732286357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296658 (A139621 (n + 1)).toNat

end

end A238348.P8146988899732286357

/-! ## A238348.P2806401592712925714

`A252736(lcm(9, A128264(n+1)))`
-/

namespace A238348.P2806401592712925714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252736 (Int.lcm 9 (A128264 (n + 1)))

end

end A238348.P2806401592712925714

/-! ## A238348.P14208695804083783329

`A347643(∏{p}[A091598(n), A254685(#)])`
-/

namespace A238348.P14208695804083783329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091598 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347643 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, A254685 p).toNat

end

end A238348.P14208695804083783329

/-! ## A238348.P15308880825252504327

`A126235(A275421(n+1)+A049020(n))`
-/

namespace A238348.P15308880825252504327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126235 (A275421 (n + 1) + A049020 n).toNat

end

end A238348.P15308880825252504327

/-!
# A238349: Triangle T(n,k) read by rows: T(n,k) is the number of compositions of n with k parts p at position p (fixed points), n>=0, 0<=k<=n.

The programs for A238349, there is no canonical definition to state claims against.
-/

/-! ## A238349.P9301873029165813348

`A025427(A318392(n+1)+A241424(n+5))`
-/

namespace A238349.P9301873029165813348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025427 (A318392 (n + 1) + A241424 (n + 5)).toNat

end

end A238349.P9301873029165813348

/-! ## A238349.P11485110852650350206

`A195470(A093574(n+2))`
-/

namespace A238349.P11485110852650350206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195470 (A093574 (n + 2)).toNat

end

end A238349.P11485110852650350206

/-! ## A238349.P4710179809932210940

`A342689(A036561(n))+A083928(n)`
-/

namespace A238349.P4710179809932210940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342689 (A036561 n).toNat + A083928 n

end

end A238349.P4710179809932210940

/-! ## A238349.P9278116232623101247

`A210391(gcd(A004531(n), A077168(n)))`
-/

namespace A238349.P9278116232623101247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210391 (Int.gcd (A004531 n) (A077168 n))

end

end A238349.P9278116232623101247

/-! ## A238349.P6066573304961384452

`A096493(A299289(n)+A103294(3*n+2))`
-/

namespace A238349.P6066573304961384452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096493 (A299289 n + A103294 (3 * n + 2)).toNat

end

end A238349.P6066573304961384452

/-!
# A238350: Triangle T(n,k) read by rows: T(n,k) is the number of compositions of n with k parts p at position p (fixed points), n>=0, 0<=k<=A003056(n).

The programs for A238350, there is no canonical definition to state claims against.
-/

/-! ## A238350.P11261619368688802225

`A238349(lt[A094536(n), A286783(n+1)])`
-/

namespace A238350.P11261619368688802225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094536 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286783 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238349 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A238350.P11261619368688802225

/-! ## A238350.P5856334890944670140

`gcd(A000607(n), A004247(A099213(n)))`
-/

namespace A238350.P5856334890944670140
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000607 n) (A004247 (A099213 n).toNat)

end

end A238350.P5856334890944670140

/-! ## A238350.P7610724403527506093

`A347610(n*A233427(2*(n+2)))`
-/

namespace A238350.P7610724403527506093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347610 ((n : ℤ) * A233427 (2 * (n + 2))).toNat

end

end A238350.P7610724403527506093

/-! ## A238350.P2812101335146861031

`gcd(A046676(n), A046978(A018921(n)))`
-/

namespace A238350.P2812101335146861031
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A046676 n) (A046978 (A018921 n).toNat)

end

end A238350.P2812101335146861031

/-!
# A238351: Number of compositions p(1)+p(2)+...+p(k) = n such that for no part p(i) = i (compositions without fixed points).

The programs for A238351, there is no canonical definition to state claims against.
-/

/-! ## A238351.P15474872865535818176

`A238350(∑[A123578(n)])`
-/

namespace A238351.P15474872865535818176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238350 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A238351.P15474872865535818176

/-! ## A238351.P18114223974754730106

`A011782(n)-A352875(n)`
-/

namespace A238351.P18114223974754730106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n - A352875 n

end

end A238351.P18114223974754730106

/-! ## A238351.P17085108709792553457

`A336269(n)+A336273(n)-A352875(n)`
-/

namespace A238351.P17085108709792553457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336269 n + (A336273 n - A352875 n)

end

end A238351.P17085108709792553457

/-! ## A238351.P14494642069764153042

`A238349(∑[n])`
-/

namespace A238351.P14494642069764153042
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238349 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A238351.P14494642069764153042

/-! ## A238351.P908604205003627761

`A344259(A357642(n))`
-/

namespace A238351.P908604205003627761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344259 (A357642 n).toNat

end

end A238351.P908604205003627761

/-!
# A238353: Triangle T(n,k) read by rows: T(n,k) is the number of partitions of n (as weakly ascending list of parts) with maximal ascent k, n >= 0, 0 <= k <= n.

The programs for A238353, there is no canonical definition to state claims against.
-/

/-! ## A238353.P241992485838572163

`A302777(A245062(n+1))+A212551(n)`
-/

namespace A238353.P241992485838572163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302777 (A245062 (n + 1)).toNat + A212551 n

end

end A238353.P241992485838572163

/-! ## A238353.P9836711258285329913

`A256910(A238130(n)^A137855(n+1))`
-/

namespace A238353.P9836711258285329913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256910 (SequenceMachineLib.roundAway ((A238130 n : ℚ) ^ (A137855 (n + 1) : ℤ))).toNat

end

end A238353.P9836711258285329913

/-! ## A238353.P7938240116223588734

`dr(A238130(n)^A007318(n)!)`
-/

namespace A238353.P7938240116223588734
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A238130 n ^ Nat.factorial (A007318 n).toNat)

end

end A238353.P7938240116223588734

/-! ## A238353.P5792876756630984267

`A306008(A215703(n+2))+char[∑[n]]`
-/

namespace A238353.P5792876756630984267
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306008 (A215703 (n + 2)).toNat + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A238353.P5792876756630984267

/-! ## A238353.P4336508252620906481

`∑{d}[A143620(n+1), gcd(A130556(2*n+5), #)]`
-/

namespace A238353.P4336508252620906481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143620 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, Int.gcd (A130556 (2 * n + 5)) (d : ℤ)

end

end A238353.P4336508252620906481

/-!
# A238354: Triangle T(n,k) read by rows: T(n,k) is the number of partitions of n (as weakly ascending list of parts) with minimal ascent k, n >= 0, 0 <= k <= n.

The programs for A238354, there is no canonical definition to state claims against.
-/

/-! ## A238354.P16417968295963843614

`round(A182631(A238128(n)²)^(5/7))`
-/

namespace A238354.P16417968295963843614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A182631 (A238128 n ^ 2).toNat : ℝ) ^ ((5 : ℚ) / 7 : ℝ))

end

end A238354.P16417968295963843614

/-! ## A238354.P13362885717588035235

`A285869(A182631(A238128(n)²))`
-/

namespace A238354.P13362885717588035235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285869 (A182631 (A238128 n ^ 2).toNat).toNat

end

end A238354.P13362885717588035235

/-! ## A238354.P17558263068329561676

`∑{d}[A182631(A238128(n)²), A062050(#)]`
-/

namespace A238354.P17558263068329561676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182631 (A238128 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A062050 d

end

end A238354.P17558263068329561676

/-! ## A238354.P4281086965920089357

`ceil(A182631(A238128(n)²)/A055642(n))`
-/

namespace A238354.P4281086965920089357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A182631 (A238128 n ^ 2).toNat : ℚ) / (A055642 n : ℚ)⌉

end

end A238354.P4281086965920089357

/-! ## A238354.P10638276586960203894

`and(A238128(n), A288728(A320139(3*n+2)))`
-/

namespace A238354.P10638276586960203894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A238128 n) (A288728 (A320139 (3 * n + 2)).toNat)

end

end A238354.P10638276586960203894

/-!
# A238355: Number of rooted maps of genus 5 containing n edges.

The programs for A238355, there is no canonical definition to state claims against.
-/

/-! ## A238355.P2535569291812253702

`A238396(eq[6, A214676(n+1)])`
-/

namespace A238355.P2535569291812253702
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214676 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238396 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A238355.P2535569291812253702

/-!
# A238361: Number of length n binary words that contain 111 but do not contain 000 (as contiguous subwords).

The programs for A238361, the canonical program `A238361.P733895843038041239` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238361 has offset 0).

The definition of A238361 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A238361.P18374646609083559787

`ogf((x^3+x^4+x^5)/(1-2x-x^2+x^3+2x^4+x^5))`
-/

namespace A238361.P18374646609083559787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 1, 1, 1] [1, -2, -1, 1, 2, 1] n

end

end A238361.P18374646609083559787

namespace A238361

/-- `ogf((x^3+x^4+x^5)/(1-2x-x^2+x^3+2x^4+x^5))` -/
def P18374646609083559787.Spec : Prop :=
  ∀ n, P18374646609083559787.a n = A238361 n

/-- Found by the tactic `generating_function`. -/
theorem P18374646609083559787.correct : P18374646609083559787.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238361, Nat.add_sub_cancel, A238361.P18374646609083559787.a, A238361.P733895843038041239.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A238361

/-! ## A238361.P733895843038041239

`2*a(n-1)+a(n-2)-a(n-3)-2*a(n-4)-a(n-5)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1, a(4)=3, a(5)=8`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238361

/-- `2*a(n-1)+a(n-2)-a(n-3)-2*a(n-4)-a(n-5)` -/
def P733895843038041239.Spec : Prop :=
  ∀ n, P733895843038041239.a n = A238361 n

theorem P733895843038041239.correct : P733895843038041239.Spec := by
  intro n
  simp only [A238361]

end A238361

/-! ## A238361.P10272224903268277949

`a(n-1)+A000073(n)+a(n-2)` with `a(0)=0, a(1)=0, a(2)=0`
-/

namespace A238361.P10272224903268277949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0] fun n a =>
  a (n - 1) + (A000073 n + a (n - 2))

end

end A238361.P10272224903268277949

namespace A238361

/-- `a(n-1)+A000073(n)+a(n-2)` -/
def P10272224903268277949.Spec : Prop :=
  ∀ n, P10272224903268277949.a n = A238361 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10272224903268277949.correct : P10272224903268277949.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238361] [A238361.P10272224903268277949.a, A238361.P733895843038041239.a] [A000073, A000073.P7141908421961241923.a]

end A238361

/-! ## A238361.P1609947512884920375

`A000073(n+3)-record[A006355(n)]`
-/

namespace A238361.P1609947512884920375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006355 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 (n + 3) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238361.P1609947512884920375

namespace A238361

/-- `A000073(n+3)-record[A006355(n)]` -/
def P1609947512884920375.Spec : Prop :=
  ∀ n, P1609947512884920375.a n = A238361 n

end A238361

/-! ## A238361.P376859000765707352

`A000073(n+3)-A128588(n+1)`
-/

namespace A238361.P376859000765707352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 (n + 3) - A128588 (n + 1)

end

end A238361.P376859000765707352

namespace A238361

/-- `A000073(n+3)-A128588(n+1)` -/
def P376859000765707352.Spec : Prop :=
  ∀ n, P376859000765707352.a n = A238361 n

end A238361

/-! ## A238361.P9933532225789094340

`A000100(n+1)-A212804(A028310(n))`
-/

namespace A238361.P9933532225789094340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000100 (n + 1) - A212804 (A028310 n).toNat

end

end A238361.P9933532225789094340

namespace A238361

/-- `A000100(n+1)-A212804(A028310(n))` -/
def P9933532225789094340.Spec : Prop :=
  ∀ n, P9933532225789094340.a n = A238361 n

end A238361

/-! ## A238361.P11594332579351669974

`A000073(n+3)-(A006355(n+1)+A006355(n))`
-/

namespace A238361.P11594332579351669974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 (n + 3) - (A006355 (n + 1) + A006355 n)

end

end A238361.P11594332579351669974

namespace A238361

/-- `A000073(n+3)-(A006355(n+1)+A006355(n))` -/
def P11594332579351669974.Spec : Prop :=
  ∀ n, P11594332579351669974.a n = A238361 n

end A238361

/-!
# A238362: Primes p such that A000120(p - 1) = A000120(p + 1) = 2^k for some k.

The programs for A238362, the canonical program `A238362.P12922951587572492693` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238362 has offset 1).

The definition of A238362 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 581 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A238362.P12922951587572492693

`p?[A000120(A000120(n)+1)*(8*n+3)]`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A238362

/-- `p?[A000120(A000120(n)+1)*(8*n+3)]` -/
def P12922951587572492693.Spec : Prop :=
  ∀ n, P12922951587572492693.a n = A238362 (n + 1)

theorem P12922951587572492693.correct : P12922951587572492693.Spec := by
  intro n
  simp only [A238362, Nat.add_sub_cancel]

end A238362

/-! ## A238362.P1529281879182039152

`p?[A043545(A000120(n))+A017101(n)]`
-/

namespace A238362.P1529281879182039152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043545 (A000120 n).toNat + A017101 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A238362.P1529281879182039152

namespace A238362

/-- `p?[A043545(A000120(n))+A017101(n)]` -/
def P1529281879182039152.Spec : Prop :=
  ∀ n, P1529281879182039152.a n = A238362 (n + 1)

end A238362

/-! ## A238362.P2365395352257589505

`p?[A017101(n)*A095955(A001316(n))]`
-/

namespace A238362.P2365395352257589505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017101 n * A095955 (A001316 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A238362.P2365395352257589505

namespace A238362

/-- `p?[A017101(n)*A095955(A001316(n))]` -/
def P2365395352257589505.Spec : Prop :=
  ∀ n, P2365395352257589505.a n = A238362 (n + 1)

end A238362

/-! ## A238362.P9517080043211770262

`p?[A000120(A000120(n))*A047470(n+1)]`
-/

namespace A238362.P9517080043211770262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A000120 n).toNat * A047470 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A238362.P9517080043211770262

namespace A238362

/-- `p?[A000120(A000120(n))*A047470(n+1)]` -/
def P9517080043211770262.Spec : Prop :=
  ∀ n, P9517080043211770262.a n = A238362 (n + 1)

end A238362

/-! ## A238362.P7298030236400705675

`p?[A000120(A000120(n))*A047417(n+1)]`
-/

namespace A238362.P7298030236400705675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A000120 n).toNat * A047417 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A238362.P7298030236400705675

namespace A238362

/-- `p?[A000120(A000120(n))*A047417(n+1)]` -/
def P7298030236400705675.Spec : Prop :=
  ∀ n, P7298030236400705675.a n = A238362 (n + 1)

end A238362

/-!
# A238363: Coefficients for the commutator for the logarithm of the derivative operator [log(D),x^n D^n]=d[(xD)!/(xD-n)!]/d(xD) expanded in the operators :xD:^k.

The programs for A238363, there is no canonical definition to state claims against.
-/

/-! ## A238363.P2399575266235302732

`T(T(n-1,k+1), T(n-1,k))+T(n-1,k-1)+(col(n)-row(n))*T(n-1,k)` with `a(0)=1`
-/

namespace A238363.P2399575266235302732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUp a n) + SequenceMachineLib.triUpLeft a n + ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ)) * SequenceMachineLib.triUp a n

end

end A238363.P2399575266235302732

/-! ## A238363.P430025861040462892

`A238385(comp[∑[n-1]])`
-/

namespace A238363.P430025861040462892
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238385 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A238363.P430025861040462892

/-! ## A238363.P1165613183823343536

`A078921(1+n)/col(n)!`
-/

namespace A238363.P1165613183823343536
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A078921 (1 + n) : ℚ) / (Nat.factorial (SequenceMachineLib.triCol n) : ℚ)

end

end A238363.P1165613183823343536

/-! ## A238363.P3321287910241335763

`A078921(n+1)/A233543(n)`
-/

namespace A238363.P3321287910241335763
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A078921 (n + 1) : ℚ) / (A233543 n : ℚ)

end

end A238363.P3321287910241335763

/-! ## A238363.P17928042970111066955

`A078921(n+1)/A002262(n)!`
-/

namespace A238363.P17928042970111066955
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A078921 (n + 1) : ℚ) / (Nat.factorial (A002262 n).toNat : ℚ)

end

end A238363.P17928042970111066955

/-! ## A238363.P2777391474848818324

`A078921(n+1)/A163351(n)!`
-/

namespace A238363.P2777391474848818324
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A078921 (n + 1) : ℚ) / (Nat.factorial (A163351 n).toNat : ℚ)

end

end A238363.P2777391474848818324

/-! ## A238363.P16033873290317283682

`A078921(n+1)/A000142(col(n))`
-/

namespace A238363.P16033873290317283682
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A078921 (n + 1) : ℚ) / (A000142 (SequenceMachineLib.triCol n) : ℚ)

end

end A238363.P16033873290317283682

/-! ## A238363.P16510600698903872348

`A074909(n)*A133942(A025581(n))`
-/

namespace A238363.P16510600698903872348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 n * A133942 (A025581 n).toNat

end

end A238363.P16510600698903872348

/-! ## A238363.P8036828457210070341

`A097807(n)*A111492(A038722(n+1))`
-/

namespace A238363.P8036828457210070341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097807 n * A111492 (A038722 (n + 1)).toNat

end

end A238363.P8036828457210070341

/-!
# A238364: Numbers n such that 9*n^2+3*n-1 and 9*n^2+3*n+1 are twin primes.

The programs for A238364, there is no canonical definition to state claims against.
-/

/-! ## A238364.P7781182879471069089

`∩[A088485(n+1), A008486(n)]/3`
-/

namespace A238364.P7781182879471069089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088485 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 n

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 3

end

end A238364.P7781182879471069089

/-! ## A238364.P15763376560652267550

`record[(n+1)/A082466(3*(n+1))]`
-/

namespace A238364.P15763376560652267550
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A082466 (3 * (n + 1)) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238364.P15763376560652267550

/-! ## A238364.P16021631413610802549

`record[A135997(A088485(n+1))]`
-/

namespace A238364.P16021631413610802549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135997 (A088485 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238364.P16021631413610802549

/-! ## A238364.P10678228287572441814

`A135997(∩[A088485(n+1), A008486(n)])`
-/

namespace A238364.P10678228287572441814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088485 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135997 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A238364.P10678228287572441814

/-! ## A238364.P10172023572407462636

`A002264(∩[A065033(3*n+2), A088485(n+1)])`
-/

namespace A238364.P10172023572407462636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (3 * n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088485 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A238364.P10172023572407462636

/-!
# A238365: Number of dots needed to express n as a Roman numeral in Braille.

The programs for A238365, there is no canonical definition to state claims against.
-/

/-! ## A238365.P6809255042271459039

`∑{digits}[A061493(n+1), A092196(A000079(#))]`
-/

namespace A238365.P6809255042271459039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061493 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A092196 (A000079 x).toNat).sum

end

end A238365.P6809255042271459039

/-! ## A238365.P9502734482276965418

`∑{digits}[A061493(1+n), A092196(A054842(#))]`
-/

namespace A238365.P9502734482276965418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061493 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A092196 (A054842 x).toNat).sum

end

end A238365.P9502734482276965418

/-! ## A238365.P4689039566583404098

`∑{digits}[A061493(1+n), A092196(A171559(#))]`
-/

namespace A238365.P4689039566583404098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061493 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A092196 (A171559 x).toNat).sum

end

end A238365.P4689039566583404098

/-! ## A238365.P2723965732363489032

`∑{digits}[A061493(n+1), A092196(A329562(#))]`
-/

namespace A238365.P2723965732363489032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061493 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A092196 (A329562 x).toNat).sum

end

end A238365.P2723965732363489032

/-! ## A238365.P11457232514749254464

`∑{digits}[A061493(n+1), A006968(A036788(#)+3)]`
-/

namespace A238365.P11457232514749254464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061493 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A006968 (A036788 x + 3).toNat).sum

end

end A238365.P11457232514749254464

/-! ## A238365.P11639526139893670169

`∑{digits}[A061493(n+1), A006968(A061493(#)+#)]`
-/

namespace A238365.P11639526139893670169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061493 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A006968 (A061493 x + (x : ℤ)).toNat).sum

end

end A238365.P11639526139893670169

/-! ## A238365.P3763212394792345168

`∑{digits}[A061493(n+1), A038722(A004526(#)+1)+1]`
-/

namespace A238365.P3763212394792345168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061493 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A038722 (A004526 x + 1).toNat + 1).sum

end

end A238365.P3763212394792345168

/-!
# A238366: a(n) = 5*a(n-2) + 2, a(0) = 1, a(1) = 2.

The programs for A238366, the canonical program `A238366.P14125249392801204914` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238366 has offset 0).

The definition of A238366 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*a(n-2)+2` (program `A238366.P14125249392801204914`, by `A238366.P14125249392801204914.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A238366.P8789306155432960771

`ogf((1+x)/(1-x-5x^2+5x^3))`
-/

namespace A238366.P8789306155432960771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -1, -5, 5] n

end

end A238366.P8789306155432960771

namespace A238366

/-- `ogf((1+x)/(1-x-5x^2+5x^3))` -/
def P8789306155432960771.Spec : Prop :=
  ∀ n, P8789306155432960771.a n = A238366 n

/-- Found by the tactic `generating_function`. -/
theorem P8789306155432960771.correct : P8789306155432960771.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238366, Nat.add_sub_cancel, A238366.P8789306155432960771.a, A238366.P14125249392801204914.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A238366

/-! ## A238366.P14125249392801204914

`5*a(n-2)+2` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238366

/-- `5*a(n-2)+2` -/
def P14125249392801204914.Spec : Prop :=
  ∀ n, (P14125249392801204914.a n : ℤ) = A238366 n

theorem P14125249392801204914.correct : P14125249392801204914.Spec := by
  intro n
  simp only [A238366]

end A238366

/-! ## A238366.P17232599831448960813

`∑{#}[n, A152717(C(n+1, 2)+#)]`
-/

namespace A238366.P17232599831448960813
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A152717 (Nat.choose (n + 1) 2 + k)

end

end A238366.P17232599831448960813

namespace A238366

/-- `∑{#}[n, A152717(C(n+1, 2)+#)]` -/
def P17232599831448960813.Spec : Prop :=
  ∀ n, P17232599831448960813.a n = A238366 n

end A238366

/-! ## A238366.P3321853125149228097

`∑[5^floor(n/2)]`
-/

namespace A238366.P3321853125149228097
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238366.P3321853125149228097

namespace A238366

/-- `∑[5^floor(n/2)]` -/
def P3321853125149228097.Spec : Prop :=
  ∀ n, P3321853125149228097.a n = (A238366 n : ℚ)

end A238366

/-! ## A238366.P2577999804700649930

`record[5*T(n-1,k-1)+2]` with `a(0)=1`
-/

namespace A238366.P2577999804700649930
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  5 * SequenceMachineLib.triUpLeft f1 n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238366.P2577999804700649930

namespace A238366

/-- `record[5*T(n-1,k-1)+2]` -/
def P2577999804700649930.Spec : Prop :=
  ∀ n, (P2577999804700649930.a n : ℤ) = A238366 n

end A238366

/-! ## A238366.P13368992497809788253

`record[2+5*T(n-1,k)]` with `a(0)=1, a(1)=1`
-/

namespace A238366.P13368992497809788253
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  2 + 5 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238366.P13368992497809788253

namespace A238366

/-- `record[2+5*T(n-1,k)]` -/
def P13368992497809788253.Spec : Prop :=
  ∀ n, (P13368992497809788253.a n : ℤ) = A238366 n

end A238366

/-! ## A238366.P3662172364308415503

`∑[5*a(n-2)]` with `a(0)=1, a(1)=1`
-/

namespace A238366.P3662172364308415503
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  5 * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238366.P3662172364308415503

namespace A238366

/-- `∑[5*a(n-2)]` -/
def P3662172364308415503.Spec : Prop :=
  ∀ n, (P3662172364308415503.a n : ℤ) = A238366 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3662172364308415503.correct : P3662172364308415503.Spec := by
  sequence_tactic Tactics.keepers_merged [A238366] [A238366.P3662172364308415503.f1, A238366.P3662172364308415503.a, A238366.P14125249392801204914.a] []

end A238366

/-! ## A238366.P15337724667455030376

`lcm(5, a(n-2))+2` with `a(0)=1, a(1)=2`
-/

namespace A238366.P15337724667455030376
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  Nat.lcm 5 (a (n - 2)) + 2

end

end A238366.P15337724667455030376

namespace A238366

/-- `lcm(5, a(n-2))+2` -/
def P15337724667455030376.Spec : Prop :=
  ∀ n, (P15337724667455030376.a n : ℤ) = A238366 n

end A238366

/-! ## A238366.P13497437080926669402

`7-5*(1-a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A238366.P13497437080926669402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  7 - 5 * (1 - a (n - 2))

end

end A238366.P13497437080926669402

namespace A238366

/-- `7-5*(1-a(n-2))` -/
def P13497437080926669402.Spec : Prop :=
  ∀ n, P13497437080926669402.a n = A238366 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13497437080926669402.correct : P13497437080926669402.Spec := by
  sequence_tactic Tactics.keepers_merged [A238366] [A238366.P13497437080926669402.a, A238366.P14125249392801204914.a] []

end A238366

/-! ## A238366.P15136302163349969370

`∑[5^∑[1-a(n-1)]]` with `a(0)=0, a(1)=0`
-/

namespace A238366.P15136302163349969370
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f2 =>
  1 - f2 (n - 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f2 j : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238366.P15136302163349969370

namespace A238366

/-- `∑[5^∑[1-a(n-1)]]` -/
def P15136302163349969370.Spec : Prop :=
  ∀ n, P15136302163349969370.a n = (A238366 n : ℚ)

end A238366

/-! ## A238366.P2890380432683826141

`a(n-1)+5^floor(n/2)` with `a(0)=1`
-/

namespace A238366.P2890380432683826141
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (5 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

end

end A238366.P2890380432683826141

namespace A238366

/-- `a(n-1)+5^floor(n/2)` -/
def P2890380432683826141.Spec : Prop :=
  ∀ n, P2890380432683826141.a n = (A238366 n : ℚ)

end A238366

/-! ## A238366.P8306046620256136729

`A294566(n+2)-1`
-/

namespace A238366.P8306046620256136729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294566 (n + 2) - 1

end

end A238366.P8306046620256136729

namespace A238366

/-- `A294566(n+2)-1` -/
def P8306046620256136729.Spec : Prop :=
  ∀ n, P8306046620256136729.a n = A238366 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8306046620256136729.correct : P8306046620256136729.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238366] [A238366.P8306046620256136729.a, A238366.P14125249392801204914.a] [A294566, A294566.P5326316582338048329.a]

end A238366

/-! ## A238366.P9348576782847209853

`floor(A056487(n+1)/2)`
-/

namespace A238366.P9348576782847209853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A056487 (n + 1) : ℚ) / 2⌋

end

end A238366.P9348576782847209853

namespace A238366

/-- `floor(A056487(n+1)/2)` -/
def P9348576782847209853.Spec : Prop :=
  ∀ n, P9348576782847209853.a n = A238366 n

end A238366

/-! ## A238366.P3613758185987136136

`(A163114(n+1)-1)/2`
-/

namespace A238366.P3613758185987136136
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163114 (n + 1) - 1 : ℚ) / 2

end

end A238366.P3613758185987136136

namespace A238366

/-- `(A163114(n+1)-1)/2` -/
def P3613758185987136136.Spec : Prop :=
  ∀ n, P3613758185987136136.a n = (A238366 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3613758185987136136.correct : P3613758185987136136.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238366] [A238366.P3613758185987136136.a, A238366.P14125249392801204914.a] [A163114, A163114.P10158699939632973018.a]

end A238366

/-! ## A238366.P2540180130915472080

`A181287(2*n+3)/2`
-/

namespace A238366.P2540180130915472080
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A181287 (2 * n + 3) : ℚ) / 2

end

end A238366.P2540180130915472080

namespace A238366

/-- `A181287(2*n+3)/2` -/
def P2540180130915472080.Spec : Prop :=
  ∀ n, P2540180130915472080.a n = (A238366 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2540180130915472080.correct : P2540180130915472080.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238366] [A238366.P2540180130915472080.a, A238366.P14125249392801204914.a] [A181287, A181287.P7043128444127091959.a]

end A238366

/-! ## A238366.P4807428433892638292

`∑[2*A074872(n+1)]/2`
-/

namespace A238366.P4807428433892638292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A074872 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A238366.P4807428433892638292

namespace A238366

/-- `∑[2*A074872(n+1)]/2` -/
def P4807428433892638292.Spec : Prop :=
  ∀ n, P4807428433892638292.a n = (A238366 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4807428433892638292.correct : P4807428433892638292.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238366] [A238366.P4807428433892638292.f1, A238366.P4807428433892638292.a, A238366.P14125249392801204914.a] [A074872, A074872.P192293038227093086.a]

end A238366

/-! ## A238366.P2405066153776360377

`A056451(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A238366.P2405066153776360377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A056451 (n - 1) + a (n - 1)

end

end A238366.P2405066153776360377

namespace A238366

/-- `A056451(n-1)+a(n-1)` -/
def P2405066153776360377.Spec : Prop :=
  ∀ n, P2405066153776360377.a n = A238366 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2405066153776360377.correct : P2405066153776360377.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238366] [A238366.P2405066153776360377.a, A238366.P14125249392801204914.a] [A056451, A056451.P6670273673849657536.a]

end A238366

/-! ## A238366.P5688347675832852699

`A026396(n)-A162963(n+1)`
-/

namespace A238366.P5688347675832852699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026396 n - A162963 (n + 1)

end

end A238366.P5688347675832852699

namespace A238366

/-- `A026396(n)-A162963(n+1)` -/
def P5688347675832852699.Spec : Prop :=
  ∀ n, P5688347675832852699.a n = A238366 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5688347675832852699.correct : P5688347675832852699.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238366] [A238366.P5688347675832852699.a, A238366.P14125249392801204914.a] [A026396, A026396.P1991859066648839927.a, A162963, A162963.P8989907311462498122.a]

end A238366

/-! ## A238366.P15594151852003857652

`A117864(n+1)/4`
-/

namespace A238366.P15594151852003857652
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A117864 (n + 1) : ℚ) / 4

end

end A238366.P15594151852003857652

namespace A238366

/-- `A117864(n+1)/4` -/
def P15594151852003857652.Spec : Prop :=
  ∀ n, P15594151852003857652.a n = (A238366 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15594151852003857652.correct : P15594151852003857652.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238366] [A238366.P15594151852003857652.a, A238366.P14125249392801204914.a] [A117864, A117864.P12083211651731204858.a]

end A238366

/-! ## A238366.P8221919918241976680

`∑[A117857(n+1)]/4`
-/

namespace A238366.P8221919918241976680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117857 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 4

end

end A238366.P8221919918241976680

namespace A238366

/-- `∑[A117857(n+1)]/4` -/
def P8221919918241976680.Spec : Prop :=
  ∀ n, P8221919918241976680.a n = (A238366 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8221919918241976680.correct : P8221919918241976680.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238366] [A238366.P8221919918241976680.f1, A238366.P8221919918241976680.a, A238366.P14125249392801204914.a] [A117857, A117857.P17853632650185039690.a]

end A238366

/-!
# A238367: Even numbers n such that n is not divisible by 2^d where d is the number of distinct odd prime factors of n.

The programs for A238367, the canonical program `A238367.P13757787797105301890` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238367 has offset 1).

The definition of A238367 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4255 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A238367.P13757787797105301890

`A005843(lt[A090740(n+1), A001221(n+1)]+1)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A238367

/-- `A005843(lt[A090740(n+1), A001221(n+1)]+1)` -/
def P13757787797105301890.Spec : Prop :=
  ∀ n, P13757787797105301890.a n = A238367 (n + 1)

theorem P13757787797105301890.correct : P13757787797105301890.Spec := by
  intro n
  simp only [A238367, Nat.add_sub_cancel]

end A238367

/-! ## A238367.P4066745215504090495

`A103517(lt[A337923(3*(n+1)), A001221(n+1)])`
-/

namespace A238367.P4066745215504090495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337923 (3 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A238367.P4066745215504090495

namespace A238367

/-- `A103517(lt[A337923(3*(n+1)), A001221(n+1)])` -/
def P4066745215504090495.Spec : Prop :=
  ∀ n, P4066745215504090495.a n = A238367 (n + 1)

end A238367

/-! ## A238367.P13391608253559828947

`A340512(A061346(n+1))`
-/

namespace A238367.P13391608253559828947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340512 (A061346 (n + 1)).toNat

end

end A238367.P13391608253559828947

namespace A238367

/-- `A340512(A061346(n+1))` -/
def P13391608253559828947.Spec : Prop :=
  ∀ n, P13391608253559828947.a n = A238367 (n + 1)

end A238367

/-!
# A238369: Integer area A of triangles with side lengths in the commutative ring Z[sqrt(2)].

The programs for A238369, there is no canonical definition to state claims against.
-/

/-! ## A238369.P10910264526980060698

`∑[gcd(2, A244569(A003269(n+1)))]`
-/

namespace A238369.P10910264526980060698
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A244569 (A003269 (n + 1)).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238369.P10910264526980060698

/-! ## A238369.P16033696092240929705

`∑[A244569(A244569(A003269(n+1)))]`
-/

namespace A238369.P16033696092240929705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244569 (A244569 (A003269 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238369.P16033696092240929705

/-! ## A238369.P6430560494064369108

`comp[A175902(n+1)*A264583(n+1)]`
-/

namespace A238369.P6430560494064369108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175902 (n + 1) * A264583 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A238369.P6430560494064369108

/-! ## A238369.P14812650254719802775

`lt[A226861(lt[A350263(n), 1]), 1]`
-/

namespace A238369.P14812650254719802775
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350263 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226861 (SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f4 j : ℤ)) n

end

end A238369.P14812650254719802775

/-! ## A238369.P13386723509952149562

`lt[A386952(A387051(3*n+4)²), A014663(3*n+1)]`
-/

namespace A238369.P13386723509952149562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386952 (A387051 (3 * n + 4) ^ 2).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014663 (3 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A238369.P13386723509952149562

/-!
# A238371: a(1)=1; for n > 1, a(n) = the number of "topped" Mongean shuffles to reorder a stack of n cards to its original order.

The programs for A238371, there is no canonical definition to state claims against.
-/

/-! ## A238371.P3808581211974276530

`A003558(or(1, n))`
-/

namespace A238371.P3808581211974276530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003558 (Nat.lor 1 n)

end

end A238371.P3808581211974276530

/-! ## A238371.P10584476308251115652

`A294673(floor(n/2))`
-/

namespace A238371.P10584476308251115652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294673 ⌊(n : ℚ) / 2⌋.toNat

end

end A238371.P10584476308251115652

/-! ## A238371.P16160677683023852356

`A309786(or(3, 2*n))`
-/

namespace A238371.P16160677683023852356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309786 (Nat.lor 3 (2 * n))

end

end A238371.P16160677683023852356

/-!
# A238372: Number of labeled rooted trees with n nodes with every leaf at the same height.

The programs for A238372, there is no canonical definition to state claims against.
-/

/-! ## A238372.P7590606326897337001

`(A287477(A391381(n))+n)*(n+1)`
-/

namespace A238372.P7590606326897337001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A287477 (A391381 n).toNat + (n : ℤ)) * (n + 1 : ℤ)

end

end A238372.P7590606326897337001

/-! ## A238372.P4560929895281466159

`A132028(n+1)*A267758(A000258(n))`
-/

namespace A238372.P4560929895281466159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132028 (n + 1) * A267758 (A000258 n).toNat

end

end A238372.P4560929895281466159

/-!
# A238374: Row sums of triangle in A204026.

The programs for A238374, the canonical program `A238374.P9189055159534411752` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238374 has offset 0).

The definition of A238374 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A238374.P11322526615357502229

`ogf((1+x+x^2+x^3)/(1-x-x^2+x^3-x^4+x^5))`
-/

namespace A238374.P11322526615357502229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, 1] [1, -1, -1, 1, -1, 1] n

end

end A238374.P11322526615357502229

namespace A238374

/-- `ogf((1+x+x^2+x^3)/(1-x-x^2+x^3-x^4+x^5))` -/
def P11322526615357502229.Spec : Prop :=
  ∀ n, P11322526615357502229.a n = A238374 n

/-- Found by the tactic `generating_function`. -/
theorem P11322526615357502229.correct : P11322526615357502229.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238374, Nat.add_sub_cancel, A238374.P11322526615357502229.a, A238374.P9189055159534411752.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A238374

/-! ## A238374.P9189055159534411752

`a(n-1)+a(n-2)-a(n-3)+a(n-4)-a(n-5)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=6, a(4)=9`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238374

/-- `a(n-1)+a(n-2)-a(n-3)+a(n-4)-a(n-5)` -/
def P9189055159534411752.Spec : Prop :=
  ∀ n, P9189055159534411752.a n = A238374 n

theorem P9189055159534411752.correct : P9189055159534411752.Spec := by
  intro n
  simp only [A238374]

end A238374

/-! ## A238374.P6327377153839085922

`∑[round(ϕ*a(n-2))]` with `a(0)=1, a(1)=1`
-/

namespace A238374.P6327377153839085922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (f1 (n - 2) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238374.P6327377153839085922

namespace A238374

/-- `∑[round(ϕ*a(n-2))]` -/
def P6327377153839085922.Spec : Prop :=
  ∀ n, P6327377153839085922.a n = A238374 n

end A238374

/-! ## A238374.P15465437397874447249

`floor(ϕ*(a(n-2)+2))` with `a(0)=1, a(1)=2`
-/

namespace A238374.P15465437397874447249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  ⌊Real.goldenRatio * (a (n - 2) + 2 : ℝ)⌋

end

end A238374.P15465437397874447249

namespace A238374

/-- `floor(ϕ*(a(n-2)+2))` -/
def P15465437397874447249.Spec : Prop :=
  ∀ n, P15465437397874447249.a n = A238374 n

end A238374

/-! ## A238374.P12035247982575075941

`ceil(ϕ*a(n-2))+2` with `a(0)=1, a(1)=2`
-/

namespace A238374.P12035247982575075941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  ⌈Real.goldenRatio * (a (n - 2) : ℝ)⌉ + 2

end

end A238374.P12035247982575075941

namespace A238374

/-- `ceil(ϕ*a(n-2))+2` -/
def P12035247982575075941.Spec : Prop :=
  ∀ n, P12035247982575075941.a n = A238374 n

end A238374

/-! ## A238374.P13563266280782161164

`round(ϕ*(a(n-2)+ϕ))` with `a(0)=1, a(1)=2`
-/

namespace A238374.P13563266280782161164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  SequenceMachineLib.roundAway (Real.goldenRatio * ((a (n - 2) : ℝ) + Real.goldenRatio))

end

end A238374.P13563266280782161164

namespace A238374

/-- `round(ϕ*(a(n-2)+ϕ))` -/
def P13563266280782161164.Spec : Prop :=
  ∀ n, P13563266280782161164.a n = A238374 n

end A238374

/-! ## A238374.P2382543024846770738

`∑[a(n-2)+a(n-4)]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=2`
-/

namespace A238374.P2382543024846770738
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 2] fun n f1 =>
  f1 (n - 2) + f1 (n - 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238374.P2382543024846770738

namespace A238374

/-- `∑[a(n-2)+a(n-4)]` -/
def P2382543024846770738.Spec : Prop :=
  ∀ n, (P2382543024846770738.a n : ℤ) = A238374 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2382543024846770738.correct : P2382543024846770738.Spec := by
  sequence_tactic Tactics.keepers_merged [A238374] [A238374.P2382543024846770738.f1, A238374.P2382543024846770738.a, A238374.P9189055159534411752.a] []

end A238374

/-! ## A238374.P16477404760657318775

`a(n-2)+a(n-4)+4` with `a(0)=1, a(1)=2, a(2)=4, a(3)=6`
-/

namespace A238374.P16477404760657318775
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4, 6] fun n a =>
  a (n - 2) + (a (n - 4) + 4)

end

end A238374.P16477404760657318775

namespace A238374

/-- `a(n-2)+a(n-4)+4` -/
def P16477404760657318775.Spec : Prop :=
  ∀ n, (P16477404760657318775.a n : ℤ) = A238374 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16477404760657318775.correct : P16477404760657318775.Spec := by
  sequence_tactic Tactics.keepers_merged [A238374] [A238374.P16477404760657318775.a, A238374.P9189055159534411752.a] []

end A238374

/-! ## A238374.P17774533250818892680

`∑[A103609(n+4)]`
-/

namespace A238374.P17774533250818892680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238374.P17774533250818892680

namespace A238374

/-- `∑[A103609(n+4)]` -/
def P17774533250818892680.Spec : Prop :=
  ∀ n, P17774533250818892680.a n = A238374 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17774533250818892680.correct : P17774533250818892680.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238374] [A238374.P17774533250818892680.f1, A238374.P17774533250818892680.a, A238374.P9189055159534411752.a] [A103609, A103609.P15544429394990847361.a]

end A238374

/-! ## A238374.P2226306463109657513

`∑[A131524(n+1)+1]`
-/

namespace A238374.P2226306463109657513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131524 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238374.P2226306463109657513

namespace A238374

/-- `∑[A131524(n+1)+1]` -/
def P2226306463109657513.Spec : Prop :=
  ∀ n, P2226306463109657513.a n = A238374 n

end A238374

/-! ## A238374.P14018538351232502438

`∑[A097575(2*(n+1))]`
-/

namespace A238374.P14018538351232502438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097575 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238374.P14018538351232502438

namespace A238374

/-- `∑[A097575(2*(n+1))]` -/
def P14018538351232502438.Spec : Prop :=
  ∀ n, P14018538351232502438.a n = A238374 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14018538351232502438.correct : P14018538351232502438.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238374] [A238374.P14018538351232502438.f1, A238374.P14018538351232502438.a, A238374.P9189055159534411752.a] [A097575, A097575.P9353994462816053905.a]

end A238374

/-! ## A238374.P4060632146235331662

`∑[A000045(A008619(n)+1)]`
-/

namespace A238374.P4060632146235331662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A008619 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238374.P4060632146235331662

namespace A238374

/-- `∑[A000045(A008619(n)+1)]` -/
def P4060632146235331662.Spec : Prop :=
  ∀ n, P4060632146235331662.a n = A238374 n

end A238374

/-! ## A238374.P3120101432231866855

`∑[A000045(A080513(n+1))]`
-/

namespace A238374.P3120101432231866855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A080513 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238374.P3120101432231866855

namespace A238374

/-- `∑[A000045(A080513(n+1))]` -/
def P3120101432231866855.Spec : Prop :=
  ∀ n, P3120101432231866855.a n = A238374 n

end A238374

/-! ## A238374.P17258114645778909302

`∑[A000045(A004526(n)+2)]`
-/

namespace A238374.P17258114645778909302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A004526 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238374.P17258114645778909302

namespace A238374

/-- `∑[A000045(A004526(n)+2)]` -/
def P17258114645778909302.Spec : Prop :=
  ∀ n, P17258114645778909302.a n = A238374 n

end A238374

/-! ## A238374.P16165718294421434435

`A094707(n+2)+A094707(n)`
-/

namespace A238374.P16165718294421434435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094707 (n + 2) + A094707 n

end

end A238374.P16165718294421434435

namespace A238374

/-- `A094707(n+2)+A094707(n)` -/
def P16165718294421434435.Spec : Prop :=
  ∀ n, P16165718294421434435.a n = A238374 n

end A238374

/-! ## A238374.P10078038756239620701

`∑[A294453(∑[A152271(n+1)])]`
-/

namespace A238374.P10078038756239620701
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294453 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238374.P10078038756239620701

namespace A238374

/-- `∑[A294453(∑[A152271(n+1)])]` -/
def P10078038756239620701.Spec : Prop :=
  ∀ n, P10078038756239620701.a n = A238374 n

end A238374

/-!
# A238375: Row sums of triangle in A152719.

The programs for A238375, the canonical program `A238375.P7557937259516909548` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238375 has offset 0).

The definition of A238375 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A238375.P1465572851147837080

`ogf((1+x)/(1-x-2x^2+2x^3-x^4+x^5))`
-/

namespace A238375.P1465572851147837080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -1, -2, 2, -1, 1] n

end

end A238375.P1465572851147837080

namespace A238375

/-- `ogf((1+x)/(1-x-2x^2+2x^3-x^4+x^5))` -/
def P1465572851147837080.Spec : Prop :=
  ∀ n, P1465572851147837080.a n = A238375 n

/-- Found by the tactic `generating_function`. -/
theorem P1465572851147837080.correct : P1465572851147837080.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238375, Nat.add_sub_cancel, A238375.P1465572851147837080.a, A238375.P7557937259516909548.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A238375

/-! ## A238375.P7557937259516909548

`a(n-1)+2*a(n-2)-2*a(n-3)+a(n-4)-a(n-5)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=6, a(4)=11`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238375

/-- `a(n-1)+2*a(n-2)-2*a(n-3)+a(n-4)-a(n-5)` -/
def P7557937259516909548.Spec : Prop :=
  ∀ n, P7557937259516909548.a n = A238375 n

theorem P7557937259516909548.correct : P7557937259516909548.Spec := by
  intro n
  simp only [A238375]

end A238375

/-! ## A238375.P669432768400194958

`∑{#}[n, A152719(C(n+1, 2)+#)]`
-/

namespace A238375.P669432768400194958
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A152719 (Nat.choose (n + 1) 2 + k)

end

end A238375.P669432768400194958

namespace A238375

/-- `∑{#}[n, A152719(C(n+1, 2)+#)]` -/
def P669432768400194958.Spec : Prop :=
  ∀ n, P669432768400194958.a n = A238375 n

end A238375

/-! ## A238375.P3171817722698119412

`∑[ogf((1+x)/(1-2x^2-x^4))]`
-/

namespace A238375.P3171817722698119412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, 0, -2, 0, -1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238375.P3171817722698119412

namespace A238375

/-- `∑[ogf((1+x)/(1-2x^2-x^4))]` -/
def P3171817722698119412.Spec : Prop :=
  ∀ n, P3171817722698119412.a n = A238375 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3171817722698119412.correct : P3171817722698119412.Spec := by
  sequence_tactic Tactics.keepers_merged [A238375] [A238375.P3171817722698119412.f1, A238375.P3171817722698119412.a, A238375.P7557937259516909548.a] []

end A238375

/-! ## A238375.P6618083545021889434

`∑[2*a(n-2)+a(n-4)]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=2`
-/

namespace A238375.P6618083545021889434
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 2] fun n f1 =>
  2 * f1 (n - 2) + f1 (n - 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238375.P6618083545021889434

namespace A238375

/-- `∑[2*a(n-2)+a(n-4)]` -/
def P6618083545021889434.Spec : Prop :=
  ∀ n, (P6618083545021889434.a n : ℤ) = A238375 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6618083545021889434.correct : P6618083545021889434.Spec := by
  sequence_tactic Tactics.keepers_merged [A238375] [A238375.P6618083545021889434.f1, A238375.P6618083545021889434.a, A238375.P7557937259516909548.a] []

end A238375

/-! ## A238375.P424333652286490080

`∑[a(n-2)+a(n-2)+a(n-4)]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=2`
-/

namespace A238375.P424333652286490080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 2] fun n f1 =>
  f1 (n - 2) + (f1 (n - 2) + f1 (n - 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238375.P424333652286490080

namespace A238375

/-- `∑[a(n-2)+a(n-2)+a(n-4)]` -/
def P424333652286490080.Spec : Prop :=
  ∀ n, (P424333652286490080.a n : ℤ) = A238375 n

/-- Found by the tactic `keepers_merged`. -/
theorem P424333652286490080.correct : P424333652286490080.Spec := by
  sequence_tactic Tactics.keepers_merged [A238375] [A238375.P424333652286490080.f1, A238375.P424333652286490080.a, A238375.P7557937259516909548.a] []

end A238375

/-! ## A238375.P14212713390837918108

`∑[A135153(n+2)]`
-/

namespace A238375.P14212713390837918108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135153 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238375.P14212713390837918108

namespace A238375

/-- `∑[A135153(n+2)]` -/
def P14212713390837918108.Spec : Prop :=
  ∀ n, P14212713390837918108.a n = A238375 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14212713390837918108.correct : P14212713390837918108.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238375] [A238375.P14212713390837918108.f1, A238375.P14212713390837918108.a, A238375.P7557937259516909548.a] [A135153, A135153.P17321168764094808209.a]

end A238375

/-! ## A238375.P1602253621976790700

`∑[A116560(3*(n+2))]`
-/

namespace A238375.P1602253621976790700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116560 (3 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238375.P1602253621976790700

namespace A238375

/-- `∑[A116560(3*(n+2))]` -/
def P1602253621976790700.Spec : Prop :=
  ∀ n, P1602253621976790700.a n = A238375 n

end A238375

/-! ## A238375.P16975789149035576279

`∑[A000129(∑[char[2*n]])]`
-/

namespace A238375.P16975789149035576279
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238375.P16975789149035576279

namespace A238375

/-- `∑[A000129(∑[char[2*n]])]` -/
def P16975789149035576279.Spec : Prop :=
  ∀ n, P16975789149035576279.a n = A238375 n

end A238375

/-! ## A238375.P13215972547132240214

`∑[A052542(∑[char[2*n]])/2]`
-/

namespace A238375.P13215972547132240214
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052542 (∑ j ∈ Finset.range (n + 1), f2 j) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238375.P13215972547132240214

namespace A238375

/-- `∑[A052542(∑[char[2*n]])/2]` -/
def P13215972547132240214.Spec : Prop :=
  ∀ n, P13215972547132240214.a n = (A238375 n : ℚ)

end A238375

/-! ## A238375.P15863551650415092891

`∑[abs(A176981(floor((2*n+1)/4)+2))]`
-/

namespace A238375.P15863551650415092891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A176981 (⌊(2 * n + 1 : ℚ) / 4⌋ + 2).toNat|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238375.P15863551650415092891

namespace A238375

/-- `∑[abs(A176981(floor((2*n+1)/4)+2))]` -/
def P15863551650415092891.Spec : Prop :=
  ∀ n, P15863551650415092891.a n = A238375 n

end A238375

/-! ## A238375.P3498652458800412997

`∑[A215928(∑[A109613(n)-n])]`
-/

namespace A238375.P3498652458800412997
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 n - (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215928 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238375.P3498652458800412997

namespace A238375

/-- `∑[A215928(∑[A109613(n)-n])]` -/
def P3498652458800412997.Spec : Prop :=
  ∀ n, P3498652458800412997.a n = A238375 n

end A238375

/-! ## A238375.P14628624850956076908

`∑[A002965(A000034(n+1)+n)]`
-/

namespace A238375.P14628624850956076908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002965 (A000034 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238375.P14628624850956076908

namespace A238375

/-- `∑[A002965(A000034(n+1)+n)]` -/
def P14628624850956076908.Spec : Prop :=
  ∀ n, P14628624850956076908.a n = A238375 n

end A238375

/-! ## A238375.P781270843128225138

`∑[A052542(floor(n/2)+1)]/2`
-/

namespace A238375.P781270843128225138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052542 (⌊(n : ℚ) / 2⌋ + 1).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A238375.P781270843128225138

namespace A238375

/-- `∑[A052542(floor(n/2)+1)]/2` -/
def P781270843128225138.Spec : Prop :=
  ∀ n, P781270843128225138.a n = (A238375 n : ℚ)

end A238375

/-!
# A238377: Row sums of triangle in A204028.

The programs for A238377, the canonical program `A238377.P5883676970166610354` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238377 has offset 0).

The definition of A238377 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A238377.P7022583603952726379

`ogf((1+2x^2)/(1-2x+2x^3-x^4))`
-/

namespace A238377.P7022583603952726379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 2] [1, -2, 0, 2, -1] n

end

end A238377.P7022583603952726379

namespace A238377

/-- `ogf((1+2x^2)/(1-2x+2x^3-x^4))` -/
def P7022583603952726379.Spec : Prop :=
  ∀ n, P7022583603952726379.a n = A238377 n

/-- Found by the tactic `generating_function`. -/
theorem P7022583603952726379.correct : P7022583603952726379.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238377, Nat.add_sub_cancel, A238377.P7022583603952726379.a, A238377.P5883676970166610354.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A238377

/-! ## A238377.P6276245932488198871

`(6*n²+8*n+5+3*(-1)^n)/8`
-/

namespace A238377.P6276245932488198871
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((6 * n ^ 2 + 8 * n + 5 : ℤ) + 3 * (-1) ^ n : ℚ) / 8

end

end A238377.P6276245932488198871

namespace A238377

/-- `(6*n²+8*n+5+3*(-1)^n)/8` -/
def P6276245932488198871.Spec : Prop :=
  ∀ n, P6276245932488198871.a n = (A238377 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P6276245932488198871.correct : P6276245932488198871.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A238377, Nat.add_sub_cancel, A238377.P6276245932488198871.a, A238377.P5883676970166610354.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A238377, Nat.add_sub_cancel, A238377.P6276245932488198871.a, A238377.P5883676970166610354.a, SequenceMachineLib.memo_apply] at h1 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h3 h4 ⊢
      rw [← h1, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A238377

/-! ## A238377.P5883676970166610354

`2*a(n-1)-2*a(n-3)+a(n-4)` with `a(0)=1, a(1)=2, a(2)=6, a(3)=10`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238377

/-- `2*a(n-1)-2*a(n-3)+a(n-4)` -/
def P5883676970166610354.Spec : Prop :=
  ∀ n, P5883676970166610354.a n = A238377 n

theorem P5883676970166610354.correct : P5883676970166610354.Spec := by
  intro n
  simp only [A238377]

end A238377

/-! ## A238377.P11702580000499877178

`∑[fp[2*ceil(n/3)]]`
-/

namespace A238377.P11702580000499877178
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌈(n : ℚ) / 3⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238377.P11702580000499877178

namespace A238377

/-- `∑[fp[2*ceil(n/3)]]` -/
def P11702580000499877178.Spec : Prop :=
  ∀ n, (P11702580000499877178.a n : ℤ) = A238377 n

end A238377

/-! ## A238377.P210659719312602560

`∑[3+a(n-2)]` with `a(0)=1, a(1)=1`
-/

namespace A238377.P210659719312602560
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  3 + f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238377.P210659719312602560

namespace A238377

/-- `∑[3+a(n-2)]` -/
def P210659719312602560.Spec : Prop :=
  ∀ n, (P210659719312602560.a n : ℤ) = A238377 n

/-- Found by the tactic `keepers_merged`. -/
theorem P210659719312602560.correct : P210659719312602560.Spec := by
  sequence_tactic Tactics.keepers_merged [A238377] [A238377.P210659719312602560.f1, A238377.P210659719312602560.a, A238377.P5883676970166610354.a] []

end A238377

/-! ## A238377.P844245669016537446

`ceil(∑[or(1, 3*n)]/2)`
-/

namespace A238377.P844245669016537446
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2⌉

end

end A238377.P844245669016537446

namespace A238377

/-- `ceil(∑[or(1, 3*n)]/2)` -/
def P844245669016537446.Spec : Prop :=
  ∀ n, P844245669016537446.a n = A238377 n

end A238377

/-! ## A238377.P14673940122255352651

`∑[∑[3-a(n-1)]]` with `a(0)=1, a(1)=0`
-/

namespace A238377.P14673940122255352651
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f2 =>
  3 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238377.P14673940122255352651

namespace A238377

/-- `∑[∑[3-a(n-1)]]` -/
def P14673940122255352651.Spec : Prop :=
  ∀ n, P14673940122255352651.a n = A238377 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14673940122255352651.correct : P14673940122255352651.Spec := by
  sequence_tactic Tactics.keepers_merged [A238377] [A238377.P14673940122255352651.f2, A238377.P14673940122255352651.f1, A238377.P14673940122255352651.a, A238377.P5883676970166610354.a] []

end A238377

/-! ## A238377.P1168387375497362927

`∑[or(1, n)]+floor((n/2)²)`
-/

namespace A238377.P1168387375497362927
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + ⌊((n : ℚ) / 2) ^ 2⌋

end

end A238377.P1168387375497362927

namespace A238377

/-- `∑[or(1, n)]+floor((n/2)²)` -/
def P1168387375497362927.Spec : Prop :=
  ∀ n, P1168387375497362927.a n = A238377 n

end A238377

/-! ## A238377.P9975363684822881398

`∑[∑[gcd(2, n)²]-(n+3)]`
-/

namespace A238377.P9975363684822881398
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (n + 3 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238377.P9975363684822881398

namespace A238377

/-- `∑[∑[gcd(2, n)²]-(n+3)]` -/
def P9975363684822881398.Spec : Prop :=
  ∀ n, P9975363684822881398.a n = A238377 n

end A238377

/-! ## A238377.P5111160780557386437

`∑[ceil(xor(1, n)/2)]+∑[n]`
-/

namespace A238377.P5111160780557386437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor 1 n : ℚ) / 2⌉

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A238377.P5111160780557386437

namespace A238377

/-- `∑[ceil(xor(1, n)/2)]+∑[n]` -/
def P5111160780557386437.Spec : Prop :=
  ∀ n, P5111160780557386437.a n = A238377 n

end A238377

/-! ## A238377.P12989272457038845703

`∑[∑[∑[ogf((1+2x^2)/(1+x))]]]`
-/

namespace A238377.P12989272457038845703
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 2] [1, 1] n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238377.P12989272457038845703

namespace A238377

/-- `∑[∑[∑[ogf((1+2x^2)/(1+x))]]]` -/
def P12989272457038845703.Spec : Prop :=
  ∀ n, P12989272457038845703.a n = A238377 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P12989272457038845703.correct : P12989272457038845703.Spec := by
  sequence_tactic Tactics.offset_window_closers [A238377] [A238377.P12989272457038845703.f3, A238377.P12989272457038845703.f2, A238377.P12989272457038845703.f1, A238377.P12989272457038845703.a, A238377.P5883676970166610354.a] []

end A238377

/-! ## A238377.P7566876238367286309

`3*n+a(n-2)-1` with `a(0)=1, a(1)=2`
-/

namespace A238377.P7566876238367286309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (3 * n : ℤ) + (a (n - 2) - 1)

end

end A238377.P7566876238367286309

namespace A238377

/-- `3*n+a(n-2)-1` -/
def P7566876238367286309.Spec : Prop :=
  ∀ n, P7566876238367286309.a n = A238377 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7566876238367286309.correct : P7566876238367286309.Spec := by
  sequence_tactic Tactics.keepers_merged [A238377] [A238377.P7566876238367286309.a, A238377.P5883676970166610354.a] []

end A238377

/-! ## A238377.P5844934153504409327

`3*n-(1-a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A238377.P5844934153504409327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (3 * n : ℤ) - (1 - a (n - 2))

end

end A238377.P5844934153504409327

namespace A238377

/-- `3*n-(1-a(n-2))` -/
def P5844934153504409327.Spec : Prop :=
  ∀ n, P5844934153504409327.a n = A238377 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5844934153504409327.correct : P5844934153504409327.Spec := by
  sequence_tactic Tactics.keepers_merged [A238377] [A238377.P5844934153504409327.a, A238377.P5883676970166610354.a] []

end A238377

/-! ## A238377.P3375180758918826514

`n-1+a(n-2)+n+n` with `a(0)=1, a(1)=2`
-/

namespace A238377.P3375180758918826514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (n : ℤ) - 1 + (a (n - 2) + (n : ℤ) + (n : ℤ))

end

end A238377.P3375180758918826514

namespace A238377

/-- `n-1+a(n-2)+n+n` -/
def P3375180758918826514.Spec : Prop :=
  ∀ n, P3375180758918826514.a n = A238377 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3375180758918826514.correct : P3375180758918826514.Spec := by
  sequence_tactic Tactics.keepers_merged [A238377] [A238377.P3375180758918826514.a, A238377.P5883676970166610354.a] []

end A238377

/-! ## A238377.P12453169871699865120

`n-(1-a(n-2)-n-n)` with `a(0)=1, a(1)=2`
-/

namespace A238377.P12453169871699865120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (n : ℤ) - (1 - a (n - 2) - (n : ℤ) - (n : ℤ))

end

end A238377.P12453169871699865120

namespace A238377

/-- `n-(1-a(n-2)-n-n)` -/
def P12453169871699865120.Spec : Prop :=
  ∀ n, P12453169871699865120.a n = A238377 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12453169871699865120.correct : P12453169871699865120.Spec := by
  sequence_tactic Tactics.keepers_merged [A238377] [A238377.P12453169871699865120.a, A238377.P5883676970166610354.a] []

end A238377

/-! ## A238377.P16933522153526262878

`ceil(A212959(n)/2)`
-/

namespace A238377.P16933522153526262878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A212959 n : ℚ) / 2⌉

end

end A238377.P16933522153526262878

namespace A238377

/-- `ceil(A212959(n)/2)` -/
def P16933522153526262878.Spec : Prop :=
  ∀ n, P16933522153526262878.a n = A238377 n

end A238377

/-! ## A238377.P13059208734440229578

`∑[A168237(n)+1]`
-/

namespace A238377.P13059208734440229578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168237 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238377.P13059208734440229578

namespace A238377

/-- `∑[A168237(n)+1]` -/
def P13059208734440229578.Spec : Prop :=
  ∀ n, P13059208734440229578.a n = A238377 n

end A238377

/-! ## A238377.P8050236040234082833

`∑[A028242(n)+n]`
-/

namespace A238377.P8050236040234082833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238377.P8050236040234082833

namespace A238377

/-- `∑[A028242(n)+n]` -/
def P8050236040234082833.Spec : Prop :=
  ∀ n, P8050236040234082833.a n = A238377 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8050236040234082833.correct : P8050236040234082833.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238377] [A238377.P8050236040234082833.f1, A238377.P8050236040234082833.a, A238377.P5883676970166610354.a] [A028242, A028242.P334475472552892041.a]

end A238377

/-! ## A238377.P3746653231447802135

`A242477(n)+1+n`
-/

namespace A238377.P3746653231447802135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242477 n + 1 + (n : ℤ)

end

end A238377.P3746653231447802135

namespace A238377

/-- `A242477(n)+1+n` -/
def P3746653231447802135.Spec : Prop :=
  ∀ n, P3746653231447802135.a n = A238377 n

end A238377

/-!
# A238378: Numbers k such that (k+1)^(k-1) + k is prime.

The programs for A238378, there is no canonical definition to state claims against.
-/

/-! ## A238378.P7614797619356442911

`∑[A052126(A166894(n))]`
-/

namespace A238378.P7614797619356442911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (A166894 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238378.P7614797619356442911

/-! ## A238378.P12601684456701019167

`∑[A104559(A321691(n))]`
-/

namespace A238378.P12601684456701019167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104559 (A321691 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238378.P12601684456701019167

/-! ## A238378.P8296171025828892428

`∑[A333849(A127715(n))]`
-/

namespace A238378.P8296171025828892428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333849 (A127715 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238378.P8296171025828892428

/-!
# A238379: Expansion of (1 - x)/(1 - 36*x + x^2).

The programs for A238379, the canonical program `A238379.P12870225820540433049` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238379 has offset 0).

The definition of A238379 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-36x+x^2))` (program `A238379.P12870225820540433049`, by `A238379.P12870225820540433049.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A238379.P12870225820540433049

`ogf((1-x)/(1-36x+x^2))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238379

/-- `ogf((1-x)/(1-36x+x^2))` -/
def P12870225820540433049.Spec : Prop :=
  ∀ n, P12870225820540433049.a n = A238379 n

theorem P12870225820540433049.correct : P12870225820540433049.Spec := by
  intro n
  simp only [A238379]

end A238379

/-! ## A238379.P546307513353401845

`36*a(n-1)-a(n-2)` with `a(0)=1, a(1)=35`
-/

namespace A238379.P546307513353401845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 35] fun n a =>
  36 * a (n - 1) - a (n - 2)

end

end A238379.P546307513353401845

namespace A238379

/-- `36*a(n-1)-a(n-2)` -/
def P546307513353401845.Spec : Prop :=
  ∀ n, P546307513353401845.a n = A238379 n

/-- Found by the tactic `generating_function`. -/
theorem P546307513353401845.correct : P546307513353401845.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238379, Nat.add_sub_cancel, A238379.P546307513353401845.a, A238379.P12870225820540433049.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A238379

/-! ## A238379.P13457420596901910315

`(19-sqrt(323))/38*(1+(18+sqrt(323))^(2*n+1))/(18+sqrt(323))^n`
-/

namespace A238379.P13457420596901910315
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (19 - Real.sqrt (323 : ℝ)) / 38 * (1 + (18 + Real.sqrt (323 : ℝ)) ^ (2 * n + 1)) / (18 + Real.sqrt (323 : ℝ)) ^ n

end

end A238379.P13457420596901910315

namespace A238379

/-- `(19-sqrt(323))/38*(1+(18+sqrt(323))^(2*n+1))/(18+sqrt(323))^n` -/
def P13457420596901910315.Spec : Prop :=
  ∀ n, P13457420596901910315.a n = (A238379 n : ℝ)

end A238379

/-! ## A238379.P13206836631103761227

`A041611(2*n)`
-/

namespace A238379.P13206836631103761227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041611 (2 * n)

end

end A238379.P13206836631103761227

namespace A238379

/-- `A041611(2*n)` -/
def P13206836631103761227.Spec : Prop :=
  ∀ n, P13206836631103761227.a n = A238379 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13206836631103761227.correct : P13206836631103761227.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238379] [A238379.P13206836631103761227.a, A238379.P12870225820540433049.a] [A041611, A041611.P12058786132409492038.a]

end A238379

/-! ## A238379.P4766823111414503207

`record[A041611(A014681(n))]`
-/

namespace A238379.P4766823111414503207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041611 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238379.P4766823111414503207

namespace A238379

/-- `record[A041611(A014681(n))]` -/
def P4766823111414503207.Spec : Prop :=
  ∀ n, P4766823111414503207.a n = A238379 n

end A238379

/-! ## A238379.P3599563278499027692

`record[A041611(A153733(n))]`
-/

namespace A238379.P3599563278499027692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041611 (A153733 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238379.P3599563278499027692

namespace A238379

/-- `record[A041611(A153733(n))]` -/
def P3599563278499027692.Spec : Prop :=
  ∀ n, P3599563278499027692.a n = A238379 n

end A238379

/-! ## A238379.P9112326897292131358

`record[A041611(A093178(n)-1)]`
-/

namespace A238379.P9112326897292131358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041611 (A093178 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238379.P9112326897292131358

namespace A238379

/-- `record[A041611(A093178(n)-1)]` -/
def P9112326897292131358.Spec : Prop :=
  ∀ n, P9112326897292131358.a n = A238379 n

end A238379

/-! ## A238379.P18424134149992291486

`record[A041611(n)/A000034(n)]`
-/

namespace A238379.P18424134149992291486
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041611 n : ℚ) / (A000034 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238379.P18424134149992291486

namespace A238379

/-- `record[A041611(n)/A000034(n)]` -/
def P18424134149992291486.Spec : Prop :=
  ∀ n, P18424134149992291486.a n = (A238379 n : ℚ)

end A238379

/-!
# A238381: Minimal number of V-trominoes needed to prevent any further V-tromino from being placed on an n X n grid.

The programs for A238381, there is no canonical definition to state claims against.
-/

/-! ## A238381.P18263992712270187188

`ceil(∑[n/sqrt(7)])`
-/

namespace A238381.P18263992712270187188
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) / Real.sqrt (7 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A238381.P18263992712270187188

/-! ## A238381.P12245853332467339611

`floor(∑[(sin(n+6)+3*n)/8])+1`
-/

namespace A238381.P12245853332467339611
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Real.sin (n + 6 : ℝ) + (3 * n : ℝ)) / 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋ + 1

end

end A238381.P12245853332467339611

/-! ## A238381.P15509505901554175158

`floor(sqrt(∑[n-a(n-1)]²/2+1))-1` with `a(0)=2, a(1)=1`
-/

namespace A238381.P15509505901554175158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  (n : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt ((((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℤ) : ℚ) / 2 + 1 : ℝ)⌋ - 1

end

end A238381.P15509505901554175158

/-! ## A238381.P4900351198484869616

`floor(∑[log2(A103260(n))])`
-/

namespace A238381.P4900351198484869616
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A103260 n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A238381.P4900351198484869616

/-! ## A238381.P17023783064822007160

`round(log(A302509(n+1)))`
-/

namespace A238381.P17023783064822007160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.log (A302509 (n + 1) : ℝ))

end

end A238381.P17023783064822007160

/-!
# A238383: Row sums of triangle in A139040.

The programs for A238383, the canonical program `A238383.P7798196057562810630` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238383 has offset 0).

The definition of A238383 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A238383.P4426467805132881697

`ogf((1+x+x^4+x^5)/(1-x-x^2+x^3-x^6+x^7))`
-/

namespace A238383.P4426467805132881697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 0, 0, 1, 1] [1, -1, -1, 1, 0, 0, -1, 1] n

end

end A238383.P4426467805132881697

namespace A238383

/-- `ogf((1+x+x^4+x^5)/(1-x-x^2+x^3-x^6+x^7))` -/
def P4426467805132881697.Spec : Prop :=
  ∀ n, P4426467805132881697.a n = A238383 n

/-- Found by the tactic `generating_function`. -/
theorem P4426467805132881697.correct : P4426467805132881697.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238383, Nat.add_sub_cancel, A238383.P4426467805132881697.a, A238383.P7798196057562810630.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A238383

/-! ## A238383.P7798196057562810630

`a(n-1)+a(n-2)-a(n-3)+a(n-6)-a(n-7)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=6, a(5)=8, a(6)=11`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238383

/-- `a(n-1)+a(n-2)-a(n-3)+a(n-6)-a(n-7)` -/
def P7798196057562810630.Spec : Prop :=
  ∀ n, P7798196057562810630.a n = A238383 n

theorem P7798196057562810630.correct : P7798196057562810630.Spec := by
  intro n
  simp only [A238383]

end A238383

/-! ## A238383.P3289493367969140365

`∑[A108104(2+n)]`
-/

namespace A238383.P3289493367969140365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108104 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238383.P3289493367969140365

namespace A238383

/-- `∑[A108104(2+n)]` -/
def P3289493367969140365.Spec : Prop :=
  ∀ n, P3289493367969140365.a n = A238383 n

end A238383

/-! ## A238383.P10780680342935697613

`∑[A068921(floor(n/2))]`
-/

namespace A238383.P10780680342935697613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068921 ⌊(n : ℚ) / 2⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238383.P10780680342935697613

namespace A238383

/-- `∑[A068921(floor(n/2))]` -/
def P10780680342935697613.Spec : Prop :=
  ∀ n, P10780680342935697613.a n = A238383 n

end A238383

/-! ## A238383.P7964686451317186520

`∑[A000930(∑[char[2*n]])]`
-/

namespace A238383.P7964686451317186520
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000930 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238383.P7964686451317186520

namespace A238383

/-- `∑[A000930(∑[char[2*n]])]` -/
def P7964686451317186520.Spec : Prop :=
  ∀ n, P7964686451317186520.a n = A238383 n

end A238383

/-! ## A238383.P2385250430063280267

`∑[A135851(floor(n/2)+6)]`
-/

namespace A238383.P2385250430063280267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135851 (⌊(n : ℚ) / 2⌋ + 6).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238383.P2385250430063280267

namespace A238383

/-- `∑[A135851(floor(n/2)+6)]` -/
def P2385250430063280267.Spec : Prop :=
  ∀ n, P2385250430063280267.a n = A238383 n

end A238383

/-! ## A238383.P9406347151665485900

`∑[abs(A199804(A008619(n)))]`
-/

namespace A238383.P9406347151665485900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A199804 (A008619 n).toNat|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238383.P9406347151665485900

namespace A238383

/-- `∑[abs(A199804(A008619(n)))]` -/
def P9406347151665485900.Spec : Prop :=
  ∀ n, P9406347151665485900.a n = A238383 n

end A238383

/-! ## A238383.P14302449650685353604

`∑[A139040(∑[or(1, n)])]`
-/

namespace A238383.P14302449650685353604
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139040 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238383.P14302449650685353604

namespace A238383

/-- `∑[A139040(∑[or(1, n)])]` -/
def P14302449650685353604.Spec : Prop :=
  ∀ n, P14302449650685353604.a n = A238383 n

end A238383

/-!
# A238384: Triangle of numbers related to A075535.

The programs for A238384, there is no canonical definition to state claims against.
-/

/-! ## A238384.P15911632895461204363

`ceil(ceil(∑{#}[1+T(n-2,k-1), #]/2)/2)` with `a(0)=1, a(1)=1`
-/

namespace A238384.P15911632895461204363
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  1 + SequenceMachineLib.triUp2Left f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(⌈((∑ k ∈ Finset.range (f1 n + 1), k : ℕ) : ℚ) / 2⌉ : ℚ) / 2⌉

end

end A238384.P15911632895461204363

/-! ## A238384.P4316095057814755776

`round(sqrt(A144464(n)))`
-/

namespace A238384.P4316095057814755776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A144464 n : ℝ))

end

end A238384.P4316095057814755776

/-! ## A238384.P8895149349717466794

`row(row(A152714(n)))`
-/

namespace A238384.P8895149349717466794
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (SequenceMachineLib.triRow (A152714 n).toNat)

end

end A238384.P8895149349717466794

/-! ## A238384.P4744247985806035078

`ceil(A238392(n)/e)`
-/

namespace A238384.P4744247985806035078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A238392 n : ℝ) / Real.exp 1⌉

end

end A238384.P4744247985806035078

/-! ## A238384.P17258209916500114713

`round(sqrt(sqrt(A152716(n))))`
-/

namespace A238384.P17258209916500114713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (Real.sqrt (A152716 n : ℝ)))

end

end A238384.P17258209916500114713

/-! ## A238384.P14763810843924930551

`round(sqrt(2^A004197(n)))`
-/

namespace A238384.P14763810843924930551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((2 : ℚ) ^ (A004197 n : ℤ) : ℝ))

end

end A238384.P14763810843924930551

/-! ## A238384.P8383463875659356346

`ceil(A106255(n+1)/4)`
-/

namespace A238384.P8383463875659356346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A106255 (n + 1) : ℚ) / 4⌉

end

end A238384.P8383463875659356346

/-! ## A238384.P3905937386409623768

`ceil(A106314(n+1)/7)`
-/

namespace A238384.P3905937386409623768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A106314 (n + 1) : ℚ) / 7⌉

end

end A238384.P3905937386409623768

/-! ## A238384.P8816587483566503364

`floor(sqrt(∑{d}[A155050(n)+1, #]))`
-/

namespace A238384.P8816587483566503364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155050 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.sqrt (∑ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A238384.P8816587483566503364

/-!
# A238386: a(n) = |{0 < k < n-1: p = prime(k) + pi(n-k) and p + 2 are both prime}|, where pi(.) is given by A000720.

The programs for A238386, there is no canonical definition to state claims against.
-/

/-! ## A238386.P14042003378705383868

`A003137(A322931(n)+A227891(n+1))`
-/

namespace A238386.P14042003378705383868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003137 (A322931 n + A227891 (n + 1)).toNat

end

end A238386.P14042003378705383868

/-! ## A238386.P12145920076427638916

`and(A090037(n+1)-A010354(n+1), A384877(n))`
-/

namespace A238386.P12145920076427638916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A090037 (n + 1) - A010354 (n + 1)) (A384877 n)

end

end A238386.P12145920076427638916

/-! ## A238386.P6856624102508280848

`A077267(A261070(n+2)+n)`
-/

namespace A238386.P6856624102508280848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077267 (A261070 (n + 2) + (n : ℤ)).toNat

end

end A238386.P6856624102508280848

/-! ## A238386.P12964309177309112321

`A333382(or(∑{d}[n+1, #], A003520(n+3)))`
-/

namespace A238386.P12964309177309112321
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333382 (Int.lor ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) (A003520 (n + 3))).toNat

end

end A238386.P12964309177309112321

/-! ## A238386.P4507476363520757409

`A384067(n)%A071766(A007913(n+1))`
-/

namespace A238386.P4507476363520757409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A384067 n) (A071766 (A007913 (n + 1)).toNat)

end

end A238386.P4507476363520757409

/-!
# A238389: Expansion of (1+x)/(1-x^2-3*x^3).

The programs for A238389, the canonical program `A238389.P4353400605870378911` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238389 has offset 0).

The definition of A238389 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x)/(1-x^2-3x^3))` (program `A238389.P4353400605870378911`, by `A238389.P4353400605870378911.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A238389.P2723347515862260314

`a(n-2)+3*a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A238389.P2723347515862260314
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  a (n - 2) + 3 * a (n - 3)

end

end A238389.P2723347515862260314

namespace A238389

/-- `a(n-2)+3*a(n-3)` -/
def P2723347515862260314.Spec : Prop :=
  ∀ n, (P2723347515862260314.a n : ℤ) = A238389 n

/-- Found by the tactic `generating_function`. -/
theorem P2723347515862260314.correct : P2723347515862260314.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238389, Nat.add_sub_cancel, A238389.P2723347515862260314.a, A238389.P4353400605870378911.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A238389

/-! ## A238389.P4353400605870378911

`ogf((1+x)/(1-x^2-3x^3))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238389

/-- `ogf((1+x)/(1-x^2-3x^3))` -/
def P4353400605870378911.Spec : Prop :=
  ∀ n, P4353400605870378911.a n = A238389 n

theorem P4353400605870378911.correct : P4353400605870378911.Spec := by
  intro n
  simp only [A238389]

end A238389

/-! ## A238389.P5795668936833976245

`a(n-2)+lcm(3, a(n-3))` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A238389.P5795668936833976245
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  a (n - 2) + Nat.lcm 3 (a (n - 3))

end

end A238389.P5795668936833976245

namespace A238389

/-- `a(n-2)+lcm(3, a(n-3))` -/
def P5795668936833976245.Spec : Prop :=
  ∀ n, (P5795668936833976245.a n : ℤ) = A238389 n

end A238389

/-! ## A238389.P9507252634849840769

`a(n-2)-3*floor(-a(n-3))` with `a(0)=1, a(1)=1, a(2)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A238389.P9507252634849840769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  a (n - 2) - 3 * (-a (n - 3))

end

end A238389.P9507252634849840769

namespace A238389

/-- `a(n-2)-3*floor(-a(n-3))` -/
def P9507252634849840769.Spec : Prop :=
  ∀ n, P9507252634849840769.a n = A238389 n

/-- Found by the tactic `generating_function`. -/
theorem P9507252634849840769.correct : P9507252634849840769.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238389, Nat.add_sub_cancel, A238389.P9507252634849840769.a, A238389.P4353400605870378911.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A238389

/-! ## A238389.P2836849960697602316

`4*a(n-3)-(a(n-3)-a(n-2))` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A238389.P2836849960697602316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  4 * a (n - 3) - (a (n - 3) - a (n - 2))

end

end A238389.P2836849960697602316

namespace A238389

/-- `4*a(n-3)-(a(n-3)-a(n-2))` -/
def P2836849960697602316.Spec : Prop :=
  ∀ n, P2836849960697602316.a n = A238389 n

/-- Found by the tactic `generating_function`. -/
theorem P2836849960697602316.correct : P2836849960697602316.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238389, Nat.add_sub_cancel, A238389.P2836849960697602316.a, A238389.P4353400605870378911.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A238389

/-! ## A238389.P13228127322677244241

`a(n-3)+a(n-3)+a(n-2)+a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A238389.P13228127322677244241
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  a (n - 3) + (a (n - 3) + (a (n - 2) + a (n - 3)))

end

end A238389.P13228127322677244241

namespace A238389

/-- `a(n-3)+a(n-3)+a(n-2)+a(n-3)` -/
def P13228127322677244241.Spec : Prop :=
  ∀ n, (P13228127322677244241.a n : ℤ) = A238389 n

/-- Found by the tactic `generating_function`. -/
theorem P13228127322677244241.correct : P13228127322677244241.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238389, Nat.add_sub_cancel, A238389.P13228127322677244241.a, A238389.P4353400605870378911.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A238389

/-!
# A238390: E.g.f.: x / BesselJ(1, 2*x) (even powers only).

The programs for A238390, there is no canonical definition to state claims against.
-/

/-! ## A238390.P7067540647206347719

`A103365(n+1)*A168491(n)`
-/

namespace A238390.P7067540647206347719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103365 (n + 1) * A168491 n

end

end A238390.P7067540647206347719

/-! ## A238390.P10975189468924238304

`abs(A103365(n+1))*A000108(n)`
-/

namespace A238390.P10975189468924238304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A103365 (n + 1)| * A000108 n

end

end A238390.P10975189468924238304

/-! ## A238390.P10591533093480544463

`A103364(∑[n]+1)*A168491(n)`
-/

namespace A238390.P10591533093480544463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103364 (∑ j ∈ Finset.range (n + 1), f1 j + 1) * A168491 n

end

end A238390.P10591533093480544463

/-! ## A238390.P1194578665586010294

`abs((A120304(n)+2)*A103365(n+1))`
-/

namespace A238390.P1194578665586010294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(A120304 n + 2) * A103365 (n + 1)|

end

end A238390.P1194578665586010294

/-! ## A238390.P8452782251517419025

`A090192(2*n+1)*A103365(n+1)`
-/

namespace A238390.P8452782251517419025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090192 (2 * n + 1) * A103365 (n + 1)

end

end A238390.P8452782251517419025

/-!
# A238391: Expansion of (1+x)/(1-x^2-3*x^5).

The programs for A238391, the canonical program `A238391.P17396721498082405509` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238391 has offset 0).

The definition of A238391 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x)/(1-x^2-3x^5))` (program `A238391.P17396721498082405509`, by `A238391.P17396721498082405509.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A238391.P11406547942293702668

`3*a(n-5)+a(n-2)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1`
-/

namespace A238391.P11406547942293702668
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 1, 1] fun n a =>
  3 * a (n - 5) + a (n - 2)

end

end A238391.P11406547942293702668

namespace A238391

/-- `3*a(n-5)+a(n-2)` -/
def P11406547942293702668.Spec : Prop :=
  ∀ n, (P11406547942293702668.a n : ℤ) = A238391 n

/-- Found by the tactic `generating_function`. -/
theorem P11406547942293702668.correct : P11406547942293702668.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238391, Nat.add_sub_cancel, A238391.P11406547942293702668.a, A238391.P17396721498082405509.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A238391

/-! ## A238391.P17396721498082405509

`ogf((1+x)/(1-x^2-3x^5))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238391

/-- `ogf((1+x)/(1-x^2-3x^5))` -/
def P17396721498082405509.Spec : Prop :=
  ∀ n, P17396721498082405509.a n = A238391 n

theorem P17396721498082405509.correct : P17396721498082405509.Spec := by
  intro n
  simp only [A238391]

end A238391

/-!
# A238392: Triangle read by rows: each row is an initial segment of the terms of A000123 followed by its reflection.

The programs for A238392, the canonical program `A238392.P2358614588954691136` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238392 has offset 0).

The definition of A238392 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A238392.P2358614588954691136

`A000123(min(col(n), row(n)-col(n)))`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A238392

/-- `A000123(min(col(n), row(n)-col(n)))` -/
def P2358614588954691136.Spec : Prop :=
  ∀ n, P2358614588954691136.a n = A238392 n

theorem P2358614588954691136.correct : P2358614588954691136.Spec := by
  intro n
  simp only [A238392]

end A238392

/-! ## A238392.P3516983737562576119

`A018819(A157454(n+1))`
-/

namespace A238392.P3516983737562576119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018819 (A157454 (n + 1)).toNat

end

end A238392.P3516983737562576119

namespace A238392

/-- `A018819(A157454(n+1))` -/
def P3516983737562576119.Spec : Prop :=
  ∀ n, P3516983737562576119.a n = A238392 n

end A238392

/-! ## A238392.P86187248824081986

`∏{e}[A144464(n), A000123(#)]`
-/

namespace A238392.P86187248824081986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144464 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A000123 (Nat.factorization (f1 n).natAbs p)

end

end A238392.P86187248824081986

namespace A238392

/-- `∏{e}[A144464(n), A000123(#)]` -/
def P86187248824081986.Spec : Prop :=
  ∀ n, P86187248824081986.a n = A238392 n

end A238392

/-! ## A238392.P7521654235367136605

`A050377(A152716(n))`
-/

namespace A238392.P7521654235367136605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050377 (A152716 n).toNat

end

end A238392.P7521654235367136605

namespace A238392

/-- `A050377(A152716(n))` -/
def P7521654235367136605.Spec : Prop :=
  ∀ n, P7521654235367136605.a n = A238392 n

end A238392

/-! ## A238392.P18217715899846339083

`A333574(A003983(n+1)%A330855(n+1))`
-/

namespace A238392.P18217715899846339083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333574 (Int.tmod (A003983 (n + 1)) (A330855 (n + 1))).toNat

end

end A238392.P18217715899846339083

namespace A238392

/-- `A333574(A003983(n+1)%A330855(n+1))` -/
def P18217715899846339083.Spec : Prop :=
  ∀ n, P18217715899846339083.a n = A238392 n

end A238392

/-! ## A238392.P5688366736489491848

`A101113(A158565(n))`
-/

namespace A238392.P5688366736489491848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101113 (A158565 n).toNat

end

end A238392.P5688366736489491848

namespace A238392

/-- `A101113(A158565(n))` -/
def P5688366736489491848.Spec : Prop :=
  ∀ n, P5688366736489491848.a n = A238392 n

end A238392

/-! ## A238392.P1707115938614067346

`A046799(A152717(n))`
-/

namespace A238392.P1707115938614067346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046799 (A152717 n).toNat

end

end A238392.P1707115938614067346

namespace A238392

/-- `A046799(A152717(n))` -/
def P1707115938614067346.Spec : Prop :=
  ∀ n, P1707115938614067346.a n = A238392 n

end A238392

/-!
# A238393: a(n) = |{0 < k <= n: 2*p(k)*p(n) + 1 is prime}|, where p(.) is the partition function (A000041).

The programs for A238393, there is no canonical definition to state claims against.
-/

/-! ## A238393.P9282397731223040254

`A372433(A143663(n+1)-(floor(n/4)-floor((n-1)/4)))`
-/

namespace A238393.P9282397731223040254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372433 (A143663 (n + 1) - (⌊(n : ℚ) / 4⌋ - ⌊((n : ℤ) - 1 : ℚ) / 4⌋)).toNat

end

end A238393.P9282397731223040254

/-! ## A238393.P6729832432208795899

`A318928(A080248(2*n)*A328673(n))`
-/

namespace A238393.P6729832432208795899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318928 (A080248 (2 * n) * A328673 n).toNat

end

end A238393.P6729832432208795899

/-! ## A238393.P12190611339562685972

`A279060(A056288(n+1))+A260438(n+1)`
-/

namespace A238393.P12190611339562685972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279060 (A056288 (n + 1)).toNat + A260438 (n + 1)

end

end A238393.P12190611339562685972

/-! ## A238393.P7728687361031157709

`A367007(A204892(n+1)*A215292(2*n+1))`
-/

namespace A238393.P7728687361031157709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367007 (A204892 (n + 1) * A215292 (2 * n + 1)).toNat

end

end A238393.P7728687361031157709

/-!
# A238394: Number of partitions of n that sorted in increasing order do not contain a part k in position k.

The programs for A238394, there is no canonical definition to state claims against.
-/

/-! ## A238394.P2628609816199965737

`A000041(n)-A238395(n)`
-/

namespace A238394.P2628609816199965737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A238395 n

end

end A238394.P2628609816199965737

/-! ## A238394.P1323340199563077354

`sqrt(A001255(n))-A238395(n)`
-/

namespace A238394.P1323340199563077354
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001255 n : ℝ) - (A238395 n : ℝ)

end

end A238394.P1323340199563077354

/-! ## A238394.P13565504461457335063

`∑[A002865(n)]-A238395(n)`
-/

namespace A238394.P13565504461457335063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A238395 n

end

end A238394.P13565504461457335063

/-! ## A238394.P18133012407518978740

`A000065(n)+1-A238395(n)`
-/

namespace A238394.P18133012407518978740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000065 n + (1 - A238395 n)

end

end A238394.P18133012407518978740

/-! ## A238394.P5038643881269139861

`A035363(2*n)-A238395(n)`
-/

namespace A238394.P5038643881269139861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (2 * n) - A238395 n

end

end A238394.P5038643881269139861

/-! ## A238394.P3196191223698499662

`A035444(A008586(n))-A238395(n)`
-/

namespace A238394.P3196191223698499662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035444 (A008586 n).toNat - A238395 n

end

end A238394.P3196191223698499662

/-! ## A238394.P13570432465552398516

`A239259(n)+A239263(n)-A238395(n)`
-/

namespace A238394.P13570432465552398516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239259 n + (A239263 n - A238395 n)

end

end A238394.P13570432465552398516

/-! ## A238394.P16510295379208299207

`A100824(2*n)-A238395(n)`
-/

namespace A238394.P16510295379208299207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100824 (2 * n) - A238395 n

end

end A238394.P16510295379208299207

/-! ## A238394.P428032805808565004

`A325832(n)+A325833(n)-A238395(n)`
-/

namespace A238394.P428032805808565004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325832 n + (A325833 n - A238395 n)

end

end A238394.P428032805808565004

/-! ## A238394.P5473850920915160199

`A194543(A000217(n))-A238395(n)`
-/

namespace A238394.P5473850920915160199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194543 (A000217 n).toNat - A238395 n

end

end A238394.P5473850920915160199

/-! ## A238394.P15789603379343763425

`A218698(A000124(n))-A238395(n)`
-/

namespace A238394.P15789603379343763425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218698 (A000124 n).toNat - A238395 n

end

end A238394.P15789603379343763425

/-!
# A238395: Number of partitions of n that sorted in increasing order contain a part k in position k for some k.

The programs for A238395, there is no canonical definition to state claims against.
-/

/-! ## A238395.P15148704187319848754

`A000041(n)-A238394(n)`
-/

namespace A238395.P15148704187319848754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A238394 n

end

end A238395.P15148704187319848754

/-! ## A238395.P5580963802432304644

`∑[A002865(n)]-A238394(n)`
-/

namespace A238395.P5580963802432304644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A238394 n

end

end A238395.P5580963802432304644

/-! ## A238395.P16294950694546900131

`1+A000065(n)-A238394(n)`
-/

namespace A238395.P16294950694546900131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A000065 n - A238394 n

end

end A238395.P16294950694546900131

/-! ## A238395.P7641811440770605410

`A035363(2*n)-A238394(n)`
-/

namespace A238395.P7641811440770605410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (2 * n) - A238394 n

end

end A238395.P7641811440770605410

/-! ## A238395.P2440006483473635318

`∑[A085811(n+3)]-A238394(n)`
-/

namespace A238395.P2440006483473635318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085811 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A238394 n

end

end A238395.P2440006483473635318

/-! ## A238395.P17231027720757476906

`A035444(A008586(n))-A238394(n)`
-/

namespace A238395.P17231027720757476906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035444 (A008586 n).toNat - A238394 n

end

end A238395.P17231027720757476906

/-! ## A238395.P4980343337478265632

`A100824(2*n)-A238394(n)`
-/

namespace A238395.P4980343337478265632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100824 (2 * n) - A238394 n

end

end A238395.P4980343337478265632

/-! ## A238395.P1851927071361997916

`A284592(∑[n])-A238394(n)`
-/

namespace A238395.P1851927071361997916
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284592 (∑ j ∈ Finset.range (n + 1), f1 j) - A238394 n

end

end A238395.P1851927071361997916

/-! ## A238395.P16612246415224315959

`A026794(A000124(n))-A238394(n)`
-/

namespace A238395.P16612246415224315959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026794 (A000124 n).toNat - A238394 n

end

end A238395.P16612246415224315959

/-!
# A238397: Numbers of the form pq + qr + rp where p, q and r are distinct primes (sorted sequence without duplicates).

The programs for A238397, there is no canonical definition to state claims against.
-/

/-! ## A238397.P13852574859179683806

`lt[0, A238403(n+2)]+2`
-/

namespace A238397.P13852574859179683806
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238403 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 2

end

end A238397.P13852574859179683806

/-! ## A238397.P7914215160605393957

`lt[A000196(a(A238403(n))), 2]` with `a(0)=8`
-/

namespace A238397.P7914215160605393957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [8] fun n f1 =>
  A000196 (f1 (A238403 n).toNat).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A238397.P7914215160605393957

/-! ## A238397.P2377170828051158892

`lt[A069360(a(A238403(n))), 2]` with `a(0)=8`
-/

namespace A238397.P2377170828051158892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [8] fun n f1 =>
  A069360 (f1 (A238403 n).toNat).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A238397.P2377170828051158892

/-! ## A238397.P2613540787393129935

`lt[A094708(a(A238403(n))), 2]` with `a(0)=8`
-/

namespace A238397.P2613540787393129935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [8] fun n f1 =>
  A094708 (f1 (A238403 n).toNat).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A238397.P2613540787393129935

/-! ## A238397.P17144398197214318191

`lt[A130520(a(A238403(n))), 2]` with `a(0)=8`
-/

namespace A238397.P17144398197214318191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [8] fun n f1 =>
  A130520 (f1 (A238403 n).toNat).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A238397.P17144398197214318191

/-!
# A238399: a(n) is the number of primes occurring between A053182(n) and A053183(n) (excluding the endpoints).

The programs for A238399, there is no canonical definition to state claims against.
-/

/-! ## A238399.P18297479762352827561

`A347205(9^n+10)`
-/

namespace A238399.P18297479762352827561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347205 (9 ^ n + 10)

end

end A238399.P18297479762352827561

