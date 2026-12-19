import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C008
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C005
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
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
import Seq.Opaque.C008
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C017
import Seq.Opaque.C019
import Seq.Opaque.C020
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
# A209000: Number of n-bead necklaces labeled with numbers -1..1 not allowing reversal, with sum zero and first and second differences in -1..1.

The programs for A209000, there is no canonical definition to state claims against.
-/

/-! ## A209000.P15221141718465676898

`A209007(∑[1+n])`
-/

namespace A209000.P15221141718465676898
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209007 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A209000.P15221141718465676898

/-!
# A209001: Number of n-bead necklaces labeled with numbers -2..2 not allowing reversal, with sum zero and first and second differences in -2..2.

The programs for A209001, there is no canonical definition to state claims against.
-/

/-! ## A209001.P10280932110825662578

`A209007(∑[2+n])`
-/

namespace A209001.P10280932110825662578
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209007 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A209001.P10280932110825662578

/-!
# A209002: Number of n-bead necklaces labeled with numbers -3..3 not allowing reversal, with sum zero and first and second differences in -3..3.

The programs for A209002, there is no canonical definition to state claims against.
-/

/-! ## A209002.P1425232367028856850

`A209007(∑[n+3]+1)`
-/

namespace A209002.P1425232367028856850
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209007 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A209002.P1425232367028856850

/-!
# A209003: Number of n-bead necklaces labeled with numbers -4..4 not allowing reversal, with sum zero and first and second differences in -4..4.

The programs for A209003, there is no canonical definition to state claims against.
-/

/-! ## A209003.P13390722651910692409

`A209007(∑[n+4]+3)`
-/

namespace A209003.P13390722651910692409
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209007 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A209003.P13390722651910692409

/-! ## A209003.P11220807322548079693

`record[A209007(n+1)/A109449(n+3)]`
-/

namespace A209003.P11220807322548079693
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A209007 (n + 1) : ℚ) / (A109449 (n + 3) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209003.P11220807322548079693

/-! ## A209003.P4035313918570579380

`record[A209007(n+1)/A209007(n+5)]`
-/

namespace A209003.P4035313918570579380
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A209007 (n + 1) : ℚ) / (A209007 (n + 5) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209003.P4035313918570579380

/-!
# A209004: Number of n-bead necklaces labeled with numbers -5..5 not allowing reversal, with sum zero and first and second differences in -5..5.

The programs for A209004, there is no canonical definition to state claims against.
-/

/-! ## A209004.P12642717614743969060

`A209007(Δ[A264443(n)])`
-/

namespace A209004.P12642717614743969060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209007 (f1 (n + 1) - f1 n).toNat

end

end A209004.P12642717614743969060

/-!
# A209005: Number of n-bead necklaces labeled with numbers -6..6 not allowing reversal, with sum zero and first and second differences in -6..6.

The programs for A209005, there is no canonical definition to state claims against.
-/

/-! ## A209005.P9580789670509136551

`A209007(A052905(n+3))`
-/

namespace A209005.P9580789670509136551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209007 (A052905 (n + 3)).toNat

end

end A209005.P9580789670509136551

/-!
# A209006: Number of n-bead necklaces labeled with numbers -7..7 not allowing reversal, with sum zero and first and second differences in -7..7.

The programs for A209006, there is no canonical definition to state claims against.
-/

/-! ## A209006.P16321354065572348987

`A209007(A055999(n+4))`
-/

namespace A209006.P16321354065572348987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209007 (A055999 (n + 4)).toNat

end

end A209006.P16321354065572348987

/-!
# A209008: Number of 4-bead necklaces labeled with numbers -n..n not allowing reversal, with sum zero and first and second differences in -n..n.

The programs for A209008, the canonical program `A209008.P9852520947703827443` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A209008 has offset 1).

The definition of A209008 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A209008.P9341118553109740503

`ogf((1-2x^2+3x^3-x^4)/(1-3x+2x^2+2x^3-3x^4+x^5))`
-/

namespace A209008.P9341118553109740503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -2, 3, -1] [1, -3, 2, 2, -3, 1] n

end

end A209008.P9341118553109740503

namespace A209008

/-- `ogf((1-2x^2+3x^3-x^4)/(1-3x+2x^2+2x^3-3x^4+x^5))` -/
def P9341118553109740503.Spec : Prop :=
  ∀ n, P9341118553109740503.a n = A209008 (n + 1)

end A209008

/-! ## A209008.P6615297167878396640

`3*a(n-1)-2*a(n-2)-2*a(n-3)+3*a(n-4)-a(n-5)` with `a(0)=1, a(1)=3, a(2)=5, a(3)=10, a(4)=16`
-/

namespace A209008.P6615297167878396640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 5, 10, 16] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2) - 2 * a (n - 3) + 3 * a (n - 4) - a (n - 5)

end

end A209008.P6615297167878396640

namespace A209008

/-- `3*a(n-1)-2*a(n-2)-2*a(n-3)+3*a(n-4)-a(n-5)` -/
def P6615297167878396640.Spec : Prop :=
  ∀ n, P6615297167878396640.a n = A209008 (n + 1)

end A209008

/-! ## A209008.P9852520947703827443

`∑[ceil(record[xor(1, n²)/4])]`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A209008

/-- `∑[ceil(record[xor(1, n²)/4])]` -/
def P9852520947703827443.Spec : Prop :=
  ∀ n, P9852520947703827443.a n = A209008 (n + 1)

theorem P9852520947703827443.correct : P9852520947703827443.Spec := by
  intro n
  simp only [A209008, Nat.add_sub_cancel]

end A209008

/-! ## A209008.P13522056795859291144

`∑[a(n-2)+n]` with `a(0)=1, a(1)=2, a(2)=2`
-/

namespace A209008.P13522056795859291144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 2] fun n f1 =>
  f1 (n - 2) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A209008.P13522056795859291144

namespace A209008

/-- `∑[a(n-2)+n]` -/
def P13522056795859291144.Spec : Prop :=
  ∀ n, (P13522056795859291144.a n : ℤ) = A209008 (n + 1)

end A209008

/-! ## A209008.P2211001367677523118

`∑[∑[n-a(n-1)]]` with `a(0)=1, a(1)=1, a(2)=0`
-/

namespace A209008.P2211001367677523118
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 0] fun n f2 =>
  (n : ℤ) - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A209008.P2211001367677523118

namespace A209008

/-- `∑[∑[n-a(n-1)]]` -/
def P2211001367677523118.Spec : Prop :=
  ∀ n, P2211001367677523118.a n = A209008 (n + 1)

end A209008

/-! ## A209008.P9203405411209661432

`∑[ceil(((n+1)/2)²)]+n%2`
-/

namespace A209008.P9203405411209661432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n + 1 : ℚ) / 2) ^ 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ((n % 2 : ℕ) : ℤ)

end

end A209008.P9203405411209661432

namespace A209008

/-- `∑[ceil(((n+1)/2)²)]+n%2` -/
def P9203405411209661432.Spec : Prop :=
  ∀ n, P9203405411209661432.a n = A209008 (n + 1)

end A209008

/-! ## A209008.P3397484148344820988

`∑[ceil(((n+1)/2)²)]+and(1, n)`
-/

namespace A209008.P3397484148344820988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n + 1 : ℚ) / 2) ^ 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (Nat.land 1 n : ℤ)

end

end A209008.P3397484148344820988

namespace A209008

/-- `∑[ceil(((n+1)/2)²)]+and(1, n)` -/
def P3397484148344820988.Spec : Prop :=
  ∀ n, P3397484148344820988.a n = A209008 (n + 1)

end A209008

/-! ## A209008.P1835609588378757890

`a(n-2)+C(n+1, 2)+1` with `a(0)=1, a(1)=3`
-/

namespace A209008.P1835609588378757890
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) + (Nat.choose (n + 1) 2 + 1)

end

end A209008.P1835609588378757890

namespace A209008

/-- `a(n-2)+C(n+1, 2)+1` -/
def P1835609588378757890.Spec : Prop :=
  ∀ n, (P1835609588378757890.a n : ℤ) = A209008 (n + 1)

end A209008

/-! ## A209008.P16523278656729174737

`a(n-2)+(n²+n)/2+1` with `a(0)=1, a(1)=3`
-/

namespace A209008.P16523278656729174737
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) + ((n ^ 2 + n : ℚ) / 2 + 1)

end

end A209008.P16523278656729174737

namespace A209008

/-- `a(n-2)+(n²+n)/2+1` -/
def P16523278656729174737.Spec : Prop :=
  ∀ n, P16523278656729174737.a n = (A209008 (n + 1) : ℚ)

end A209008

/-! ## A209008.P3648006814382514979

`(n+1)*n/2+a(n-2)+1` with `a(0)=1, a(1)=3`
-/

namespace A209008.P3648006814382514979
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  (n + 1 : ℚ) * ((n : ℚ) / 2) + (a (n - 2) + 1)

end

end A209008.P3648006814382514979

namespace A209008

/-- `(n+1)*n/2+a(n-2)+1` -/
def P3648006814382514979.Spec : Prop :=
  ∀ n, P3648006814382514979.a n = (A209008 (n + 1) : ℚ)

end A209008

/-! ## A209008.P16047777689969027734

`a(n-2)+a(n-1)-a(n-3)+n` with `a(0)=1, a(1)=3, a(2)=5`
-/

namespace A209008.P16047777689969027734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 5] fun n a =>
  a (n - 2) + (a (n - 1) - a (n - 3)) + (n : ℤ)

end

end A209008.P16047777689969027734

namespace A209008

/-- `a(n-2)+a(n-1)-a(n-3)+n` -/
def P16047777689969027734.Spec : Prop :=
  ∀ n, P16047777689969027734.a n = A209008 (n + 1)

end A209008

/-! ## A209008.P6904252034374715681

`∑[A265611(n)-n]`
-/

namespace A209008.P6904252034374715681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265611 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A209008.P6904252034374715681

namespace A209008

/-- `∑[A265611(n)-n]` -/
def P6904252034374715681.Spec : Prop :=
  ∀ n, P6904252034374715681.a n = A209008 (n + 1)

end A209008

/-! ## A209008.P8619678094539217880

`∑[∑[A267182(n)]]-n`
-/

namespace A209008.P8619678094539217880
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267182 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A209008.P8619678094539217880

namespace A209008

/-- `∑[∑[A267182(n)]]-n` -/
def P8619678094539217880.Spec : Prop :=
  ∀ n, P8619678094539217880.a n = A209008 (n + 1)

end A209008

/-! ## A209008.P3780742246659943875

`A003600(n)+2-a(n-1)` with `a(0)=1`
-/

namespace A209008.P3780742246659943875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A003600 n + (2 - a (n - 1))

end

end A209008.P3780742246659943875

namespace A209008

/-- `A003600(n)+2-a(n-1)` -/
def P3780742246659943875.Spec : Prop :=
  ∀ n, P3780742246659943875.a n = A209008 (n + 1)

end A209008

/-! ## A209008.P6135572666565229232

`A000217(n)+a(n-2)+1` with `a(0)=1, a(1)=3`
-/

namespace A209008.P6135572666565229232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A000217 n + a (n - 2) + 1

end

end A209008.P6135572666565229232

namespace A209008

/-- `A000217(n)+a(n-2)+1` -/
def P6135572666565229232.Spec : Prop :=
  ∀ n, P6135572666565229232.a n = A209008 (n + 1)

end A209008

/-! ## A209008.P7586493367035322941

`A266464(n)+A004652(n)`
-/

namespace A209008.P7586493367035322941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266464 n + A004652 n

end

end A209008.P7586493367035322941

namespace A209008

/-- `A266464(n)+A004652(n)` -/
def P7586493367035322941.Spec : Prop :=
  ∀ n, P7586493367035322941.a n = A209008 (n + 1)

end A209008

/-! ## A209008.P17484437156898335298

`A391995(n)+A263807(n)`
-/

namespace A209008.P17484437156898335298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391995 n + A263807 n

end

end A209008.P17484437156898335298

namespace A209008

/-- `A391995(n)+A263807(n)` -/
def P17484437156898335298.Spec : Prop :=
  ∀ n, P17484437156898335298.a n = A209008 (n + 1)

end A209008

/-! ## A209008.P3727261041636974983

`A005744(n)-A179272(n)`
-/

namespace A209008.P3727261041636974983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005744 n - A179272 n

end

end A209008.P3727261041636974983

namespace A209008

/-- `A005744(n)-A179272(n)` -/
def P3727261041636974983.Spec : Prop :=
  ∀ n, P3727261041636974983.a n = A209008 (n + 1)

end A209008

/-! ## A209008.P15157881669298872299

`A370307(n)-A079524(n)`
-/

namespace A209008.P15157881669298872299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370307 n - A079524 n

end

end A209008.P15157881669298872299

namespace A209008

/-- `A370307(n)-A079524(n)` -/
def P15157881669298872299.Spec : Prop :=
  ∀ n, P15157881669298872299.a n = A209008 (n + 1)

end A209008

/-! ## A209008.P4493222483502724316

`A088795(n+1)+A000982(n)`
-/

namespace A209008.P4493222483502724316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088795 (n + 1) + A000982 n

end

end A209008.P4493222483502724316

namespace A209008

/-- `A088795(n+1)+A000982(n)` -/
def P4493222483502724316.Spec : Prop :=
  ∀ n, P4493222483502724316.a n = A209008 (n + 1)

end A209008

/-!
# A209009: Number of 5-bead necklaces labeled with numbers -n..n not allowing reversal, with sum zero and first and second differences in -n..n.

The programs for A209009, there is no canonical definition to state claims against.
-/

/-! ## A209009.P12803590818264150986

`A209007(∑[n+4]+11)`
-/

namespace A209009.P12803590818264150986
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209007 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A209009.P12803590818264150986

/-! ## A209009.P2546537876673513227

`A330225(A297443(n))`
-/

namespace A209009.P2546537876673513227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330225 (A297443 n).toNat

end

end A209009.P2546537876673513227

/-!
# A209010: Number of 6-bead necklaces labeled with numbers -n..n not allowing reversal, with sum zero and first and second differences in -n..n.

The programs for A209010, there is no canonical definition to state claims against.
-/

/-! ## A209010.P14139227622720264045

`A209007(A166136(n+4))`
-/

namespace A209010.P14139227622720264045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209007 (A166136 (n + 4)).toNat

end

end A209010.P14139227622720264045

/-! ## A209010.P17901377930033310244

`record[A209007(A052905(n)+11)]`
-/

namespace A209010.P17901377930033310244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209007 (A052905 n + 11).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209010.P17901377930033310244

/-!
# A209011: Number of 7-bead necklaces labeled with numbers -n..n not allowing reversal, with sum zero and first and second differences in -n..n.

The programs for A209011, there is no canonical definition to state claims against.
-/

/-! ## A209011.P17892733566158126205

`A209007(∑[n+6]+22)`
-/

namespace A209011.P17892733566158126205
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209007 (∑ j ∈ Finset.range (n + 1), f1 j + 22)

end

end A209011.P17892733566158126205

/-!
# A209012: Number of n X n 0..3 arrays with no element equal the average of immediate neighbors vertically above, diagonally above and left, and horizontally left of it.

The programs for A209012, there is no canonical definition to state claims against.
-/

/-! ## A209012.P17478972431235368390

`A209019((n+1)²+n²)`
-/

namespace A209012.P17478972431235368390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209019 ((n + 1) ^ 2 + n ^ 2)

end

end A209012.P17478972431235368390

/-!
# A209013: Number of n X 2 0..3 arrays with no element equal the average of immediate neighbors vertically above, diagonally above and left, and horizontally left of it.

The programs for A209013, there is no canonical definition to state claims against.
-/

/-! ## A209013.P16889591274200087826

`ogf((12+34x-66x^2-32x^3+44x^4-4x^5)/(1-8x-38x^2+52x^3+40x^4-44x^5+12x^6))`
-/

namespace A209013.P16889591274200087826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12, 34, -66, -32, 44, -4] [1, -8, -38, 52, 40, -44, 12] n

end

end A209013.P16889591274200087826

/-! ## A209013.P13987158996881491407

`A209019(∑[n+1]+2)`
-/

namespace A209013.P13987158996881491407
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209019 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A209013.P13987158996881491407

/-! ## A209013.P17758438320460354836

`record[gcd(A209019(n+2), A319047(n))]`
-/

namespace A209013.P17758438320460354836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A209019 (n + 2)) (A319047 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209013.P17758438320460354836

/-! ## A209013.P2118456948600661968

`record[root(A209019(n+2), A002260(n+1))]`
-/

namespace A209013.P2118456948600661968
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A209019 (n + 2) : ℝ) ^ (1 / (A002260 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209013.P2118456948600661968

/-!
# A209014: Number of n X 3 0..3 arrays with no element equal the average of immediate neighbors vertically above, diagonally above and left, and horizontally left of it.

The programs for A209014, there is no canonical definition to state claims against.
-/

/-! ## A209014.P12109716112884822371

`A209019(∑[n+2]+4)`
-/

namespace A209014.P12109716112884822371
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209019 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A209014.P12109716112884822371

/-!
# A209015: Number of nX4 0..3 arrays with no element equal the average of immediate neighbors vertically above, diagonally above and left, and horizontally left of it.

The programs for A209015, there is no canonical definition to state claims against.
-/

/-! ## A209015.P10758883075696741727

`A209019(A374004(n+1))`
-/

namespace A209015.P10758883075696741727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209019 (A374004 (n + 1)).toNat

end

end A209015.P10758883075696741727

/-! ## A209015.P14188746773405847617

`A209019(A141214(n+1))`
-/

namespace A209015.P14188746773405847617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209019 (A141214 (n + 1)).toNat

end

end A209015.P14188746773405847617

/-!
# A209016: Number of nX5 0..3 arrays with no element equal the average of immediate neighbors vertically above, diagonally above and left, and horizontally left of it.

The programs for A209016, there is no canonical definition to state claims against.
-/

/-! ## A209016.P13259930692068844731

`A209019(A374005(n+1))`
-/

namespace A209016.P13259930692068844731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209019 (A374005 (n + 1)).toNat

end

end A209016.P13259930692068844731

/-!
# A209017: Number of nX6 0..3 arrays with no element equal the average of immediate neighbors vertically above, diagonally above and left, and horizontally left of it.

The programs for A209017, there is no canonical definition to state claims against.
-/

/-! ## A209017.P9466855080075870626

`A209019(A141214(n+2)+Δ[A141214(n)])`
-/

namespace A209017.P9466855080075870626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141214 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209019 (A141214 (n + 2) + (f1 (n + 1) - f1 n)).toNat

end

end A209017.P9466855080075870626

/-!
# A209018: Number of n X 7 0..3 arrays with no element equal the average of immediate neighbors vertically above, diagonally above and left, and horizontally left of it.

The programs for A209018, there is no canonical definition to state claims against.
-/

/-! ## A209018.P1169855126705561064

`A209019(eq[6, A193592(n)])`
-/

namespace A209018.P1169855126705561064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209019 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A209018.P1169855126705561064

/-!
# A209019: T(n,k)=Number of nXk 0..3 arrays with no element equal the average of immediate neighbors vertically above, diagonally above and left, and horizontally left of it.

The programs for A209019, there is no canonical definition to state claims against.
-/

/-! ## A209019.P6372341393148389245

`A202636(n+1)-A065199(A022173(n))`
-/

namespace A209019.P6372341393148389245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202636 (n + 1) - A065199 (A022173 n).toNat

end

end A209019.P6372341393148389245

/-!
# A209021: Number of n X 2 1..5 arrays with every element value z a city block distance of exactly z from another element value z.

The programs for A209021, there is no canonical definition to state claims against.
-/

/-! ## A209021.P17064473363206748805

`A209023(∑[n+1]+2)`
-/

namespace A209021.P17064473363206748805
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209023 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A209021.P17064473363206748805

/-! ## A209021.P9899765862186456047

`record[A209023(n+3)/A121576(n)]`
-/

namespace A209021.P9899765862186456047
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A209023 (n + 3) : ℚ) / (A121576 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209021.P9899765862186456047

/-! ## A209021.P15946954715465861934

`record[root(A209023(n+2), A074909(n))]`
-/

namespace A209021.P15946954715465861934
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A209023 (n + 2) : ℝ) ^ (1 / (A074909 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209021.P15946954715465861934

/-!
# A209022: Number of nX3 1..5 arrays with every element value z a city block distance of exactly z from another element value z.

The programs for A209022, there is no canonical definition to state claims against.
-/

/-! ## A209022.P1197828077760432395

`A209023(∑[n+2]+4)`
-/

namespace A209022.P1197828077760432395
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209023 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A209022.P1197828077760432395

/-!
# A209023: T(n,k)=Number of nXk 1..5 arrays with every element value z a city block distance of exactly z from another element value z.

The programs for A209023, there is no canonical definition to state claims against.
-/

/-! ## A209023.P4565712569457312212

`A209058(A132263(n+1))`
-/

namespace A209023.P4565712569457312212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209058 (A132263 (n + 1)).toNat

end

end A209023.P4565712569457312212

/-! ## A209023.P4872871989736295619

`A209215(∑[∑[A151722(n)]])`
-/

namespace A209023.P4872871989736295619
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151722 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209215 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A209023.P4872871989736295619

/-!
# A209024: Number of n-bead necklaces labeled with numbers -n..n allowing reversal, with sum zero and first differences in -n..n.

The programs for A209024, there is no canonical definition to state claims against.
-/

/-! ## A209024.P6646924589810787710

`A209032(∑[4*n]+1)`
-/

namespace A209024.P6646924589810787710
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209032 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A209024.P6646924589810787710

/-! ## A209024.P16229254187454119790

`record[A209032(∑[A110659(n)])]`
-/

namespace A209024.P16229254187454119790
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110659 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209032 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209024.P16229254187454119790

/-! ## A209024.P14011772398053843247

`record[A209032(∑[A266722(n)])]`
-/

namespace A209024.P14011772398053843247
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266722 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209032 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209024.P14011772398053843247

/-! ## A209024.P7438981445466472255

`record[A209032(∑[A266981(n)])]`
-/

namespace A209024.P7438981445466472255
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266981 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209032 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209024.P7438981445466472255

/-!
# A209025: Number of n-bead necklaces labeled with numbers -1..1 allowing reversal, with sum zero and first differences in -1..1.

The programs for A209025, there is no canonical definition to state claims against.
-/

/-! ## A209025.P4341694056103528530

`A209032(∑[1+n])`
-/

namespace A209025.P4341694056103528530
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209032 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A209025.P4341694056103528530

/-! ## A209025.P4704175682029075598

`A085761(A215789(n+2))`
-/

namespace A209025.P4704175682029075598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085761 (A215789 (n + 2)).toNat

end

end A209025.P4704175682029075598

/-!
# A209026: Number of n-bead necklaces labeled with numbers -2..2 allowing reversal, with sum zero and first differences in -2..2.

The programs for A209026, there is no canonical definition to state claims against.
-/

/-! ## A209026.P17542914063129657816

`A209032(∑[2+n])`
-/

namespace A209026.P17542914063129657816
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209032 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A209026.P17542914063129657816

/-!
# A209027: Number of n-bead necklaces labeled with numbers -3..3 allowing reversal, with sum zero and first differences in -3..3.

The programs for A209027, there is no canonical definition to state claims against.
-/

/-! ## A209027.P492121060327065948

`A209032(∑[n+3]+1)`
-/

namespace A209027.P492121060327065948
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209032 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A209027.P492121060327065948

/-! ## A209027.P14555244532423894721

`record[A209032(A347633(n+1))]`
-/

namespace A209027.P14555244532423894721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209032 (A347633 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209027.P14555244532423894721

/-! ## A209027.P13824065139701460413

`record[A209032(eq[1, A004197(n)])]`
-/

namespace A209027.P13824065139701460413
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004197 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209032 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209027.P13824065139701460413

/-! ## A209027.P16288505602045230437

`record[A010054(n+3)*A209032(n+1)]`
-/

namespace A209027.P16288505602045230437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (n + 3) * A209032 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209027.P16288505602045230437

/-!
# A209028: Number of n-bead necklaces labeled with numbers -4..4 allowing reversal, with sum zero and first differences in -4..4.

The programs for A209028, there is no canonical definition to state claims against.
-/

/-! ## A209028.P14109147088961216882

`A209032(∑[round(acot(n)+n)+4])`
-/

namespace A209028.P14109147088961216882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ)) + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209032 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A209028.P14109147088961216882

/-!
# A209029: Number of n-bead necklaces labeled with numbers -5..5 allowing reversal, with sum zero and first differences in -5..5.

The programs for A209029, there is no canonical definition to state claims against.
-/

/-! ## A209029.P6521531060729719839

`A209032(Δ[A264443(n)])`
-/

namespace A209029.P6521531060729719839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209032 (f1 (n + 1) - f1 n).toNat

end

end A209029.P6521531060729719839

/-!
# A209030: Number of n-bead necklaces labeled with numbers -6..6 allowing reversal, with sum zero and first differences in -6..6.

The programs for A209030, there is no canonical definition to state claims against.
-/

/-! ## A209030.P6813105292199663116

`A209032(A052905(3+n))`
-/

namespace A209030.P6813105292199663116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209032 (A052905 (3 + n)).toNat

end

end A209030.P6813105292199663116

/-!
# A209031: Number of n-bead necklaces labeled with numbers -7..7 allowing reversal, with sum zero and first differences in -7..7.

The programs for A209031, there is no canonical definition to state claims against.
-/

/-! ## A209031.P4743693532232402510

`A209032(A055999(n+4))`
-/

namespace A209031.P4743693532232402510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209032 (A055999 (n + 4)).toNat

end

end A209031.P4743693532232402510

/-!
# A209032: T(n,k) is the number of n-bead necklaces labeled with numbers -k..k allowing reversal, with sum zero and first differences in -k..k.

The programs for A209032, there is no canonical definition to state claims against.
-/

/-! ## A209032.P18440081369722954134

`A120397(A189913(n))`
-/

namespace A209032.P18440081369722954134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120397 (A189913 n).toNat

end

end A209032.P18440081369722954134

/-! ## A209032.P1375974889220940606

`A001222(A214631(n)+A076450(n+1))`
-/

namespace A209032.P1375974889220940606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A214631 n + A076450 (n + 1)).toNat

end

end A209032.P1375974889220940606

/-! ## A209032.P8630880555478993435

`A232551(A128718(n+1))`
-/

namespace A209032.P8630880555478993435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232551 (A128718 (n + 1)).toNat

end

end A209032.P8630880555478993435

/-!
# A209033: Number of 5-bead necklaces labeled with numbers -n..n allowing reversal, with sum zero and first differences in -n..n.

The programs for A209033, the canonical program `A209033.P16377837220399086622` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A209033 has offset 1).

The definition of A209033 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A209033.P16377837220399086622

`ogf((2+7x+12x^2+24x^3+29x^4+32x^5+32x^6+23x^7+12x^8+9x^9-x^11+x^12)/(1-2x+2x^3-2x^4+x^5+2x^6-2x^7-x^8+2x^9-2x^10+2x^12-x^13))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A209033

/-- `ogf((2+7x+12x^2+24x^3+29x^4+32x^5+32x^6+23x^7+12x^8+9x^9-x^11+x^12)/(1-2x+2x^3-2x^4+x^5+2x^6-2x^7-x^8+2x^9-2x^10+2x^12-x^13))` -/
def P16377837220399086622.Spec : Prop :=
  ∀ n, P16377837220399086622.a n = A209033 (n + 1)

theorem P16377837220399086622.correct : P16377837220399086622.Spec := by
  intro n
  simp only [A209033, Nat.add_sub_cancel]

end A209033

/-! ## A209033.P15144747826458185526

`record[A209032(∑[n]+5)]`
-/

namespace A209033.P15144747826458185526
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209032 (∑ j ∈ Finset.range (n + 1), f2 j + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209033.P15144747826458185526

namespace A209033

/-- `record[A209032(∑[n]+5)]` -/
def P15144747826458185526.Spec : Prop :=
  ∀ n, P15144747826458185526.a n = A209033 (n + 1)

end A209033

/-! ## A209033.P446344422422517492

`A209032(∑[n+4]+11)`
-/

namespace A209033.P446344422422517492
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209032 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A209033.P446344422422517492

namespace A209033

/-- `A209032(∑[n+4]+11)` -/
def P446344422422517492.Spec : Prop :=
  ∀ n, P446344422422517492.a n = A209033 (n + 1)

end A209033

/-!
# A209034: Number of 6-bead necklaces labeled with numbers -n..n allowing reversal, with sum zero and first differences in -n..n.

The programs for A209034, there is no canonical definition to state claims against.
-/

/-! ## A209034.P4242144035614180917

`A209032(A056115(n)+21)`
-/

namespace A209034.P4242144035614180917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209032 (A056115 n + 21).toNat

end

end A209034.P4242144035614180917

/-!
# A209035: Number of 7-bead necklaces labeled with numbers -n..n allowing reversal, with sum zero and first differences in -n..n.

The programs for A209035, there is no canonical definition to state claims against.
-/

/-! ## A209035.P11699775091250952109

`A209032(eq[11, A066657(n)])`
-/

namespace A209035.P11699775091250952109
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209032 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A209035.P11699775091250952109

/-!
# A209036: Number of permutations of the multiset {1,1,2,2,....,n,n} with exactly two consecutive equal terms.

The programs for A209036, there is no canonical definition to state claims against.
-/

/-! ## A209036.P10575284691713810307

`(n+1)!*A006198(n+1)`
-/

namespace A209036.P10575284691713810307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℤ) * A006198 (n + 1)

end

end A209036.P10575284691713810307

/-! ## A209036.P6052089535854382661

`A000142(n+1)*A006198(n+1)`
-/

namespace A209036.P6052089535854382661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (n + 1) * A006198 (n + 1)

end

end A209036.P6052089535854382661

/-!
# A209040: Number of n X n 0..3 arrays with no element equal the average of immediate neighbors vertically above and horizontally left of it.

The programs for A209040, there is no canonical definition to state claims against.
-/

/-! ## A209040.P12221127471639344121

`A209047((n+1)²+n²)`
-/

namespace A209040.P12221127471639344121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209047 ((n + 1) ^ 2 + n ^ 2)

end

end A209040.P12221127471639344121

/-!
# A209041: Number of n X 2 0..3 arrays with no element equal to the average of its immediate neighbors vertically above and horizontally left.

The programs for A209041, the canonical program `A209041.P16215056534856148004` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A209041 has offset 1).

The definition of A209041 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A209041.P16215056534856148004

`ogf((12-8x-4x^2)/(1-11x+5x^2+3x^3))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A209041

/-- `ogf((12-8x-4x^2)/(1-11x+5x^2+3x^3))` -/
def P16215056534856148004.Spec : Prop :=
  ∀ n, P16215056534856148004.a n = A209041 (n + 1)

theorem P16215056534856148004.correct : P16215056534856148004.Spec := by
  intro n
  simp only [A209041, Nat.add_sub_cancel]

end A209041

/-! ## A209041.P177351236870176175

`A209047(∑[n+1]+2)`
-/

namespace A209041.P177351236870176175
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209047 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A209041.P177351236870176175

namespace A209041

/-- `A209047(∑[n+1]+2)` -/
def P177351236870176175.Spec : Prop :=
  ∀ n, P177351236870176175.a n = A209041 (n + 1)

end A209041

/-! ## A209041.P3898701527238973312

`record[gcd(A209047(n+2), A319047(n))]`
-/

namespace A209041.P3898701527238973312
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A209047 (n + 2)) (A319047 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209041.P3898701527238973312

namespace A209041

/-- `record[gcd(A209047(n+2), A319047(n))]` -/
def P3898701527238973312.Spec : Prop :=
  ∀ n, (P3898701527238973312.a n : ℤ) = A209041 (n + 1)

end A209041

/-! ## A209041.P13770252771290376331

`record[A209047(Δ[A003453(n+5)])]`
-/

namespace A209041.P13770252771290376331
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209047 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209041.P13770252771290376331

namespace A209041

/-- `record[A209047(Δ[A003453(n+5)])]` -/
def P13770252771290376331.Spec : Prop :=
  ∀ n, P13770252771290376331.a n = A209041 (n + 1)

end A209041

/-!
# A209042: Number of n X 3 0..3 arrays with no element equal the average of immediate neighbors vertically above and horizontally left of it.

The programs for A209042, there is no canonical definition to state claims against.
-/

/-! ## A209042.P5093971582147873717

`A209047(∑[n+2]+4)`
-/

namespace A209042.P5093971582147873717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209047 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A209042.P5093971582147873717

/-!
# A209043: Number of nX4 0..3 arrays with no element equal the average of immediate neighbors vertically above and horizontally left of it.

The programs for A209043, there is no canonical definition to state claims against.
-/

/-! ## A209043.P2831325375204528210

`A209047(A374004(n+1))`
-/

namespace A209043.P2831325375204528210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209047 (A374004 (n + 1)).toNat

end

end A209043.P2831325375204528210

/-! ## A209043.P5454586509502098764

`A209047(A141214(n+1))`
-/

namespace A209043.P5454586509502098764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209047 (A141214 (n + 1)).toNat

end

end A209043.P5454586509502098764

/-!
# A209044: Number of nX5 0..3 arrays with no element equal the average of immediate neighbors vertically above and horizontally left of it.

The programs for A209044, there is no canonical definition to state claims against.
-/

/-! ## A209044.P1742154655434315175

`A209047(∑[n+6]+9-2*n)`
-/

namespace A209044.P1742154655434315175
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209047 (∑ j ∈ Finset.range (n + 1), f1 j + 9 - 2 * n)

end

end A209044.P1742154655434315175

/-!
# A209045: Number of nX6 0..3 arrays with no element equal the average of immediate neighbors vertically above and horizontally left of it.

The programs for A209045, there is no canonical definition to state claims against.
-/

/-! ## A209045.P13251725959586480859

`A209047(A374007(n+1))`
-/

namespace A209045.P13251725959586480859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209047 (A374007 (n + 1)).toNat

end

end A209045.P13251725959586480859

/-!
# A209046: Number of n X 7 0..3 arrays with no element equal the average of immediate neighbors vertically above and horizontally left of it.

The programs for A209046, there is no canonical definition to state claims against.
-/

/-! ## A209046.P11224651806443291460

`A209047(eq[6, A193592(n)])`
-/

namespace A209046.P11224651806443291460
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209047 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A209046.P11224651806443291460

/-!
# A209047: T(n,k)=Number of nXk 0..3 arrays with no element equal the average of immediate neighbors vertically above and horizontally left of it.

The programs for A209047, there is no canonical definition to state claims against.
-/

/-! ## A209047.P4795292527803063195

`A256139(A239340(n+1))`
-/

namespace A209047.P4795292527803063195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256139 (A239340 (n + 1)).toNat

end

end A209047.P4795292527803063195

/-! ## A209047.P13013791032716382780

`lcm(4, A089854(A257623(n)))`
-/

namespace A209047.P13013791032716382780
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 4 (A089854 (A257623 n).toNat)

end

end A209047.P13013791032716382780

/-! ## A209047.P2088013276322970867

`A220520(A189161(n+1))+1`
-/

namespace A209047.P2088013276322970867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220520 (A189161 (n + 1)).toNat + 1

end

end A209047.P2088013276322970867

/-!
# A209048: Indices of the pentagonal numbers listed in A209049.

The programs for A209048, there is no canonical definition to state claims against.
-/

/-! ## A209048.P11980615076697620420

`fo[A259652(n+1)]+1`
-/

namespace A209048.P11980615076697620420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259652 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A209048.P11980615076697620420

/-! ## A209048.P13275859711948369822

`A083277(A209049(n))`
-/

namespace A209048.P13275859711948369822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083277 (A209049 n).toNat

end

end A209048.P13275859711948369822

/-!
# A209049: Smallest pentagonal number with n prime factors (counted with multiplicity).

The programs for A209049, there is no canonical definition to state claims against.
-/

/-! ## A209049.P9954395465008183435

`A000326(A209048(n))`
-/

namespace A209049.P9954395465008183435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000326 (A209048 n).toNat

end

end A209049.P9954395465008183435

/-!
# A209051: Number of nX1 0..6 arrays with every element value z a city block distance of exactly z from another element value z.

The programs for A209051, there is no canonical definition to state claims against.
-/

/-! ## A209051.P5971914309469672398

`A209054(∑[n]+1)`
-/

namespace A209051.P5971914309469672398
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209054 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A209051.P5971914309469672398

/-! ## A209051.P11198864192330195663

`record[A209054(A114091(n+1))]`
-/

namespace A209051.P11198864192330195663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209054 (A114091 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209051.P11198864192330195663

/-! ## A209051.P10349844831519774984

`record[A209054(Δ[A053436(n+1)])]`
-/

namespace A209051.P10349844831519774984
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053436 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209054 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209051.P10349844831519774984

/-!
# A209052: Number of nX2 0..6 arrays with every element value z a city block distance of exactly z from another element value z.

The programs for A209052, there is no canonical definition to state claims against.
-/

/-! ## A209052.P4835215245272935866

`A209054(∑[n+1]+2)`
-/

namespace A209052.P4835215245272935866
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209054 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A209052.P4835215245272935866

/-! ## A209052.P5372858947137165461

`record[A209054(A114091(n+1)+1)]`
-/

namespace A209052.P5372858947137165461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209054 (A114091 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209052.P5372858947137165461

/-! ## A209052.P7444855508540137739

`record[A209054(n+3)/A038255(n)]`
-/

namespace A209052.P7444855508540137739
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A209054 (n + 3) : ℚ) / (A038255 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209052.P7444855508540137739

/-!
# A209053: Number of nX3 0..6 arrays with every element value z a city block distance of exactly z from another element value z.

The programs for A209053, there is no canonical definition to state claims against.
-/

/-! ## A209053.P7916526039659101807

`A209054(∑[n+3]+1)`
-/

namespace A209053.P7916526039659101807
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209054 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A209053.P7916526039659101807

/-!
# A209054: T(n,k)=Number of nXk 0..6 arrays with every element value z a city block distance of exactly z from another element value z.

The programs for A209054, there is no canonical definition to state claims against.
-/

/-! ## A209054.P17728897873302197536

`A209218(∑[char[∑[n]]]²-n)`
-/

namespace A209054.P17728897873302197536
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209218 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A209054.P17728897873302197536

/-! ## A209054.P517587261933898566

`A209218(n+1)%A152957(n+1)`
-/

namespace A209054.P517587261933898566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A209218 (n + 1)) (A152957 (n + 1))

end

end A209054.P517587261933898566

/-! ## A209054.P2953426154152337537

`A292274(2^floor(n/2))+A209218(n+1)`
-/

namespace A209054.P2953426154152337537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292274 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ))).toNat + A209218 (n + 1)

end

end A209054.P2953426154152337537

/-! ## A209054.P4378123499674257011

`A209218(n+1)^A007733(2^floor(n/2))`
-/

namespace A209054.P4378123499674257011
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A209218 (n + 1) : ℚ) ^ (A007733 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ))).toNat : ℤ)

end

end A209054.P4378123499674257011

/-! ## A209054.P17303784856239088258

`A209218(n+1)+A000007(A098151(n))`
-/

namespace A209054.P17303784856239088258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209218 (n + 1) + A000007 (A098151 n).toNat

end

end A209054.P17303784856239088258

/-!
# A209056: Number of nX2 1..6 arrays with every element value z a city block distance of exactly z from another element value z.

The programs for A209056, there is no canonical definition to state claims against.
-/

/-! ## A209056.P7021401655623052434

`A209058(∑[n+1]+2)`
-/

namespace A209056.P7021401655623052434
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209058 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A209056.P7021401655623052434

/-! ## A209056.P16553260616544381095

`record[A209058(record[A162514(n)])]`
-/

namespace A209056.P16553260616544381095
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162514 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209058 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209056.P16553260616544381095

/-! ## A209056.P14571207586080598198

`record[A209058(A210489(2*(n+1)))]`
-/

namespace A209056.P14571207586080598198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209058 (A210489 (2 * (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209056.P14571207586080598198

/-!
# A209057: Number of nX3 1..6 arrays with every element value z a city block distance of exactly z from another element value z.

The programs for A209057, there is no canonical definition to state claims against.
-/

/-! ## A209057.P9158292691172123024

`A209058(∑[n+2]+4)`
-/

namespace A209057.P9158292691172123024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209058 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A209057.P9158292691172123024

/-!
# A209058: T(n,k)=Number of nXk 1..6 arrays with every element value z a city block distance of exactly z from another element value z.

The programs for A209058, there is no canonical definition to state claims against.
-/

/-! ## A209058.P16868344520838172753

`A209215(∑[char[∑[n]]]²-n)`
-/

namespace A209058.P16868344520838172753
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209215 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A209058.P16868344520838172753

/-! ## A209058.P15896782089519205996

`A209215(n+1)^A185255(n+2)!`
-/

namespace A209058.P15896782089519205996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209215 (n + 1) ^ Nat.factorial (A185255 (n + 2)).toNat

end

end A209058.P15896782089519205996

/-! ## A209058.P2000534908659589342

`A209215(n+1)%∑[A209054(n+3)]`
-/

namespace A209058.P2000534908659589342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209054 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A209215 (n + 1)) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A209058.P2000534908659589342

/-! ## A209058.P108255908087446110

`A296364(2^floor(n/2))+A209215(n+1)`
-/

namespace A209058.P108255908087446110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296364 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ))).toNat + A209215 (n + 1)

end

end A209058.P108255908087446110

/-! ## A209058.P11231284995039633731

`A057427(2^floor(n/2))*A209215(n+1)`
-/

namespace A209058.P11231284995039633731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ))).toNat * A209215 (n + 1)

end

end A209058.P11231284995039633731

/-!
# A209061: Exponentially squarefree numbers.

The programs for A209061, the canonical program `A209061.P16956751986298849818` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A209061 has offset 1).

The definition of A209061 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9560 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A209061.P1138883192821169578

`eq[1, A072411(A072411(n+1))]+1`
-/

namespace A209061.P1138883192821169578
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072411 (A072411 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A209061.P1138883192821169578

namespace A209061

/-- `eq[1, A072411(A072411(n+1))]+1` -/
def P1138883192821169578.Spec : Prop :=
  ∀ n, (P1138883192821169578.a n : ℤ) = A209061 (n + 1)

end A209061

/-! ## A209061.P8623327878699317799

`record[A338782(1+n)]`
-/

namespace A209061.P8623327878699317799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338782 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209061.P8623327878699317799

namespace A209061

/-- `record[A338782(1+n)]` -/
def P8623327878699317799.Spec : Prop :=
  ∀ n, P8623327878699317799.a n = A209061 (n + 1)

end A209061

/-! ## A209061.P14325553693089467177

`record[A365683(1+n)]`
-/

namespace A209061.P14325553693089467177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365683 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209061.P14325553693089467177

namespace A209061

/-- `record[A365683(1+n)]` -/
def P14325553693089467177.Spec : Prop :=
  ∀ n, P14325553693089467177.a n = A209061 (n + 1)

end A209061

/-! ## A209061.P11433413899837549622

`record[A383761(n+1)]`
-/

namespace A209061.P11433413899837549622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383761 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209061.P11433413899837549622

namespace A209061

/-- `record[A383761(n+1)]` -/
def P11433413899837549622.Spec : Prop :=
  ∀ n, P11433413899837549622.a n = A209061 (n + 1)

end A209061

/-! ## A209061.P15749963937764523003

`record[A383764(1+n)]`
-/

namespace A209061.P15749963937764523003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383764 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209061.P15749963937764523003

namespace A209061

/-- `record[A383764(1+n)]` -/
def P15749963937764523003.Spec : Prop :=
  ∀ n, P15749963937764523003.a n = A209061 (n + 1)

end A209061

/-! ## A209061.P17435529970204730948

`eq[1, A370598(n+1)]+1`
-/

namespace A209061.P17435529970204730948
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370598 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A209061.P17435529970204730948

namespace A209061

/-- `eq[1, A370598(n+1)]+1` -/
def P17435529970204730948.Spec : Prop :=
  ∀ n, (P17435529970204730948.a n : ℤ) = A209061 (n + 1)

end A209061

/-! ## A209061.P12602209034661752747

`lt[A185102(n+1), 3]+1`
-/

namespace A209061.P12602209034661752747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185102 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A209061.P12602209034661752747

namespace A209061

/-- `lt[A185102(n+1), 3]+1` -/
def P12602209034661752747.Spec : Prop :=
  ∀ n, (P12602209034661752747.a n : ℤ) = A209061 (n + 1)

end A209061

/-! ## A209061.P14526251403866568749

`eq[1, A166234(n+1)²]+1`
-/

namespace A209061.P14526251403866568749
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166234 (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A209061.P14526251403866568749

namespace A209061

/-- `eq[1, A166234(n+1)²]+1` -/
def P14526251403866568749.Spec : Prop :=
  ∀ n, (P14526251403866568749.a n : ℤ) = A209061 (n + 1)

end A209061

/-! ## A209061.P4431973517504422321

`eq[n, A338782(A028310(n))]`
-/

namespace A209061.P4431973517504422321
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338782 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A209061.P4431973517504422321

namespace A209061

/-- `eq[n, A338782(A028310(n))]` -/
def P4431973517504422321.Spec : Prop :=
  ∀ n, (P4431973517504422321.a n : ℤ) = A209061 (n + 1)

end A209061

/-! ## A209061.P12850064690813719643

`lt[A004525(n), A338782(n+1)]+1`
-/

namespace A209061.P12850064690813719643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338782 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A209061.P12850064690813719643

namespace A209061

/-- `lt[A004525(n), A338782(n+1)]+1` -/
def P12850064690813719643.Spec : Prop :=
  ∀ n, (P12850064690813719643.a n : ℤ) = A209061 (n + 1)

end A209061

/-! ## A209061.P18393071099157958275

`record[(n+1)/A308993(A308993(n+1))]`
-/

namespace A209061.P18393071099157958275
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A308993 (A308993 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209061.P18393071099157958275

namespace A209061

/-- `record[(n+1)/A308993(A308993(n+1))]` -/
def P18393071099157958275.Spec : Prop :=
  ∀ n, P18393071099157958275.a n = (A209061 (n + 1) : ℚ)

end A209061

/-! ## A209061.P16956751986298849818

`eq[A049419(n+1), A278908(n+1)]+1`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A209061

/-- `eq[A049419(n+1), A278908(n+1)]+1` -/
def P16956751986298849818.Spec : Prop :=
  ∀ n, (P16956751986298849818.a n : ℤ) = A209061 (n + 1)

theorem P16956751986298849818.correct : P16956751986298849818.Spec := by
  intro n
  simp only [A209061, Nat.add_sub_cancel]

end A209061

/-!
# A209062: Consider all numbers n_1 = n, n_2, ..., n_k obtained from n by permutations of its digits (n_i could begin with 0 except for n_1). Then a(n) is the number of distinct primes dividing at least one from them.

The programs for A209062, there is no canonical definition to state claims against.
-/

/-! ## A209062.P7325149185463927812

`∑{p}[A061147(1+n), A000001(#)]`
-/

namespace A209062.P7325149185463927812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061147 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A000001 p

end

end A209062.P7325149185463927812

/-! ## A209062.P14866657418940045278

`∑{p}[A061147(1+n), A001055(#)]`
-/

namespace A209062.P14866657418940045278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061147 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A001055 p

end

end A209062.P14866657418940045278

/-! ## A209062.P16404501014103896392

`∑{p}[A061147(1+n), A001221(#)]`
-/

namespace A209062.P16404501014103896392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061147 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A001221 p

end

end A209062.P16404501014103896392

/-! ## A209062.P15790707340562535518

`∑{p}[A061147(n+1), A001222(#)]`
-/

namespace A209062.P15790707340562535518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061147 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A001222 p

end

end A209062.P15790707340562535518

/-! ## A209062.P5745964303004579617

`∑{p}[A061147(n+1), A003415(#)]`
-/

namespace A209062.P5745964303004579617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061147 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A003415 p

end

end A209062.P5745964303004579617

/-! ## A209062.P2330676038045948008

`∑{p}[A061147(n+1), A008480(#)]`
-/

namespace A209062.P2330676038045948008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061147 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A008480 p

end

end A209062.P2330676038045948008

/-! ## A209062.P12395214213615241878

`∑{p}[A061147(n+1), A014648(#)]`
-/

namespace A209062.P12395214213615241878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061147 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A014648 p

end

end A209062.P12395214213615241878

/-! ## A209062.P11973946587358025839

`∑{p}[A061147(n+1), A074206(#)]`
-/

namespace A209062.P11973946587358025839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061147 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A074206 p

end

end A209062.P11973946587358025839

/-! ## A209062.P11756296720335033319

`A001222(∏{p}[A061147(n+1), #])`
-/

namespace A209062.P11756296720335033319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061147 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A209062.P11756296720335033319

/-! ## A209062.P5420487003154691454

`∑{e}[A061147(n+1), A047726(#)]`
-/

namespace A209062.P5420487003154691454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061147 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A047726 (Nat.factorization (f1 n).natAbs p)

end

end A209062.P5420487003154691454

/-! ## A209062.P3773822283715411913

`∑{e}[A061147(n+1), A053632(#)]`
-/

namespace A209062.P3773822283715411913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061147 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A053632 (Nat.factorization (f1 n).natAbs p)

end

end A209062.P3773822283715411913

/-! ## A209062.P15067275526054127943

`∑{e}[A061147(n+1), A061901(#)]`
-/

namespace A209062.P15067275526054127943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061147 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A061901 (Nat.factorization (f1 n).natAbs p)

end

end A209062.P15067275526054127943

/-! ## A209062.P13537343492974771983

`∑{e}[A061147(n+1), A067032(#)]`
-/

namespace A209062.P13537343492974771983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061147 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A067032 (Nat.factorization (f1 n).natAbs p)

end

end A209062.P13537343492974771983

/-! ## A209062.P2104708344973624692

`∑{e}[A061147(n+1), A146284(#)]`
-/

namespace A209062.P2104708344973624692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061147 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A146284 (Nat.factorization (f1 n).natAbs p)

end

end A209062.P2104708344973624692

/-! ## A209062.P8446736367644823317

`A001221(A061147(n+1))`
-/

namespace A209062.P8446736367644823317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A061147 (n + 1)).toNat

end

end A209062.P8446736367644823317

/-! ## A209062.P12141486585123396477

`A087624(A061205(n+1))`
-/

namespace A209062.P12141486585123396477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087624 (A061205 (n + 1)).toNat

end

end A209062.P12141486585123396477

/-! ## A209062.P1551551174356604778

`∑{p}[A068634(n+1), A334924(#)]`
-/

namespace A209062.P1551551174356604778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068634 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A334924 p

end

end A209062.P1551551174356604778

/-! ## A209062.P14675309994650293902

`∑{p}[A068634(n+1), A071028(#²)]`
-/

namespace A209062.P14675309994650293902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068634 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A071028 (p ^ 2)

end

end A209062.P14675309994650293902

/-! ## A209062.P15005509453316975763

`∑{p}[A068634(n+1), A087624(#²)]`
-/

namespace A209062.P15005509453316975763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068634 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A087624 (p ^ 2)

end

end A209062.P15005509453316975763

/-!
# A209063: Let p = A099180(n) be the n-th prime which is greater than its reversal p'; a(n) = number of ways to write p as a multiple of p' +- q where q is a prime < p.

The programs for A209063, there is no canonical definition to state claims against.
-/

/-! ## A209063.P6759605339722008786

`A209915(A000720(A099180(n+1)))`
-/

namespace A209063.P6759605339722008786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209915 (A000720 (A099180 (n + 1)).toNat).toNat

end

end A209063.P6759605339722008786

/-!
# A209064: Numbers k whose divisors, when expressed in binary, have lengths 1 to tau(k).

The programs for A209064, there is no canonical definition to state claims against.
-/

/-! ## A209064.P10198274419764183603

`A135772(A316521(n+1)%A135791(n+1))`
-/

namespace A209064.P10198274419764183603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135772 (Int.tmod (A316521 (n + 1)) (A135791 (n + 1))).toNat

end

end A209064.P10198274419764183603

/-! ## A209064.P15090421891312415108

`∩[A135772(n+1), A232012(n+1)]`
-/

namespace A209064.P15090421891312415108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135772 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232012 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A209064.P15090421891312415108

/-! ## A209064.P1250717094179523197

`∩[A135772(n+1), A238369(n+1)]`
-/

namespace A209064.P1250717094179523197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135772 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238369 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A209064.P1250717094179523197

/-! ## A209064.P17877865732182057857

`∩[A135772(n+1), A322554(n+1)]`
-/

namespace A209064.P17877865732182057857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135772 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322554 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A209064.P17877865732182057857

/-! ## A209064.P12879345756180832499

`∩[A135772(n+1), A335467(n+1)]`
-/

namespace A209064.P12879345756180832499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135772 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335467 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A209064.P12879345756180832499

/-!
# A209065: Number of n-bead necklaces labeled with numbers -n..n not allowing reversal, with sum zero and avoiding the pattern z z+1 z+2.

The programs for A209065, there is no canonical definition to state claims against.
-/

/-! ## A209065.P12959166030852877095

`A209073(∑[4*n]+1)`
-/

namespace A209065.P12959166030852877095
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209073 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A209065.P12959166030852877095

/-! ## A209065.P4592382631993775606

`∏{digits}[n, A209073(A001844(#))]`
-/

namespace A209065.P4592382631993775606
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A209073 (A001844 x).toNat).prod

end

end A209065.P4592382631993775606

/-! ## A209065.P11735040839538881333

`record[A209073(Δ[A235355(n)])]`
-/

namespace A209065.P11735040839538881333
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209073 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209065.P11735040839538881333

/-! ## A209065.P17388003409009312517

`record[A209073(A178218(n+1))]`
-/

namespace A209065.P17388003409009312517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209073 (A178218 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209065.P17388003409009312517

/-!
# A209066: Number of n-bead necklaces labeled with numbers -1..1 not allowing reversal, with sum zero and avoiding the pattern z z+1 z+2.

The programs for A209066, there is no canonical definition to state claims against.
-/

/-! ## A209066.P1972980752284222609

`A209073(∑[1+n])`
-/

namespace A209066.P1972980752284222609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209073 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A209066.P1972980752284222609

/-!
# A209067: Number of n-bead necklaces labeled with numbers -2..2 not allowing reversal, with sum zero and avoiding the pattern z z+1 z+2.

The programs for A209067, there is no canonical definition to state claims against.
-/

/-! ## A209067.P12940840093524706413

`A209073(∑[2+n])`
-/

namespace A209067.P12940840093524706413
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209073 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A209067.P12940840093524706413

/-! ## A209067.P136857616952518750

`record[A209073(A198455(n+1))]`
-/

namespace A209067.P136857616952518750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209073 (A198455 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209067.P136857616952518750

/-! ## A209067.P3261080333893090159

`record[A209073(eq[1, A053616(n)])]`
-/

namespace A209067.P3261080333893090159
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053616 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209073 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209067.P3261080333893090159

/-! ## A209067.P8303167539825598114

`record[A209073(eq[2, A336534(n)])]`
-/

namespace A209067.P8303167539825598114
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336534 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209073 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209067.P8303167539825598114

/-! ## A209067.P3952617731152480290

`record[A209073(A209268(2*(n+1)))]`
-/

namespace A209067.P3952617731152480290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209073 (A209268 (2 * (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209067.P3952617731152480290

/-!
# A209068: Number of n-bead necklaces labeled with numbers -3..3 not allowing reversal, with sum zero and avoiding the pattern z z+1 z+2.

The programs for A209068, there is no canonical definition to state claims against.
-/

/-! ## A209068.P8009187603129988990

`A209073(∑[n+3]+1)`
-/

namespace A209068.P8009187603129988990
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209073 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A209068.P8009187603129988990

/-! ## A209068.P13474741262714476252

`record[A209073(A198464(n+1))]`
-/

namespace A209068.P13474741262714476252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209073 (A198464 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209068.P13474741262714476252

/-! ## A209068.P4676912584138437187

`record[A209073(A198455(n+1)-1)]`
-/

namespace A209068.P4676912584138437187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209073 (A198455 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209068.P4676912584138437187

/-!
# A209069: Number of n-bead necklaces labeled with numbers -4..4 not allowing reversal, with sum zero and avoiding the pattern z z+1 z+2.

The programs for A209069, there is no canonical definition to state claims against.
-/

/-! ## A209069.P6885163375648067645

`A209073(Δ[n²]+∑[n+2]+4)`
-/

namespace A209069.P6885163375648067645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209073 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + ((∑ j ∈ Finset.range (n + 1), f2 j + 4 : ℕ) : ℤ)).toNat

end

end A209069.P6885163375648067645

/-! ## A209069.P623997397408262957

`record[A209073(eq[2, A053616(n+1)])]`
-/

namespace A209069.P623997397408262957
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053616 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209073 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209069.P623997397408262957

/-!
# A209070: Number of n-bead necklaces labeled with numbers -5..5 not allowing reversal, with sum zero and avoiding the pattern z z+1 z+2.

The programs for A209070, there is no canonical definition to state claims against.
-/

/-! ## A209070.P10146904031022695355

`A209073(Δ[A264443(n)])`
-/

namespace A209070.P10146904031022695355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209073 (f1 (n + 1) - f1 n).toNat

end

end A209070.P10146904031022695355

/-!
# A209071: Number of n-bead necklaces labeled with numbers -6..6 not allowing reversal, with sum zero and avoiding the pattern z z+1 z+2.

The programs for A209071, there is no canonical definition to state claims against.
-/

/-! ## A209071.P4324676753251901040

`A209073(A052905(n+3))`
-/

namespace A209071.P4324676753251901040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209073 (A052905 (n + 3)).toNat

end

end A209071.P4324676753251901040

/-!
# A209072: Number of n-bead necklaces labeled with numbers -7..7 not allowing reversal, with sum zero and avoiding the pattern z z+1 z+2.

The programs for A209072, there is no canonical definition to state claims against.
-/

/-! ## A209072.P14651022233379847384

`A209073(C(n+7, 2)+n+1)`
-/

namespace A209072.P14651022233379847384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209073 (Nat.choose (n + 7) 2 + (n + 1))

end

end A209072.P14651022233379847384

/-!
# A209073: T(n,k) = number of n-bead necklaces labeled with numbers -k..k not allowing reversal, with sum zero and avoiding the pattern z z+1 z+2.

The programs for A209073, there is no canonical definition to state claims against.
-/

/-! ## A209073.P9008527467591849636

`A336107(A336096(n+1))+A208945(n+1)`
-/

namespace A209073.P9008527467591849636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336107 (A336096 (n + 1)).toNat + A208945 (n + 1)

end

end A209073.P9008527467591849636

/-! ## A209073.P1501918928634065813

`A208945(n+1)+A000122(A121036(2*(n+1)))`
-/

namespace A209073.P1501918928634065813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208945 (n + 1) + A000122 (A121036 (2 * (n + 1))).toNat

end

end A209073.P1501918928634065813

/-! ## A209073.P9679207353092810665

`A208945(n+1)+A018843(A125778(2*n+1))`
-/

namespace A209073.P9679207353092810665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208945 (n + 1) + A018843 (A125778 (2 * n + 1)).toNat

end

end A209073.P9679207353092810665

/-!
# A209074: Number of 5-bead necklaces labeled with numbers -n..n not allowing reversal, with sum zero and avoiding the pattern z z+1 z+2.

The programs for A209074, the canonical program `A209074.P2512448989783975764` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A209074 has offset 1).

The definition of A209074 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A209074.P2512448989783975764

`ogf((8+46x+90x^2+132x^3+128x^4+98x^5+42x^6+8x^7)/(1-3x+3x^2-2x^3+2x^4-2x^6+2x^7-3x^8+3x^9-x^10))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A209074

/-- `ogf((8+46x+90x^2+132x^3+128x^4+98x^5+42x^6+8x^7)/(1-3x+3x^2-2x^3+2x^4-2x^6+2x^7-3x^8+3x^9-x^10))` -/
def P2512448989783975764.Spec : Prop :=
  ∀ n, P2512448989783975764.a n = A209074 (n + 1)

theorem P2512448989783975764.correct : P2512448989783975764.Spec := by
  intro n
  simp only [A209074, Nat.add_sub_cancel]

end A209074

/-! ## A209074.P5651903673012030996

`A208947(1+n)+and(2, n+1)`
-/

namespace A209074.P5651903673012030996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208947 (1 + n) + (Nat.land 2 (n + 1) : ℤ)

end

end A209074.P5651903673012030996

namespace A209074

/-- `A208947(1+n)+and(2, n+1)` -/
def P5651903673012030996.Spec : Prop :=
  ∀ n, P5651903673012030996.a n = A209074 (n + 1)

end A209074

/-! ## A209074.P7186964717297371702

`A208947(n+1)+A002378(n)%4`
-/

namespace A209074.P7186964717297371702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208947 (n + 1) + Int.tmod (A002378 n) 4

end

end A209074.P7186964717297371702

namespace A209074

/-- `A208947(n+1)+A002378(n)%4` -/
def P7186964717297371702.Spec : Prop :=
  ∀ n, P7186964717297371702.a n = A209074 (n + 1)

end A209074

/-! ## A209074.P14300828384318081636

`A208947(n+1)+A027689(n)%4`
-/

namespace A209074.P14300828384318081636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208947 (n + 1) + Int.tmod (A027689 n) 4

end

end A209074.P14300828384318081636

namespace A209074

/-- `A208947(n+1)+A027689(n)%4` -/
def P14300828384318081636.Spec : Prop :=
  ∀ n, P14300828384318081636.a n = A209074 (n + 1)

end A209074

/-! ## A209074.P10138253825691972591

`(A209117(n+1)+A208599(n+1))/2`
-/

namespace A209074.P10138253825691972591
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A209117 (n + 1) + A208599 (n + 1) : ℚ) / 2

end

end A209074.P10138253825691972591

namespace A209074

/-- `(A209117(n+1)+A208599(n+1))/2` -/
def P10138253825691972591.Spec : Prop :=
  ∀ n, P10138253825691972591.a n = (A209074 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P10138253825691972591.correct : P10138253825691972591.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A209074, Nat.add_sub_cancel, A209074.P10138253825691972591.a, A209074.P2512448989783975764.a, A208599, A208599.P15681120900452706595.a, A209117, A209117.P5530710580226521922.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [8, 46, 90, 132, 128, 98, 42, 8] [1, -3, 3, -2, 2, 0, -2, 2, -3, 3, -1] [1] [1, -3, 3, -2, 2, 0, -2, 2, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 10 - 1 = m + 9 by omega, show m + 11 - 1 = m + 10 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [5, 48, 87, 137, 127, 103, 39, 5, 2, -1] [1, -3, 3, -2, 2, 0, -2, 2, -3, 3, -1] [1] [1, -3, 3, -2, 2, 0, -2, 2, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [11, 22, 16, -4, 1] [1, -5, 10, -10, 5, -1] [1, 2, 3, 3, 2, 1] [1, -3, 3, -2, 2, 0, -2, 2, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A209074

/-! ## A209074.P5428696896458604901

`(A209117(n+1)+ceil(A083669(n+1)/5))/2`
-/

namespace A209074.P5428696896458604901
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A209117 (n + 1) + ⌈(A083669 (n + 1) : ℚ) / 5⌉ : ℚ) / 2

end

end A209074.P5428696896458604901

namespace A209074

/-- `(A209117(n+1)+ceil(A083669(n+1)/5))/2` -/
def P5428696896458604901.Spec : Prop :=
  ∀ n, P5428696896458604901.a n = (A209074 (n + 1) : ℚ)

end A209074

/-! ## A209074.P107471626969592571

`A208947(n+1)+A010673(A110654(n))`
-/

namespace A209074.P107471626969592571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208947 (n + 1) + A010673 (A110654 n).toNat

end

end A209074.P107471626969592571

namespace A209074

/-- `A208947(n+1)+A010673(A110654(n))` -/
def P107471626969592571.Spec : Prop :=
  ∀ n, P107471626969592571.a n = A209074 (n + 1)

end A209074

/-! ## A209074.P14019312358782819368

`A208947(n+1)+A010673(A003188(n))`
-/

namespace A209074.P14019312358782819368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208947 (n + 1) + A010673 (A003188 n).toNat

end

end A209074.P14019312358782819368

namespace A209074

/-- `A208947(n+1)+A010673(A003188(n))` -/
def P14019312358782819368.Spec : Prop :=
  ∀ n, P14019312358782819368.a n = A209074 (n + 1)

end A209074

/-! ## A209074.P17147323041500831878

`A208947(n+1)+A199398(A027689(n))`
-/

namespace A209074.P17147323041500831878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208947 (n + 1) + A199398 (A027689 n).toNat

end

end A209074.P17147323041500831878

namespace A209074

/-- `A208947(n+1)+A199398(A027689(n))` -/
def P17147323041500831878.Spec : Prop :=
  ∀ n, P17147323041500831878.a n = A209074 (n + 1)

end A209074

/-!
# A209075: Number of 6-bead necklaces labeled with numbers -n..n not allowing reversal, with sum zero and avoiding the pattern z z+1 z+2.

The programs for A209075, the canonical program `A209075.P3821020708063142833` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A209075 has offset 1).

The definition of A209075 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A209075.P3821020708063142833

`ogf((19+170x+330x^2+355x^3+161x^4+30x^5-16x^6+9x^7-2x^8)/(1-5x+10x^2-11x^3+10x^4-11x^5+10x^6-5x^7+x^8))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A209075

/-- `ogf((19+170x+330x^2+355x^3+161x^4+30x^5-16x^6+9x^7-2x^8)/(1-5x+10x^2-11x^3+10x^4-11x^5+10x^6-5x^7+x^8))` -/
def P3821020708063142833.Spec : Prop :=
  ∀ n, P3821020708063142833.a n = A209075 (n + 1)

theorem P3821020708063142833.correct : P3821020708063142833.Spec := by
  intro n
  simp only [A209075, Nat.add_sub_cancel]

end A209075

/-! ## A209075.P4835928555589858989

`A208948(n+1)-abs(1-n)+n`
-/

namespace A209075.P4835928555589858989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208948 (n + 1) - |1 - (n : ℤ)| + (n : ℤ)

end

end A209075.P4835928555589858989

namespace A209075

/-- `A208948(n+1)-abs(1-n)+n` -/
def P4835928555589858989.Spec : Prop :=
  ∀ n, P4835928555589858989.a n = A209075 (n + 1)

end A209075

/-! ## A209075.P8295706588816696938

`A208948(n+1)+A158388(n)`
-/

namespace A209075.P8295706588816696938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208948 (n + 1) + A158388 n

end

end A209075.P8295706588816696938

namespace A209075

/-- `A208948(n+1)+A158388(n)` -/
def P8295706588816696938.Spec : Prop :=
  ∀ n, P8295706588816696938.a n = A209075 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P8295706588816696938.correct : P8295706588816696938.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A209075, Nat.add_sub_cancel, A209075.P8295706588816696938.a, A209075.P3821020708063142833.a, A158388, A158388.P823335204625964685.a, A208948, A208948.P9936264504585071277.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [19, 170, 330, 355, 161, 30, -16, 9, -2] [1, -5, 10, -11, 10, -11, 10, -5, 1] [1] [1, -5, 10, -11, 10, -11, 10, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 10 - 1 = m + 9 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [20, 164, 344, 338, 176, 14] [1, -5, 10, -11, 10, -11, 10, -5, 1] [1] [1, -5, 10, -11, 10, -11, 10, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [-1, 2] [1, -1] [1, -4, 6, -5, 5, -6, 4, -1] [1, -5, 10, -11, 10, -11, 10, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A209075

/-! ## A209075.P2639068648327534674

`A208948(n+1)+1-A000038(n)`
-/

namespace A209075.P2639068648327534674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208948 (n + 1) + (1 - A000038 n)

end

end A209075.P2639068648327534674

namespace A209075

/-- `A208948(n+1)+1-A000038(n)` -/
def P2639068648327534674.Spec : Prop :=
  ∀ n, P2639068648327534674.a n = A209075 (n + 1)

end A209075

/-! ## A209075.P9286637035496066654

`A208948(n+1)-A153881(n+1)`
-/

namespace A209075.P9286637035496066654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208948 (n + 1) - A153881 (n + 1)

end

end A209075.P9286637035496066654

namespace A209075

/-- `A208948(n+1)-A153881(n+1)` -/
def P9286637035496066654.Spec : Prop :=
  ∀ n, P9286637035496066654.a n = A209075 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P9286637035496066654.correct : P9286637035496066654.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A209075, Nat.add_sub_cancel, A209075.P9286637035496066654.a, A209075.P3821020708063142833.a, A153881, A153881.P15530675202416649288.a, A208948, A208948.P9936264504585071277.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [19, 170, 330, 355, 161, 30, -16, 9, -2] [1, -5, 10, -11, 10, -11, 10, -5, 1] [1] [1, -5, 10, -11, 10, -11, 10, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 10 - 1 = m + 9 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [20, 164, 344, 338, 176, 14] [1, -5, 10, -11, 10, -11, 10, -5, 1] [1] [1, -5, 10, -11, 10, -11, 10, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, -2] [1, -1] [1, -4, 6, -5, 5, -6, 4, -1] [1, -5, 10, -11, 10, -11, 10, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A209075

/-! ## A209075.P201929934299370170

`A208948(n+1)+A014111(C(2, n²))`
-/

namespace A209075.P201929934299370170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208948 (n + 1) + A014111 (Nat.choose 2 (n ^ 2))

end

end A209075.P201929934299370170

namespace A209075

/-- `A208948(n+1)+A014111(C(2, n²))` -/
def P201929934299370170.Spec : Prop :=
  ∀ n, P201929934299370170.a n = A209075 (n + 1)

end A209075

/-! ## A209075.P4516575857199902786

`A208948(n+1)+(-1)^A000010(n+2)`
-/

namespace A209075.P4516575857199902786
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208948 (n + 1) : ℚ) + (-1 : ℚ) ^ (A000010 (n + 2) : ℤ)

end

end A209075.P4516575857199902786

namespace A209075

/-- `A208948(n+1)+(-1)^A000010(n+2)` -/
def P4516575857199902786.Spec : Prop :=
  ∀ n, P4516575857199902786.a n = (A209075 (n + 1) : ℚ)

end A209075

/-! ## A209075.P5514714169656140088

`A208948(n+1)-A008683(A002233(n+1))`
-/

namespace A209075.P5514714169656140088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208948 (n + 1) - A008683 (A002233 (n + 1)).toNat

end

end A209075.P5514714169656140088

namespace A209075

/-- `A208948(n+1)-A008683(A002233(n+1))` -/
def P5514714169656140088.Spec : Prop :=
  ∀ n, P5514714169656140088.a n = A209075 (n + 1)

end A209075

/-! ## A209075.P3361947889620704501

`A208948(n+1)-A008836(A006530(n+1))`
-/

namespace A209075.P3361947889620704501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208948 (n + 1) - A008836 (A006530 (n + 1)).toNat

end

end A209075.P3361947889620704501

namespace A209075

/-- `A208948(n+1)-A008836(A006530(n+1))` -/
def P3361947889620704501.Spec : Prop :=
  ∀ n, P3361947889620704501.a n = A209075 (n + 1)

end A209075

/-! ## A209075.P15415257587283775079

`A208948(n+1)-A008836(A020639(n+1))`
-/

namespace A209075.P15415257587283775079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208948 (n + 1) - A008836 (A020639 (n + 1)).toNat

end

end A209075.P15415257587283775079

namespace A209075

/-- `A208948(n+1)-A008836(A020639(n+1))` -/
def P15415257587283775079.Spec : Prop :=
  ∀ n, P15415257587283775079.a n = A209075 (n + 1)

end A209075

/-! ## A209075.P13875542025150204059

`A208948(n+1)-A008683(A027746(n+1))`
-/

namespace A209075.P13875542025150204059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208948 (n + 1) - A008683 (A027746 (n + 1)).toNat

end

end A209075.P13875542025150204059

namespace A209075

/-- `A208948(n+1)-A008683(A027746(n+1))` -/
def P13875542025150204059.Spec : Prop :=
  ∀ n, P13875542025150204059.a n = A209075 (n + 1)

end A209075

/-! ## A209075.P11508878033123455656

`A208948(n+1)-A008683(A008578(n+1))`
-/

namespace A209075.P11508878033123455656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208948 (n + 1) - A008683 (A008578 (n + 1)).toNat

end

end A209075.P11508878033123455656

namespace A209075

/-- `A208948(n+1)-A008683(A008578(n+1))` -/
def P11508878033123455656.Spec : Prop :=
  ∀ n, P11508878033123455656.a n = A209075 (n + 1)

end A209075

/-! ## A209075.P11112114980144736868

`A208948(n+1)-A008683(A006005(n+1))`
-/

namespace A209075.P11112114980144736868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208948 (n + 1) - A008683 (A006005 (n + 1)).toNat

end

end A209075.P11112114980144736868

namespace A209075

/-- `A208948(n+1)-A008683(A006005(n+1))` -/
def P11112114980144736868.Spec : Prop :=
  ∀ n, P11112114980144736868.a n = A209075 (n + 1)

end A209075

/-! ## A209075.P5526793079892445739

`A208948(n+1)-A086831(A000040(n+1))`
-/

namespace A209075.P5526793079892445739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208948 (n + 1) - A086831 (A000040 (n + 1)).toNat

end

end A209075.P5526793079892445739

namespace A209075

/-- `A208948(n+1)-A086831(A000040(n+1))` -/
def P5526793079892445739.Spec : Prop :=
  ∀ n, P5526793079892445739.a n = A209075 (n + 1)

end A209075

/-! ## A209075.P4288379496389065303

`A208948(n+1)+A008683(2*A006005(n+1))`
-/

namespace A209075.P4288379496389065303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208948 (n + 1) + A008683 (2 * A006005 (n + 1)).toNat

end

end A209075.P4288379496389065303

namespace A209075

/-- `A208948(n+1)+A008683(2*A006005(n+1))` -/
def P4288379496389065303.Spec : Prop :=
  ∀ n, P4288379496389065303.a n = A209075 (n + 1)

end A209075

/-! ## A209075.P14211454197116352993

`A208948(n+1)+A008836(2*A006530(n+1))`
-/

namespace A209075.P14211454197116352993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208948 (n + 1) + A008836 (2 * A006530 (n + 1)).toNat

end

end A209075.P14211454197116352993

namespace A209075

/-- `A208948(n+1)+A008836(2*A006530(n+1))` -/
def P14211454197116352993.Spec : Prop :=
  ∀ n, P14211454197116352993.a n = A209075 (n + 1)

end A209075

/-! ## A209075.P8770433588136179094

`A208948(n+1)+A008836(2*A020639(n+1))`
-/

namespace A209075.P8770433588136179094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208948 (n + 1) + A008836 (2 * A020639 (n + 1)).toNat

end

end A209075.P8770433588136179094

namespace A209075

/-- `A208948(n+1)+A008836(2*A020639(n+1))` -/
def P8770433588136179094.Spec : Prop :=
  ∀ n, P8770433588136179094.a n = A209075 (n + 1)

end A209075

/-! ## A209075.P15248089440196082638

`A208948(n+1)-A260196(2*n)`
-/

namespace A209075.P15248089440196082638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208948 (n + 1) - A260196 (2 * n)

end

end A209075.P15248089440196082638

namespace A209075

/-- `A208948(n+1)-A260196(2*n)` -/
def P15248089440196082638.Spec : Prop :=
  ∀ n, P15248089440196082638.a n = A209075 (n + 1)

end A209075

/-!
# A209076: Number of 7-bead necklaces labeled with numbers -n..n not allowing reversal, with sum zero and avoiding the pattern z z+1 z+2.

The programs for A209076, there is no canonical definition to state claims against.
-/

/-! ## A209076.P6293112650052094147

`A209073(C(n+7, 2)+7)`
-/

namespace A209076.P6293112650052094147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209073 (Nat.choose (n + 7) 2 + 7)

end

end A209076.P6293112650052094147

/-!
# A209078: Conjectured list of values of n such that the Diophantine equation a^4 + b^4 = n*c^2 has infinitely many solutions with 0 < a < b.

The programs for A209078, there is no canonical definition to state claims against.
-/

/-! ## A209078.P16418845605436009031

`∩[A155561(n+1), A375474(n+1)]`
-/

namespace A209078.P16418845605436009031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155561 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375474 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A209078.P16418845605436009031

/-!
# A209079: Integer part of sigma(m)*phi(m)/m for colossally abundant numbers m.

The programs for A209079, there is no canonical definition to state claims against.
-/

/-! ## A209079.P12937018044804032968

`A209281(n+1)+A122651(A099453(n))`
-/

namespace A209079.P12937018044804032968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209281 (n + 1) + A122651 (A099453 n).toNat

end

end A209079.P12937018044804032968

/-! ## A209079.P15679727389251685458

`A313240(and(A316317(3*n+4), A319637(n)))`
-/

namespace A209079.P15679727389251685458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A313240 (Int.land (A316317 (3 * n + 4)) (A319637 n)).toNat

end

end A209079.P15679727389251685458

/-!
# A209081: Floor(A152170(n)/n^n). Floor of the expected value of the cardinality of the image of a function from [n] to [n].

The programs for A209081, the canonical program `A209081.P15403903494236758463` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A209081 has offset 1).

The definition of A209081 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1313 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A209081.P15403903494236758463

`floor(n+1-n*(n/(n+1))^n)`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A209081

/-- `floor(n+1-n*(n/(n+1))^n)` -/
def P15403903494236758463.Spec : Prop :=
  ∀ n, P15403903494236758463.a n = A209081 (n + 1)

theorem P15403903494236758463.correct : P15403903494236758463.Spec := by
  intro n
  simp only [A209081, Nat.add_sub_cancel]

end A209081

/-! ## A209081.P16908610528156024113

`C(2, n+2)-floor(sqrt(∑[2*n])/e)+n`
-/

namespace A209081.P16908610528156024113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 (n + 2) : ℤ) - ⌊Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) / Real.exp 1⌋ + (n : ℤ)

end

end A209081.P16908610528156024113

namespace A209081

/-- `C(2, n+2)-floor(sqrt(∑[2*n])/e)+n` -/
def P16908610528156024113.Spec : Prop :=
  ∀ n, P16908610528156024113.a n = A209081 (n + 1)

end A209081

/-! ## A209081.P16575554659789103341

`A028310(n-floor(sqrt(∑[2*n])/e))`
-/

namespace A209081.P16575554659789103341
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 ((n : ℤ) - ⌊Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) / Real.exp 1⌋).toNat

end

end A209081.P16575554659789103341

namespace A209081

/-- `A028310(n-floor(sqrt(∑[2*n])/e))` -/
def P16575554659789103341.Spec : Prop :=
  ∀ n, P16575554659789103341.a n = A209081 (n + 1)

end A209081

/-! ## A209081.P321843528997549483

`a(n-1)+1-char[A022852(n)]` with `a(0)=1, a(1)=1`
-/

namespace A209081.P321843528997549483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022852 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) + 1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A209081.P321843528997549483

namespace A209081

/-- `a(n-1)+1-char[A022852(n)]` -/
def P321843528997549483.Spec : Prop :=
  ∀ n, P321843528997549483.a n = A209081 (n + 1)

end A209081

/-! ## A209081.P14156935161228890878

`A028310(n)-A062276(n)`
-/

namespace A209081.P14156935161228890878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n - A062276 n

end

end A209081.P14156935161228890878

namespace A209081

/-- `A028310(n)-A062276(n)` -/
def P14156935161228890878.Spec : Prop :=
  ∀ n, P14156935161228890878.a n = A209081 (n + 1)

end A209081

/-!
# A209082: Least power separator of the partitions of n.

The programs for A209082, there is no canonical definition to state claims against.
-/

/-! ## A209082.P3113898351749265216

`floor(log(A054219(lt[n, 2*and(n, 2*n)])))`
-/

namespace A209082.P3113898351749265216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.land n (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.log (A054219 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n) : ℝ)⌋

end

end A209082.P3113898351749265216

/-! ## A209082.P6998399790383463346

`ceil(sqrt(A118956(n+1)-A053645(n+1)))`
-/

namespace A209082.P6998399790383463346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A118956 (n + 1) - A053645 (n + 1) : ℝ)⌉

end

end A209082.P6998399790383463346

/-! ## A209082.P6971356043166322199

`∑[and(A080995(n), A100249(n))]`
-/

namespace A209082.P6971356043166322199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A080995 n) (A100249 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A209082.P6971356043166322199

/-! ## A209082.P2044338486351676559

`∑[and(A152822(n), A202091(n))]`
-/

namespace A209082.P2044338486351676559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A152822 n) (A202091 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A209082.P2044338486351676559

/-! ## A209082.P1489344906891515604

`∑[and(A221640(n+1), A221642(3*n+1))]`
-/

namespace A209082.P1489344906891515604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A221640 (n + 1)) (A221642 (3 * n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A209082.P1489344906891515604

/-!
# A209083: Largest number of the form C(n,x) + C(n,y) + C(n,z) where x + y + z = n.

The programs for A209083, there is no canonical definition to state claims against.
-/

/-! ## A209083.P12937809016197463684

`or(A000267(A025192(n)), A141601(n))`
-/

namespace A209083.P12937809016197463684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000267 (A025192 n).toNat) (A141601 n)

end

end A209083.P12937809016197463684

/-!
# A209084: a(n) = 2*a(n-1) + 4*a(n-2) with n>1, a(0)=0, a(1)=4.

The programs for A209084, the canonical program `A209084.P17628721794901898696` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A209084 has offset 0).

The definition of A209084 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+4*a(n-2)` (program `A209084.P17628721794901898696`, by `A209084.P17628721794901898696.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A209084.P16908811483159913073

`ogf(4x/(1-2x-4x^2))`
-/

namespace A209084.P16908811483159913073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4] [1, -2, -4] n

end

end A209084.P16908811483159913073

namespace A209084

/-- `ogf(4x/(1-2x-4x^2))` -/
def P16908811483159913073.Spec : Prop :=
  ∀ n, P16908811483159913073.a n = A209084 n

/-- Found by the tactic `generating_function`. -/
theorem P16908811483159913073.correct : P16908811483159913073.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A209084, Nat.add_sub_cancel, A209084.P16908811483159913073.a, A209084.P17628721794901898696.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A209084

/-! ## A209084.P17628721794901898696

`2*a(n-1)+4*a(n-2)` with `a(0)=0, a(1)=4`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A209084

/-- `2*a(n-1)+4*a(n-2)` -/
def P17628721794901898696.Spec : Prop :=
  ∀ n, (P17628721794901898696.a n : ℤ) = A209084 n

theorem P17628721794901898696.correct : P17628721794901898696.Spec := by
  intro n
  simp only [A209084]

end A209084

/-! ## A209084.P3943187817639253570

`2*A103435(n)`
-/

namespace A209084.P3943187817639253570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A103435 n

end

end A209084.P3943187817639253570

namespace A209084

/-- `2*A103435(n)` -/
def P3943187817639253570.Spec : Prop :=
  ∀ n, P3943187817639253570.a n = A209084 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3943187817639253570.correct : P3943187817639253570.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A209084] [A209084.P3943187817639253570.a, A209084.P17628721794901898696.a] [A103435, A103435.P5733607655013083088.a, A000045, A000045.P11838749114346432762.a]

end A209084

/-! ## A209084.P6730785613082099295

`4*A085449(n)`
-/

namespace A209084.P6730785613082099295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A085449 n

end

end A209084.P6730785613082099295

namespace A209084

/-- `4*A085449(n)` -/
def P6730785613082099295.Spec : Prop :=
  ∀ n, P6730785613082099295.a n = A209084 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6730785613082099295.correct : P6730785613082099295.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A209084] [A209084.P6730785613082099295.a, A209084.P17628721794901898696.a] [A085449, A085449.P739960782031410857.a]

end A209084

/-! ## A209084.P10281823884944502724

`2^(n+1)*round(ϕ^n/sqrt(5))`
-/

namespace A209084.P10281823884944502724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) * SequenceMachineLib.roundAway (Real.goldenRatio ^ n / Real.sqrt (5 : ℝ))

end

end A209084.P10281823884944502724

namespace A209084

/-- `2^(n+1)*round(ϕ^n/sqrt(5))` -/
def P10281823884944502724.Spec : Prop :=
  ∀ n, P10281823884944502724.a n = A209084 n

end A209084

/-! ## A209084.P7005620100697319791

`8*(a(n-3)+a(n-2))` with `a(0)=0, a(1)=4, a(2)=8`
-/

namespace A209084.P7005620100697319791
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 4, 8] fun n a =>
  8 * (a (n - 3) + a (n - 2))

end

end A209084.P7005620100697319791

namespace A209084

/-- `8*(a(n-3)+a(n-2))` -/
def P7005620100697319791.Spec : Prop :=
  ∀ n, (P7005620100697319791.a n : ℤ) = A209084 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7005620100697319791.correct : P7005620100697319791.Spec := by
  sequence_tactic Tactics.keepers_merged [A209084] [A209084.P7005620100697319791.a, A209084.P17628721794901898696.a] []

end A209084

/-! ## A209084.P265060173684635490

`∑{#}[n-1, C(n-1-#, #)*2^(n+1)]`
-/

namespace A209084.P265060173684635490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((n : ℤ) - 1 - (k : ℤ)).toNat k * 2 ^ (n + 1)

end

end A209084.P265060173684635490

namespace A209084

/-- `∑{#}[n-1, C(n-1-#, #)*2^(n+1)]` -/
def P265060173684635490.Spec : Prop :=
  ∀ n, (P265060173684635490.a n : ℤ) = A209084 n

end A209084

/-! ## A209084.P15452381435383343901

`abs(A086344(n+1))`
-/

namespace A209084.P15452381435383343901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A086344 (n + 1)|

end

end A209084.P15452381435383343901

namespace A209084

/-- `abs(A086344(n+1))` -/
def P15452381435383343901.Spec : Prop :=
  ∀ n, P15452381435383343901.a n = A209084 n

end A209084

/-! ## A209084.P13558839745053430664

`2*A006483(n)-2`
-/

namespace A209084.P13558839745053430664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006483 n - 2

end

end A209084.P13558839745053430664

namespace A209084

/-- `2*A006483(n)-2` -/
def P13558839745053430664.Spec : Prop :=
  ∀ n, P13558839745053430664.a n = A209084 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13558839745053430664.correct : P13558839745053430664.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A209084] [A209084.P13558839745053430664.a, A209084.P17628721794901898696.a] [A006483, A006483.P1423349417915343725.a, A000045, A000045.P11838749114346432762.a]

end A209084

/-! ## A209084.P5738488438461451206

`A000045(n)/2^-(n+1)`
-/

namespace A209084.P5738488438461451206
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 n : ℚ) / (2 : ℚ) ^ (-(n + 1 : ℤ) : ℤ)

end

end A209084.P5738488438461451206

namespace A209084

/-- `A000045(n)/2^-(n+1)` -/
def P5738488438461451206.Spec : Prop :=
  ∀ n, P5738488438461451206.a n = (A209084 n : ℚ)

end A209084

/-! ## A209084.P1701849026052067697

`∑[2^n*A000032(abs(1-n))]-1`
-/

namespace A209084.P1701849026052067697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A000032 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A209084.P1701849026052067697

namespace A209084

/-- `∑[2^n*A000032(abs(1-n))]-1` -/
def P1701849026052067697.Spec : Prop :=
  ∀ n, P1701849026052067697.a n = A209084 n

end A209084

/-! ## A209084.P6101697977240321221

`A063782(n)-A319196(n)`
-/

namespace A209084.P6101697977240321221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063782 n - A319196 n

end

end A209084.P6101697977240321221

namespace A209084

/-- `A063782(n)-A319196(n)` -/
def P6101697977240321221.Spec : Prop :=
  ∀ n, P6101697977240321221.a n = A209084 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6101697977240321221.correct : P6101697977240321221.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A209084] [A209084.P6101697977240321221.a, A209084.P17628721794901898696.a] [A063782, A063782.P750457964841289750.a, A319196, A319196.P3358719192898857450.a]

end A209084

/-! ## A209084.P13195253352335232934

`A319196(n+1)+A063727(n)`
-/

namespace A209084.P13195253352335232934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319196 (n + 1) + A063727 n

end

end A209084.P13195253352335232934

namespace A209084

/-- `A319196(n+1)+A063727(n)` -/
def P13195253352335232934.Spec : Prop :=
  ∀ n, P13195253352335232934.a n = A209084 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13195253352335232934.correct : P13195253352335232934.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A209084] [A209084.P13195253352335232934.a, A209084.P17628721794901898696.a] [A063727, A063727.P4628812826446673500.a, A319196, A319196.P3358719192898857450.a]

end A209084

/-! ## A209084.P13415388311975117022

`A087131(n)-2*A319196(n)`
-/

namespace A209084.P13415388311975117022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087131 n - 2 * A319196 n

end

end A209084.P13415388311975117022

namespace A209084

/-- `A087131(n)-2*A319196(n)` -/
def P13415388311975117022.Spec : Prop :=
  ∀ n, P13415388311975117022.a n = A209084 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13415388311975117022.correct : P13415388311975117022.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A209084] [A209084.P13415388311975117022.a, A209084.P17628721794901898696.a] [A087131, A087131.P12842770828918022610.a, A319196, A319196.P3358719192898857450.a, A000032, A000032.P8352177345629330861.a]

end A209084

/-! ## A209084.P3630535761525179266

`A319196(n+1)+A085449(n+1)`
-/

namespace A209084.P3630535761525179266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319196 (n + 1) + A085449 (n + 1)

end

end A209084.P3630535761525179266

namespace A209084

/-- `A319196(n+1)+A085449(n+1)` -/
def P3630535761525179266.Spec : Prop :=
  ∀ n, P3630535761525179266.a n = A209084 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3630535761525179266.correct : P3630535761525179266.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A209084] [A209084.P3630535761525179266.a, A209084.P17628721794901898696.a] [A085449, A085449.P739960782031410857.a, A319196, A319196.P3358719192898857450.a]

end A209084

/-! ## A209084.P7211234742210216022

`A085449(n)+A103435(n)+A085449(n)`
-/

namespace A209084.P7211234742210216022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085449 n + (A103435 n + A085449 n)

end

end A209084.P7211234742210216022

namespace A209084

/-- `A085449(n)+A103435(n)+A085449(n)` -/
def P7211234742210216022.Spec : Prop :=
  ∀ n, P7211234742210216022.a n = A209084 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7211234742210216022.correct : P7211234742210216022.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A209084] [A209084.P7211234742210216022.a, A209084.P17628721794901898696.a] [A085449, A085449.P739960782031410857.a, A103435, A103435.P5733607655013083088.a, A000045, A000045.P11838749114346432762.a]

end A209084

/-! ## A209084.P4092341193771834352

`A000045(n)+A000045(n)*A126646(n)`
-/

namespace A209084.P4092341193771834352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + A000045 n * A126646 n

end

end A209084.P4092341193771834352

namespace A209084

/-- `A000045(n)+A000045(n)*A126646(n)` -/
def P4092341193771834352.Spec : Prop :=
  ∀ n, P4092341193771834352.a n = A209084 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4092341193771834352.correct : P4092341193771834352.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A209084] [A209084.P4092341193771834352.a, A209084.P17628721794901898696.a] [A000045, A000045.P11838749114346432762.a, A126646, A126646.P3746310572697910447.a]

end A209084

/-! ## A209084.P11790696570706877898

`A063727(n)-(A319196(n)-A085449(n))`
-/

namespace A209084.P11790696570706877898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063727 n - (A319196 n - A085449 n)

end

end A209084.P11790696570706877898

namespace A209084

/-- `A063727(n)-(A319196(n)-A085449(n))` -/
def P11790696570706877898.Spec : Prop :=
  ∀ n, P11790696570706877898.a n = A209084 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11790696570706877898.correct : P11790696570706877898.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A209084] [A209084.P11790696570706877898.a, A209084.P17628721794901898696.a] [A063727, A063727.P4628812826446673500.a, A085449, A085449.P739960782031410857.a, A319196, A319196.P3358719192898857450.a]

end A209084

/-! ## A209084.P4665842779860604550

`A000045(n)*A000051(n+1)-A000045(n)`
-/

namespace A209084.P4665842779860604550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * A000051 (n + 1) - A000045 n

end

end A209084.P4665842779860604550

namespace A209084

/-- `A000045(n)*A000051(n+1)-A000045(n)` -/
def P4665842779860604550.Spec : Prop :=
  ∀ n, P4665842779860604550.a n = A209084 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4665842779860604550.correct : P4665842779860604550.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A209084] [A209084.P4665842779860604550.a, A209084.P17628721794901898696.a] [A000045, A000045.P11838749114346432762.a, A000051, A000051.P14067217022188782580.a]

end A209084

/-!
# A209085: a(n) is the next larger than A208982(n) number with mutual Hamming distance 1.

The programs for A209085, there is no canonical definition to state claims against.
-/

/-! ## A209085.P5692073715127316307

`p?[or(n, n+1)]`
-/

namespace A209085.P5692073715127316307
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A209085.P5692073715127316307

/-! ## A209085.P17288118844197963614

`p?[abs(or(n, n-1))]`
-/

namespace A209085.P17288118844197963614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor (n : ℤ) ((n : ℤ) - 1)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A209085.P17288118844197963614

/-! ## A209085.P10593985846989558135

`or(1, p?[or(n, n-1)])`
-/

namespace A209085.P10593985846989558135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A209085.P10593985846989558135

/-! ## A209085.P15967288205606141959

`p?[gcd(64, n+1)+n]`
-/

namespace A209085.P15967288205606141959
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 64 (n + 1) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A209085.P15967288205606141959

/-! ## A209085.P15363500323942884670

`p?[and(n, -n)-1+n]`
-/

namespace A209085.P15363500323942884670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-(n : ℤ)) - 1 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A209085.P15363500323942884670

/-! ## A209085.P5714901456719311478

`p?[2^val(n+1, 2)+n]`
-/

namespace A209085.P5714901456719311478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.valuation (n + 1) 2 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A209085.P5714901456719311478

/-! ## A209085.P12190689700703029764

`p?[Δ[n²]-and(n, n+1)]`
-/

namespace A209085.P12190689700703029764
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - (Nat.land n (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A209085.P12190689700703029764

/-! ## A209085.P16766617915696273662

`p?[and(n+1, -(n+1))+n]`
-/

namespace A209085.P16766617915696273662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A209085.P16766617915696273662

/-! ## A209085.P2627631507124131707

`p?[n+1-and(n, n+1)+n]`
-/

namespace A209085.P2627631507124131707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (Nat.land n (n + 1) : ℤ) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A209085.P2627631507124131707

/-! ## A209085.P14148870081071899857

`p?[A086799(n+1)]`
-/

namespace A209085.P14148870081071899857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086799 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A209085.P14148870081071899857

/-!
# A209086: Number of n X n 0..3 arrays avoiding the pattern z z+1 z horizontally and z z-1 z vertically.

The programs for A209086, there is no canonical definition to state claims against.
-/

/-! ## A209086.P8168288225891894617

`A209092(∑[4*n]+1)`
-/

namespace A209086.P8168288225891894617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209092 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A209086.P8168288225891894617

/-!
# A209087: Number of n X 3 0..3 arrays avoiding the pattern z z+1 z horizontally and z z-1 z vertically.

The programs for A209087, there is no canonical definition to state claims against.
-/

/-! ## A209087.P6390889274096923743

`A209092(∑[n+2]+4)`
-/

namespace A209087.P6390889274096923743
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209092 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A209087.P6390889274096923743

/-!
# A209088: Number of nX4 0..3 arrays avoiding the pattern z z+1 z horizontally and z z-1 z vertically.

The programs for A209088, there is no canonical definition to state claims against.
-/

/-! ## A209088.P2267678977586295578

`A209092(A167614(n+2)+1)`
-/

namespace A209088.P2267678977586295578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209092 (A167614 (n + 2) + 1).toNat

end

end A209088.P2267678977586295578

/-! ## A209088.P3521554888418193369

`A209092(∑[n+4]+3)`
-/

namespace A209088.P3521554888418193369
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209092 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A209088.P3521554888418193369

/-!
# A209089: Number of nX5 0..3 arrays avoiding the pattern z z+1 z horizontally and z z-1 z vertically.

The programs for A209089, there is no canonical definition to state claims against.
-/

/-! ## A209089.P14187968925007882648

`A209092(A374005(n+1))`
-/

namespace A209089.P14187968925007882648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209092 (A374005 (n + 1)).toNat

end

end A209089.P14187968925007882648

/-!
# A209090: Number of nX6 0..3 arrays avoiding the pattern z z+1 z horizontally and z z-1 z vertically.

The programs for A209090, there is no canonical definition to state claims against.
-/

/-! ## A209090.P17217685952511868924

`A209092(A000124(n+5)+5)`
-/

namespace A209090.P17217685952511868924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209092 (A000124 (n + 5) + 5).toNat

end

end A209090.P17217685952511868924

/-!
# A209091: Number of nX7 0..3 arrays avoiding the pattern z z+1 z horizontally and z z-1 z vertically.

The programs for A209091, there is no canonical definition to state claims against.
-/

/-! ## A209091.P17289222550443996439

`A209092(eq[6, A025581(n)]+1)`
-/

namespace A209091.P17289222550443996439
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209092 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A209091.P17289222550443996439

/-!
# A209092: T(n,k)=Number of nXk 0..3 arrays avoiding the pattern z z+1 z horizontally and z z-1 z vertically.

The programs for A209092, there is no canonical definition to state claims against.
-/

/-! ## A209092.P10585879614991870588

`A207582(n+1)+A020987(A110148(n+1))`
-/

namespace A209092.P10585879614991870588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207582 (n + 1) + A020987 (A110148 (n + 1)).toNat

end

end A209092.P10585879614991870588

/-! ## A209092.P13365134191599833500

`A207582(n+1)+A010054(A207050(n+1))`
-/

namespace A209092.P13365134191599833500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207582 (n + 1) + A010054 (A207050 (n + 1)).toNat

end

end A209092.P13365134191599833500

/-! ## A209092.P16773739565803804778

`A207582(n+1)+A101605(A000051(n))`
-/

namespace A209092.P16773739565803804778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207582 (n + 1) + A101605 (A000051 n).toNat

end

end A209092.P16773739565803804778

/-! ## A209092.P11401223079795900029

`A207582(n+1)+A206499(A000930(n))`
-/

namespace A209092.P11401223079795900029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207582 (n + 1) + A206499 (A000930 n).toNat

end

end A209092.P11401223079795900029

/-! ## A209092.P6918325104910657396

`A207582(n+1)+A206499(A347576(n))`
-/

namespace A209092.P6918325104910657396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207582 (n + 1) + A206499 (A347576 (n + 45)).toNat

end

end A209092.P6918325104910657396

/-!
# A209093: Number of n X n 0..2 arrays with new values 0..2 introduced in row major order and no element equal to more than one of its immediate leftward or upward or right-upward antidiagonal neighbors.

The programs for A209093, there is no canonical definition to state claims against.
-/

/-! ## A209093.P6426173339034738932

`A209100((n+1)²+n²)`
-/

namespace A209093.P6426173339034738932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209100 ((n + 1) ^ 2 + n ^ 2)

end

end A209093.P6426173339034738932

/-! ## A209093.P6185293363456268397

`record[gcd(A114327(n), A209100(n+1))]`
-/

namespace A209093.P6185293363456268397
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A209100 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A209093.P6185293363456268397

/-!
# A209094: Number of n X 2 0..2 arrays with new values 0..2 introduced in row major order and no element equal to more than one of its immediate leftward or upward or right-upward antidiagonal neighbors.

The programs for A209094, the canonical program `A209094.P988925749288172618` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A209094 has offset 1).

The definition of A209094 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 115 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A209094.P10358909686552547934

`ogf((2-5x+2x^2)/(1-8x+4x^2))`
-/

namespace A209094.P10358909686552547934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -5, 2] [1, -8, 4] n

end

end A209094.P10358909686552547934

namespace A209094

/-- `ogf((2-5x+2x^2)/(1-8x+4x^2))` -/
def P10358909686552547934.Spec : Prop :=
  ∀ n, P10358909686552547934.a n = A209094 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10358909686552547934.correct : P10358909686552547934.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A209094, Nat.add_sub_cancel, A209094.P10358909686552547934.a, A209094.P988925749288172618.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A209094

/-! ## A209094.P988925749288172618

`8*a(n-1)-4*a(n-2)` with `a(0)=2, a(1)=11, a(2)=82`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A209094

/-- `8*a(n-1)-4*a(n-2)` -/
def P988925749288172618.Spec : Prop :=
  ∀ n, P988925749288172618.a n = A209094 (n + 1)

theorem P988925749288172618.correct : P988925749288172618.Spec := by
  intro n
  simp only [A209094, Nat.add_sub_cancel]

end A209094

/-! ## A209094.P10696659444698288410

`ceil(A028859(Δ[n²])/2)`
-/

namespace A209094.P10696659444698288410
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A028859 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2⌉

end

end A209094.P10696659444698288410

namespace A209094

/-- `ceil(A028859(Δ[n²])/2)` -/
def P10696659444698288410.Spec : Prop :=
  ∀ n, P10696659444698288410.a n = A209094 (n + 1)

end A209094

/-! ## A209094.P17885969653695523230

`A155020(2*n)+A028859(2*n)`
-/

namespace A209094.P17885969653695523230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155020 (2 * n) + A028859 (2 * n)

end

end A209094.P17885969653695523230

namespace A209094

/-- `A155020(2*n)+A028859(2*n)` -/
def P17885969653695523230.Spec : Prop :=
  ∀ n, P17885969653695523230.a n = A209094 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17885969653695523230.correct : P17885969653695523230.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A209094] [A209094.P17885969653695523230.a, A209094.P988925749288172618.a] [A028859, A028859.P2844454633362135006.a, A155020, A155020.P8513865519749884637.a]

end A209094

/-! ## A209094.P5103575577290937917

`A052945(2*n)+∑[A052945(2*n)]`
-/

namespace A209094.P5103575577290937917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052945 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052945 (2 * n) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A209094.P5103575577290937917

namespace A209094

/-- `A052945(2*n)+∑[A052945(2*n)]` -/
def P5103575577290937917.Spec : Prop :=
  ∀ n, P5103575577290937917.a n = A209094 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5103575577290937917.correct : P5103575577290937917.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A209094] [A209094.P5103575577290937917.f1, A209094.P5103575577290937917.a, A209094.P988925749288172618.a] [A052945, A052945.P3457878619843099141.a]

end A209094

/-! ## A209094.P8547668998484112560

`A052945(2*n)+A002605(2*n+1)`
-/

namespace A209094.P8547668998484112560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052945 (2 * n) + A002605 (2 * n + 1)

end

end A209094.P8547668998484112560

namespace A209094

/-- `A052945(2*n)+A002605(2*n+1)` -/
def P8547668998484112560.Spec : Prop :=
  ∀ n, P8547668998484112560.a n = A209094 (n + 1)

end A209094

/-! ## A209094.P7072901881108555283

`A155020(2*n+1)+A155020(2*n)`
-/

namespace A209094.P7072901881108555283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155020 (2 * n + 1) + A155020 (2 * n)

end

end A209094.P7072901881108555283

namespace A209094

/-- `A155020(2*n+1)+A155020(2*n)` -/
def P7072901881108555283.Spec : Prop :=
  ∀ n, P7072901881108555283.a n = A209094 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7072901881108555283.correct : P7072901881108555283.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A209094] [A209094.P7072901881108555283.a, A209094.P988925749288172618.a] [A155020, A155020.P8513865519749884637.a]

end A209094

/-! ## A209094.P4209406315466156687

`A052945(2*n)+A152035(2*n+1)/2`
-/

namespace A209094.P4209406315466156687
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052945 (2 * n) : ℚ) + (A152035 (2 * n + 1) : ℚ) / 2

end

end A209094.P4209406315466156687

namespace A209094

/-- `A052945(2*n)+A152035(2*n+1)/2` -/
def P4209406315466156687.Spec : Prop :=
  ∀ n, P4209406315466156687.a n = (A209094 (n + 1) : ℚ)

end A209094

/-! ## A209094.P5916156172573207020

`(A152035(2*n)+A083337(2*n+1))/2`
-/

namespace A209094.P5916156172573207020
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152035 (2 * n) + A083337 (2 * n + 1) : ℚ) / 2

end

end A209094.P5916156172573207020

namespace A209094

/-- `(A152035(2*n)+A083337(2*n+1))/2` -/
def P5916156172573207020.Spec : Prop :=
  ∀ n, P5916156172573207020.a n = (A209094 (n + 1) : ℚ)

end A209094

/-! ## A209094.P8666893557843744684

`A152035(2*n+1)-A293007(2*n)/2`
-/

namespace A209094.P8666893557843744684
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152035 (2 * n + 1) : ℚ) - (A293007 (2 * n) : ℚ) / 2

end

end A209094.P8666893557843744684

namespace A209094

/-- `A152035(2*n+1)-A293007(2*n)/2` -/
def P8666893557843744684.Spec : Prop :=
  ∀ n, P8666893557843744684.a n = (A209094 (n + 1) : ℚ)

end A209094

/-! ## A209094.P15045800234408763202

`A028859(2*n)+A028859(A004273(n))`
-/

namespace A209094.P15045800234408763202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028859 (2 * n) + A028859 (A004273 n).toNat

end

end A209094.P15045800234408763202

namespace A209094

/-- `A028859(2*n)+A028859(A004273(n))` -/
def P15045800234408763202.Spec : Prop :=
  ∀ n, P15045800234408763202.a n = A209094 (n + 1)

end A209094

/-! ## A209094.P58925448582412062

`A028859(A289207(2*n+1))+A028859(2*n)`
-/

namespace A209094.P58925448582412062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028859 (A289207 (2 * n + 1)).toNat + A028859 (2 * n)

end

end A209094.P58925448582412062

namespace A209094

/-- `A028859(A289207(2*n+1))+A028859(2*n)` -/
def P58925448582412062.Spec : Prop :=
  ∀ n, P58925448582412062.a n = A209094 (n + 1)

end A209094

/-! ## A209094.P5208026810625948172

`A052945(2*n+1)+A052945(2*n)-A028859(2*n)`
-/

namespace A209094.P5208026810625948172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052945 (2 * n + 1) + (A052945 (2 * n) - A028859 (2 * n))

end

end A209094.P5208026810625948172

namespace A209094

/-- `A052945(2*n+1)+A052945(2*n)-A028859(2*n)` -/
def P5208026810625948172.Spec : Prop :=
  ∀ n, P5208026810625948172.a n = A209094 (n + 1)

end A209094

/-! ## A209094.P1837877884706721423

`A152035(2*n+1)+A152035(2*n)-A052945(2*n)`
-/

namespace A209094.P1837877884706721423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152035 (2 * n + 1) + (A152035 (2 * n) - A052945 (2 * n))

end

end A209094.P1837877884706721423

namespace A209094

/-- `A152035(2*n+1)+A152035(2*n)-A052945(2*n)` -/
def P1837877884706721423.Spec : Prop :=
  ∀ n, P1837877884706721423.a n = A209094 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P1837877884706721423.correct : P1837877884706721423.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A209094] [A209094.P1837877884706721423.a, A209094.P988925749288172618.a] [A052945, A052945.P3457878619843099141.a, A152035, A152035.P4361442551587740597.a]

end A209094

/-! ## A209094.P6564649915226164242

`round(round(Δ[A052948(2*n+1)]/2)/2)`
-/

namespace A209094.P6564649915226164242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052948 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((SequenceMachineLib.roundAway ((f1 (n + 1) - f1 n : ℚ) / 2) : ℚ) / 2)

end

end A209094.P6564649915226164242

namespace A209094

/-- `round(round(Δ[A052948(2*n+1)]/2)/2)` -/
def P6564649915226164242.Spec : Prop :=
  ∀ n, P6564649915226164242.a n = A209094 (n + 1)

end A209094

/-!
# A209095: Number of n X 3 0..2 arrays with new values 0..2 introduced in row major order and no element equal to more than one of its immediate leftward or upward or right-upward antidiagonal neighbors.

The programs for A209095, there is no canonical definition to state claims against.
-/

/-! ## A209095.P9346497483771687545

`ogf((5-24x+26x^2-8x^3)/(1-20x+44x^2-16x^3))`
-/

namespace A209095.P9346497483771687545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -24, 26, -8] [1, -20, 44, -16] n

end

end A209095.P9346497483771687545

/-! ## A209095.P13542687381916505889

`A209100(∑[n+3]+1)`
-/

namespace A209095.P13542687381916505889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209100 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A209095.P13542687381916505889

/-!
# A209096: Number of n X 4 0..2 arrays with new values 0..2 introduced in row major order and no element equal to more than one of its immediate leftward or upward or right-upward antidiagonal neighbors.

The programs for A209096, there is no canonical definition to state claims against.
-/

/-! ## A209096.P965262176356748696

`ogf((14-166x+432x^2-674x^3+354x^4-56x^5)/(1-49x+356x^2-705x^3+425x^4-64x^5))`
-/

namespace A209096.P965262176356748696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [14, -166, 432, -674, 354, -56] [1, -49, 356, -705, 425, -64] n

end

end A209096.P965262176356748696

/-! ## A209096.P677377746814375068

`A209100(A141214(n+1))`
-/

namespace A209096.P677377746814375068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209100 (A141214 (n + 1)).toNat

end

end A209096.P677377746814375068

/-!
# A209097: Number of n X 5 0..2 arrays with new values 0..2 introduced in row major order and no element equal to more than one of its immediate leftward or upward or right-upward antidiagonal neighbors.

The programs for A209097, there is no canonical definition to state claims against.
-/

/-! ## A209097.P13688667640969583267

`A209100(Δ[A264443(n)])`
-/

namespace A209097.P13688667640969583267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209100 (f1 (n + 1) - f1 n).toNat

end

end A209097.P13688667640969583267

/-!
# A209098: Number of n X 6 0..2 arrays with new values 0..2 introduced in row major order and no element equal to more than one of its immediate leftward or upward or right-upward antidiagonal neighbors.

The programs for A209098, there is no canonical definition to state claims against.
-/

/-! ## A209098.P11693238580314243454

`A209100(A052905(n+3))`
-/

namespace A209098.P11693238580314243454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209100 (A052905 (n + 3)).toNat

end

end A209098.P11693238580314243454

/-!
# A209099: Number of nX7 0..2 arrays with new values 0..2 introduced in row major order and no element equal to more than one of its immediate leftward or upward or right-upward antidiagonal neighbors.

The programs for A209099, there is no canonical definition to state claims against.
-/

/-! ## A209099.P8394695059260805337

`A209100(A055999(n+4))`
-/

namespace A209099.P8394695059260805337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209100 (A055999 (n + 4)).toNat

end

end A209099.P8394695059260805337

