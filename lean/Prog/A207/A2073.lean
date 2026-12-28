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
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C045
import Seq.B000.C047
import Seq.B000.C049
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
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
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.Generated.keepers_merged
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers
import Tactics.Generated.unfold_grind_references
import Tactics.generating_function
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A207301: Number of n X n 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207301, there is no canonical definition to state claims against.
-/

/-! ## A207301.P3921829559522863290

`A207305(∑[4*n]+1)`
-/

namespace A207301.P3921829559522863290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207305 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207301.P3921829559522863290

/-! ## A207301.P2170195746986244587

`record[A003982(n)*A207305(n+1)]`
-/

namespace A207301.P2170195746986244587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A207305 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207301.P2170195746986244587

/-! ## A207301.P11548187081816321822

`record[A207305(A152271(n²))]`
-/

namespace A207301.P11548187081816321822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207305 (A152271 (n ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207301.P11548187081816321822

/-!
# A207302: Number of n X 5 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207302, the canonical program `A207302.P16788938204566036056` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207302 has offset 1).

The definition of A207302 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207302.P10219921729223182823

`ogf((13+104x-50x^2-6x^3+3x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A207302.P10219921729223182823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [13, 104, -50, -6, 3] [1, -5, 10, -10, 5, -1] n

end

end A207302.P10219921729223182823

namespace A207302

/-- `ogf((13+104x-50x^2-6x^3+3x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P10219921729223182823.Spec : Prop :=
  ∀ n, P10219921729223182823.a n = A207302 (n + 1)

end A207302

/-! ## A207302.P16788938204566036056

`8/3*(n+1)^4+49/3*(n+1)^3+16/3*(n+1)²-43/3*(n+1)+3`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207302

/-- `8/3*(n+1)^4+49/3*(n+1)^3+16/3*(n+1)²-43/3*(n+1)+3` -/
def P16788938204566036056.Spec : Prop :=
  ∀ n, P16788938204566036056.a n = (A207302 (n + 1) : ℚ)

end A207302

/-! ## A207302.P2893683995569215244

`A207305(∑[n+5]+6)`
-/

namespace A207302.P2893683995569215244
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207305 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A207302.P2893683995569215244

namespace A207302

/-- `A207305(∑[n+5]+6)` -/
def P2893683995569215244.Spec : Prop :=
  ∀ n, P2893683995569215244.a n = A207302 (n + 1)

end A207302

/-!
# A207303: Number of n X 6 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207303, the canonical program `A207303.P7212272328931507716` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207303 has offset 1).

The definition of A207303 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207303.P7212272328931507716

`ogf((19+247x-206x^2-76x^3+53x^4-5x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207303

/-- `ogf((19+247x-206x^2-76x^3+53x^4-5x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P7212272328931507716.Spec : Prop :=
  ∀ n, P7212272328931507716.a n = A207303 (n + 1)

theorem P7212272328931507716.correct : P7212272328931507716.Spec := by
  intro n
  simp only [A207303, Nat.add_sub_cancel]

end A207303

/-! ## A207303.P9190354706196639914

`A207305(A052905(n+3))`
-/

namespace A207303.P9190354706196639914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207305 (A052905 (n + 3)).toNat

end

end A207303.P9190354706196639914

namespace A207303

/-- `A207305(A052905(n+3))` -/
def P9190354706196639914.Spec : Prop :=
  ∀ n, P9190354706196639914.a n = A207303 (n + 1)

end A207303

/-!
# A207304: Number of n X 7 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207304, the canonical program `A207304.P2479474802042162749` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207304 has offset 1).

The definition of A207304 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207304.P2479474802042162749

`ogf((28+616x+60x^2-418x^3+92x^4-4x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207304

/-- `ogf((28+616x+60x^2-418x^3+92x^4-4x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P2479474802042162749.Spec : Prop :=
  ∀ n, P2479474802042162749.a n = A207304 (n + 1)

theorem P2479474802042162749.correct : P2479474802042162749.Spec := by
  intro n
  simp only [A207304, Nat.add_sub_cancel]

end A207304

/-! ## A207304.P16720491895655204913

`A207305(A055999(n+4))`
-/

namespace A207304.P16720491895655204913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207305 (A055999 (n + 4)).toNat

end

end A207304.P16720491895655204913

namespace A207304

/-- `A207305(A055999(n+4))` -/
def P16720491895655204913.Spec : Prop :=
  ∀ n, P16720491895655204913.a n = A207304 (n + 1)

end A207304

/-!
# A207305: T(n,k)=Number of nXk 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207305, there is no canonical definition to state claims against.
-/

/-! ## A207305.P1989002795010620267

`A207111(n+1)+A016389(A119502(n))`
-/

namespace A207305.P1989002795010620267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207111 (n + 1) + A016389 (A119502 n).toNat

end

end A207305.P1989002795010620267

/-! ## A207305.P15314484116453557194

`A207111(n+1)+A016389(A152656(n))`
-/

namespace A207305.P15314484116453557194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207111 (n + 1) + A016389 (A152656 n).toNat

end

end A207305.P15314484116453557194

/-! ## A207305.P13756637025214196694

`A207111(n+1)+A070204(A126331(n))`
-/

namespace A207305.P13756637025214196694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207111 (n + 1) + A070204 (A126331 n).toNat

end

end A207305.P13756637025214196694

/-!
# A207306: Number of 3 X n 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207306, the canonical program `A207306.P5498208446508142153` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207306 has offset 1).

The definition of A207306 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 243 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207306.P5498208446508142153

`ogf((6+30x+56x^2+101x^3+56x^4+x^5-38x^6-26x^7-2x^8)/(1-x-x^2-6x^3-4x^4-x^5+2x^6+2x^7))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207306

/-- `ogf((6+30x+56x^2+101x^3+56x^4+x^5-38x^6-26x^7-2x^8)/(1-x-x^2-6x^3-4x^4-x^5+2x^6+2x^7))` -/
def P5498208446508142153.Spec : Prop :=
  ∀ n, P5498208446508142153.a n = A207306 (n + 1)

theorem P5498208446508142153.correct : P5498208446508142153.Spec := by
  intro n
  simp only [A207306, Nat.add_sub_cancel]

end A207306

/-! ## A207306.P9575852113821385238

`A207305(∑[n+2]+4)`
-/

namespace A207306.P9575852113821385238
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207305 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A207306.P9575852113821385238

namespace A207306

/-- `A207305(∑[n+2]+4)` -/
def P9575852113821385238.Spec : Prop :=
  ∀ n, P9575852113821385238.a n = A207306 (n + 1)

end A207306

/-! ## A207306.P16869501280307243719

`record[A207305(A008795(n)+3)]`
-/

namespace A207306.P16869501280307243719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207305 (A008795 n + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207306.P16869501280307243719

namespace A207306

/-- `record[A207305(A008795(n)+3)]` -/
def P16869501280307243719.Spec : Prop :=
  ∀ n, P16869501280307243719.a n = A207306 (n + 1)

end A207306

/-! ## A207306.P6580864669395307845

`A207918(A167614(n+1))`
-/

namespace A207306.P6580864669395307845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207918 (A167614 (n + 1)).toNat

end

end A207306.P6580864669395307845

namespace A207306

/-- `A207918(A167614(n+1))` -/
def P6580864669395307845.Spec : Prop :=
  ∀ n, P6580864669395307845.a n = A207306 (n + 1)

end A207306

/-!
# A207307: Number of 4Xn 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207307, there is no canonical definition to state claims against.
-/

/-! ## A207307.P6978871369569416442

`A207305(∑[n+3]+7)`
-/

namespace A207307.P6978871369569416442
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207305 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A207307.P6978871369569416442

/-!
# A207308: Number of 5Xn 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207308, there is no canonical definition to state claims against.
-/

/-! ## A207308.P10846735935459037157

`A207305(A167499(n+3))`
-/

namespace A207308.P10846735935459037157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207305 (A167499 (n + 3)).toNat

end

end A207308.P10846735935459037157

/-!
# A207309: Number of 6Xn 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207309, there is no canonical definition to state claims against.
-/

/-! ## A207309.P16089319783536543561

`A207305(∑[n+5]+16)`
-/

namespace A207309.P16089319783536543561
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207305 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A207309.P16089319783536543561

/-!
# A207310: Number of 7Xn 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207310, there is no canonical definition to state claims against.
-/

/-! ## A207310.P15895903818323727534

`A207305(A056119(n)+28)`
-/

namespace A207310.P15895903818323727534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207305 (A056119 n + 28).toNat

end

end A207310.P15895903818323727534

/-!
# A207311: Number of n X n 0..2 arrays avoiding the pattern z-2 z-1 z in any row, column or nw-to-se diagonal.

The programs for A207311, there is no canonical definition to state claims against.
-/

/-! ## A207311.P16919455311652238195

`A207317((n+1)²+n²)`
-/

namespace A207311.P16919455311652238195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207317 ((n + 1) ^ 2 + n ^ 2)

end

end A207311.P16919455311652238195

/-!
# A207312: Number of nX3 0..2 arrays avoiding the pattern z-2 z-1 z in any row, column or nw-to-se diagonal.

The programs for A207312, there is no canonical definition to state claims against.
-/

/-! ## A207312.P2726900246266568683

`A207317(∑[n+2]+4)`
-/

namespace A207312.P2726900246266568683
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207317 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A207312.P2726900246266568683

/-! ## A207312.P4739717888264840511

`record[A207317(A127773(n+1)+3)]`
-/

namespace A207312.P4739717888264840511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207317 (A127773 (n + 1) + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207312.P4739717888264840511

/-!
# A207313: Number of nX4 0..2 arrays avoiding the pattern z-2 z-1 z in any row, column or nw-to-se diagonal.

The programs for A207313, there is no canonical definition to state claims against.
-/

/-! ## A207313.P11198208347672205153

`A207317(A374004(n+1))`
-/

namespace A207313.P11198208347672205153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207317 (A374004 (n + 1)).toNat

end

end A207313.P11198208347672205153

/-! ## A207313.P12961370141489603313

`A207317(A141214(n+1))`
-/

namespace A207313.P12961370141489603313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207317 (A141214 (n + 1)).toNat

end

end A207313.P12961370141489603313

/-!
# A207314: Number of nX5 0..2 arrays avoiding the pattern z-2 z-1 z in any row, column or nw-to-se diagonal.

The programs for A207314, there is no canonical definition to state claims against.
-/

/-! ## A207314.P7167669373412896932

`A207317(A374005(n+1))`
-/

namespace A207314.P7167669373412896932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207317 (A374005 (n + 1)).toNat

end

end A207314.P7167669373412896932

/-! ## A207314.P9839774685731085473

`A207317(Δ[A264443(n)])`
-/

namespace A207314.P9839774685731085473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207317 (f1 (n + 1) - f1 n).toNat

end

end A207314.P9839774685731085473

/-!
# A207315: Number of nX6 0..2 arrays avoiding the pattern z-2 z-1 z in any row, column or nw-to-se diagonal.

The programs for A207315, there is no canonical definition to state claims against.
-/

/-! ## A207315.P5321024454084647747

`A207317(A374007(n+1))`
-/

namespace A207315.P5321024454084647747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207317 (A374007 (n + 1)).toNat

end

end A207315.P5321024454084647747

/-!
# A207316: Number of nX7 0..2 arrays avoiding the pattern z-2 z-1 z in any row, column or nw-to-se diagonal.

The programs for A207316, there is no canonical definition to state claims against.
-/

/-! ## A207316.P13421314259191542789

`A207317(eq[8, A131818(n+1)])`
-/

namespace A207316.P13421314259191542789
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207317 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A207316.P13421314259191542789

/-! ## A207316.P18290877737286105187

`A207317(eq[6, A193592(n)])`
-/

namespace A207316.P18290877737286105187
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207317 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A207316.P18290877737286105187

/-!
# A207319: a(n) = Sum_{k=0..n-1} (-1)^k*k*A000172(k).

The programs for A207319, there is no canonical definition to state claims against.
-/

/-! ## A207319.P9344997398567389332

`n*A207318(n)-∑[A207318(n)]`
-/

namespace A207319.P9344997398567389332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A207318 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207319.P9344997398567389332

/-!
# A207320: a(n) = Sum_{k=0..n-1} (-1)^k*k^2*A000172(k).

The programs for A207320, there is no canonical definition to state claims against.
-/

/-! ## A207320.P4314414438528062105

`∑[ceil((A328258(A248471(n))-1)/3)]`
-/

namespace A207320.P4314414438528062105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A328258 (A248471 n).toNat - 1 : ℚ) / 3⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207320.P4314414438528062105

/-!
# A207321: Partial sums of A002893 with A002893(0)=0.

The programs for A207321, the canonical program `A207321.P7475223820928734017` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207321 has offset 0).

The definition of A207321 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A174123, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A207321.P7475223820928734017

`A174123(n)-1`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A207321

/-- `A174123(n)-1` -/
def P7475223820928734017.Spec : Prop :=
  ∀ n, P7475223820928734017.a n = A207321 n

theorem P7475223820928734017.correct : P7475223820928734017.Spec := by
  intro n
  simp only [A207321]

end A207321

/-! ## A207321.P9526931215410413521

`∑[∑{#}[n, C(2*#, #)*C(n, #)²]]-1`
-/

namespace A207321.P9526931215410413521
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), Nat.choose (2 * k) k * Nat.choose n k ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A207321.P9526931215410413521

namespace A207321

/-- `∑[∑{#}[n, C(2*#, #)*C(n, #)²]]-1` -/
def P9526931215410413521.Spec : Prop :=
  ∀ n, P9526931215410413521.a n = A207321 n

/-- Found by the tactic `unfold_grind_references`. -/
theorem P9526931215410413521.correct : P9526931215410413521.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A207321] [A207321.P9526931215410413521.f2, A207321.P9526931215410413521.f1, A207321.P9526931215410413521.a, A207321.P7475223820928734017.a] [A174123, A174123.P5694243228090191309.f1, A174123.P5694243228090191309.a, A002893, A002893.P7915644095541255392.f1, A002893.P7915644095541255392.a]

end A207321

/-! ## A207321.P1479710739760843236

`∑[A002893(n)]-1`
-/

namespace A207321.P1479710739760843236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002893 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A207321.P1479710739760843236

namespace A207321

/-- `∑[A002893(n)]-1` -/
def P1479710739760843236.Spec : Prop :=
  ∀ n, P1479710739760843236.a n = A207321 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P1479710739760843236.correct : P1479710739760843236.Spec := by
  sequence_tactic Tactics.offset_window_closers [A207321] [A207321.P1479710739760843236.f1, A207321.P1479710739760843236.a, A207321.P7475223820928734017.a] []

end A207321

/-! ## A207321.P7632324589765652533

`∑[∑{#}[n, A000984(#)*C(n, #)²]]-1`
-/

namespace A207321.P7632324589765652533
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), A000984 k * (Nat.choose n k ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A207321.P7632324589765652533

namespace A207321

/-- `∑[∑{#}[n, A000984(#)*C(n, #)²]]-1` -/
def P7632324589765652533.Spec : Prop :=
  ∀ n, P7632324589765652533.a n = A207321 n

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7632324589765652533.correct : P7632324589765652533.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A207321] [A207321.P7632324589765652533.f2, A207321.P7632324589765652533.f1, A207321.P7632324589765652533.a, A207321.P7475223820928734017.a] [A000984, A000984.P7946844122574426130.a, A174123, A174123.P5694243228090191309.f1, A174123.P5694243228090191309.a, A002893, A002893.P7915644095541255392.f1, A002893.P7915644095541255392.a]

end A207321

/-! ## A207321.P5095672318473621927

`∑[A002893(n)*A057427(n)]`
-/

namespace A207321.P5095672318473621927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002893 n * A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207321.P5095672318473621927

namespace A207321

/-- `∑[A002893(n)*A057427(n)]` -/
def P5095672318473621927.Spec : Prop :=
  ∀ n, P5095672318473621927.a n = A207321 n

end A207321

/-! ## A207321.P2978250800114261885

`∑[A002893(n)*A178334(n)]`
-/

namespace A207321.P2978250800114261885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002893 n * A178334 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207321.P2978250800114261885

namespace A207321

/-- `∑[A002893(n)*A178334(n)]` -/
def P2978250800114261885.Spec : Prop :=
  ∀ n, P2978250800114261885.a n = A207321 n

end A207321

/-! ## A207321.P1959641961586338336

`∑[A002893(n)%A174123(n)]`
-/

namespace A207321.P1959641961586338336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002893 n) (A174123 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207321.P1959641961586338336

namespace A207321

/-- `∑[A002893(n)%A174123(n)]` -/
def P1959641961586338336.Spec : Prop :=
  ∀ n, P1959641961586338336.a n = A207321 n

end A207321

/-! ## A207321.P7286332657871773200

`∑[and(A002893(n), A057428(n))]`
-/

namespace A207321.P7286332657871773200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A002893 n) (A057428 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207321.P7286332657871773200

namespace A207321

/-- `∑[and(A002893(n), A057428(n))]` -/
def P7286332657871773200.Spec : Prop :=
  ∀ n, P7286332657871773200.a n = A207321 n

end A207321

/-! ## A207321.P8036371816894244864

`∑[A228514(n)+A086618(n)]-1`
-/

namespace A207321.P8036371816894244864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228514 n + A086618 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A207321.P8036371816894244864

namespace A207321

/-- `∑[A228514(n)+A086618(n)]-1` -/
def P8036371816894244864.Spec : Prop :=
  ∀ n, P8036371816894244864.a n = A207321 n

/-- Found by the tactic `unfold_references`. -/
theorem P8036371816894244864.correct : P8036371816894244864.Spec := by
  sequence_tactic Tactics.unfold_references [A207321] [A207321.P8036371816894244864.f1, A207321.P8036371816894244864.a, A207321.P7475223820928734017.a] [A086618, A086618.P9473914020153117651.a, A174123, A174123.P5694243228090191309.f1, A174123.P5694243228090191309.a, A228514, A228514.P12479248012898447411.a, A002893, A002893.P7915644095541255392.f1, A002893.P7915644095541255392.a, A087457, A087457.P600842254710248495.a] {features := ["choose"]}

end A207321

/-!
# A207322: a(n) = Sum{k=0..n} (-1)^k*A002893(k).

The programs for A207322, there is no canonical definition to state claims against.
-/

/-! ## A207322.P10347962624860040808

`∑[(-1)^n*A002893(n)]-1`
-/

namespace A207322.P10347962624860040808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A002893 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A207322.P10347962624860040808

/-! ## A207322.P17058723756961476073

`∑[A002893(n)*A033999(n)]-1`
-/

namespace A207322.P17058723756961476073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002893 n * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A207322.P17058723756961476073

/-! ## A207322.P10846546186893114264

`a(n-1)-A002893(n)*A062157(n)` with `a(0)=0`
-/

namespace A207322.P10846546186893114264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) - A002893 n * A062157 n

end

end A207322.P10846546186893114264

/-! ## A207322.P4391745572063553311

`∑[A002893(n)*A057427(n)*(-1)^n]`
-/

namespace A207322.P4391745572063553311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002893 n * A057427 n * (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207322.P4391745572063553311

/-! ## A207322.P14875592188276203333

`∑[(-1)^n*A002893(n)%A001021(n)]`
-/

namespace A207322.P14875592188276203333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * Int.tmod (A002893 n) (A001021 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207322.P14875592188276203333

/-!
# A207323: a(n) = Sum_{k=0..n} k*A002893(k).

The programs for A207323, the canonical program `A207323.P5704552475137606737` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207323 has offset 0).

The definition of A207323 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 106 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207323.P1608708230475851159

`∑[n*∑{#}[n, C(n, #)²*C(2*#, #)]]`
-/

namespace A207323.P1608708230475851159
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ k ∈ Finset.range (f2 n + 1), Nat.choose n k ^ 2 * Nat.choose (2 * k) k)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207323.P1608708230475851159

namespace A207323

/-- `∑[n*∑{#}[n, C(n, #)²*C(2*#, #)]]` -/
def P1608708230475851159.Spec : Prop :=
  ∀ n, (P1608708230475851159.a n : ℤ) = A207323 n

/-- Found by the tactic `unfold_references`. -/
theorem P1608708230475851159.correct : P1608708230475851159.Spec := by
  sequence_tactic Tactics.unfold_references [A207323] [A207323.P1608708230475851159.f2, A207323.P1608708230475851159.f1, A207323.P1608708230475851159.a, A207323.P5704552475137606737.f1, A207323.P5704552475137606737.a] [A002893, A002893.P7915644095541255392.f1, A002893.P7915644095541255392.a] {features := ["choose"]}

end A207323

/-! ## A207323.P5704552475137606737

`∑[n*A002893(n)]`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A207323

/-- `∑[n*A002893(n)]` -/
def P5704552475137606737.Spec : Prop :=
  ∀ n, P5704552475137606737.a n = A207323 n

theorem P5704552475137606737.correct : P5704552475137606737.Spec := by
  intro n
  simp only [A207323]

end A207323

/-! ## A207323.P16537933496293324787

`∑[3/2*A226312(n)]`
-/

namespace A207323.P16537933496293324787
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) / 2 * (A226312 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207323.P16537933496293324787

namespace A207323

/-- `∑[3/2*A226312(n)]` -/
def P16537933496293324787.Spec : Prop :=
  ∀ n, P16537933496293324787.a n = (A207323 n : ℚ)

end A207323

/-! ## A207323.P7948928651841558198

`∑[n*∑{#}[n, A000984(#)*C(n, #)²]]`
-/

namespace A207323.P7948928651841558198
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ k ∈ Finset.range (f2 n + 1), A000984 k * (Nat.choose n k ^ 2 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207323.P7948928651841558198

namespace A207323

/-- `∑[n*∑{#}[n, A000984(#)*C(n, #)²]]` -/
def P7948928651841558198.Spec : Prop :=
  ∀ n, P7948928651841558198.a n = A207323 n

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7948928651841558198.correct : P7948928651841558198.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A207323] [A207323.P7948928651841558198.f2, A207323.P7948928651841558198.f1, A207323.P7948928651841558198.a, A207323.P5704552475137606737.f1, A207323.P5704552475137606737.a] [A000984, A000984.P7946844122574426130.a, A002893, A002893.P7915644095541255392.f1, A002893.P7915644095541255392.a]

end A207323

/-! ## A207323.P16887700383559847797

`∑[n*(A228514(n)+A086618(n))]`
-/

namespace A207323.P16887700383559847797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A228514 n + A086618 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207323.P16887700383559847797

namespace A207323

/-- `∑[n*(A228514(n)+A086618(n))]` -/
def P16887700383559847797.Spec : Prop :=
  ∀ n, P16887700383559847797.a n = A207323 n

/-- Found by the tactic `unfold_references`. -/
theorem P16887700383559847797.correct : P16887700383559847797.Spec := by
  sequence_tactic Tactics.unfold_references [A207323] [A207323.P16887700383559847797.f1, A207323.P16887700383559847797.a, A207323.P5704552475137606737.f1, A207323.P5704552475137606737.a] [A002893, A002893.P7915644095541255392.f1, A002893.P7915644095541255392.a, A086618, A086618.P9473914020153117651.a, A228514, A228514.P12479248012898447411.a, A087457, A087457.P600842254710248495.a] {features := ["choose"]}

end A207323

/-! ## A207323.P15793038665879381539

`∑[n*A338934(∑[4*n])]`
-/

namespace A207323.P15793038665879381539
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A338934 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207323.P15793038665879381539

namespace A207323

/-- `∑[n*A338934(∑[4*n])]` -/
def P15793038665879381539.Spec : Prop :=
  ∀ n, P15793038665879381539.a n = A207323 n

end A207323

/-! ## A207323.P5101575959997012867

`∑[n/A000984(n)*A002896(n)]`
-/

namespace A207323.P5101575959997012867
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A000984 n : ℚ) * (A002896 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207323.P5101575959997012867

namespace A207323

/-- `∑[n/A000984(n)*A002896(n)]` -/
def P5101575959997012867.Spec : Prop :=
  ∀ n, P5101575959997012867.a n = (A207323 n : ℚ)

end A207323

/-!
# A207324: List of permutations of 1,2,3,...,n for n=1,2,3,..., in the order they are output by Steinhaus-Johnson-Trotter algorithm.

The programs for A207324, there is no canonical definition to state claims against.
-/

/-! ## A207324.P6236921578423988495

`A289498(A003188(n)^A010873(n))%4`
-/

namespace A207324.P6236921578423988495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A289498 (SequenceMachineLib.roundAway ((A003188 n : ℚ) ^ (A010873 n : ℤ))).toNat) 4

end

end A207324.P6236921578423988495

/-! ## A207324.P10578856930078084537

`A010873(A289498(A003188(n)^A010873(n)))`
-/

namespace A207324.P10578856930078084537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (A289498 (SequenceMachineLib.roundAway ((A003188 n : ℚ) ^ (A010873 n : ℤ))).toNat).toNat

end

end A207324.P10578856930078084537

/-! ## A207324.P11157884250124714727

`A001221(∑[A324891(n+1)+A278594(n)])`
-/

namespace A207324.P11157884250124714727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324891 (n + 1) + A278594 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A207324.P11157884250124714727

/-! ## A207324.P12719025359604578790

`A400707(A400763(n+1)+A260828(2*n+5))`
-/

namespace A207324.P12719025359604578790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400707 (A400763 (n + 1) + A260828 (2 * n + 5)).toNat

end

end A207324.P12719025359604578790

/-! ## A207324.P8304875945467949241

`A098281(∑[A221193(A000700(n))])`
-/

namespace A207324.P8304875945467949241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221193 (A000700 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098281 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A207324.P8304875945467949241

/-!
# A207325: Primes p which divide A003499((p-1)/2)+6 and do not divide A003499(n) + 6 where n < (p-1)/2.

The programs for A207325, there is no canonical definition to state claims against.
-/

/-! ## A207325.P17963180569464341915

`record[p?[(n+1)%A175181(n+1)]]`
-/

namespace A207325.P17963180569464341915
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A175181 (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207325.P17963180569464341915

/-! ## A207325.P4305599864588600880

`eq[A163300(n+1), A175181(A093178(n))]`
-/

namespace A207325.P4305599864588600880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163300 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175181 (A093178 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A207325.P4305599864588600880

/-! ## A207325.P13377570954286574468

`eq[A026491(n), A175181(A233583(n+1))]`
-/

namespace A207325.P13377570954286574468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026491 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175181 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A207325.P13377570954286574468

/-! ## A207325.P10335984732292628255

`eq[A103517(n), A175181(A233583(n+1))]`
-/

namespace A207325.P10335984732292628255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175181 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A207325.P10335984732292628255

/-! ## A207325.P4361932029088554583

`eq[A175181(A028310(n)), A317440(n+1)]`
-/

namespace A207325.P4361932029088554583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175181 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317440 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A207325.P4361932029088554583

/-! ## A207325.P12749787130265066367

`eq[A051755(n+2), A175181(A093178(n))]`
-/

namespace A207325.P12749787130265066367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051755 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175181 (A093178 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A207325.P12749787130265066367

/-!
# A207326: E.g.f. satisfies 2*A(x)-exp(A(x))+1=sin(x).

The programs for A207326, there is no canonical definition to state claims against.
-/

/-! ## A207326.P11877470764283930471

`A004277(A323772(n))-A323795(n)`
-/

namespace A207326.P11877470764283930471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A323772 n).toNat - A323795 n

end

end A207326.P11877470764283930471

/-! ## A207326.P17847752769205650464

`A376577(n)-A137510(A306752(2*n+1))`
-/

namespace A207326.P17847752769205650464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376577 n - A137510 (A306752 (2 * n + 1)).toNat

end

end A207326.P17847752769205650464

/-!
# A207327: Riordan array (1, x*(1+x)^2/(1-x)).

The programs for A207327, the canonical program `A207327.P4079040488067756250` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207327 has offset 0).

The definition of A207327 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A207327.P4079040488067756250

`T(n-1,k)+T(n-1,k-1)+2*T(n-2,k-1)+T(row(n)-3, col(n)-1)` with `a(0)=1, a(1)=0`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207327

/-- `T(n-1,k)+T(n-1,k-1)+2*T(n-2,k-1)+T(row(n)-3, col(n)-1)` -/
def P4079040488067756250.Spec : Prop :=
  ∀ n, (P4079040488067756250.a n : ℤ) = A207327 n

theorem P4079040488067756250.correct : P4079040488067756250.Spec := by
  intro n
  simp only [A207327]

end A207327

/-! ## A207327.P16944422751139663495

`A202178(n+1)+A186718(A002144(n+1))`
-/

namespace A207327.P16944422751139663495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202178 (n + 1) + A186718 (A002144 (n + 1)).toNat

end

end A207327.P16944422751139663495

namespace A207327

/-- `A202178(n+1)+A186718(A002144(n+1))` -/
def P16944422751139663495.Spec : Prop :=
  ∀ n, P16944422751139663495.a n = A207327 n

end A207327

/-! ## A207327.P704383506469197212

`A319083(n)-A067898(A010750(n))`
-/

namespace A207327.P704383506469197212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319083 n - A067898 (A010750 n).toNat

end

end A207327.P704383506469197212

namespace A207327

/-- `A319083(n)-A067898(A010750(n))` -/
def P704383506469197212.Spec : Prop :=
  ∀ n, P704383506469197212.a n = A207327 n

end A207327

/-! ## A207327.P3274781926377831573

`and(A143034(A180615(n+1)), A319083(n))`
-/

namespace A207327.P3274781926377831573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A143034 (A180615 (n + 1)).toNat) (A319083 n)

end

end A207327.P3274781926377831573

namespace A207327

/-- `and(A143034(A180615(n+1)), A319083(n))` -/
def P3274781926377831573.Spec : Prop :=
  ∀ n, P3274781926377831573.a n = A207327 n

end A207327

/-! ## A207327.P11842628808937893838

`A122016(n)+A037833(A306347(n))`
-/

namespace A207327.P11842628808937893838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122016 n + A037833 (A306347 n).toNat

end

end A207327.P11842628808937893838

namespace A207327

/-- `A122016(n)+A037833(A306347(n))` -/
def P11842628808937893838.Spec : Prop :=
  ∀ n, P11842628808937893838.a n = A207327 n

end A207327

/-!
# A207328: Nonlinearities of 4-variable Boolean functions ordered lexicographically.

The programs for A207328, the canonical program `A207328.P8721381619634705548` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207328 has offset 0).

The definition of A207328 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 191 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207328.P15629023549052693275

`A268687(A000120(n))%7`
-/

namespace A207328.P15629023549052693275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A268687 (A000120 n).toNat) 7

end

end A207328.P15629023549052693275

namespace A207328

/-- `A268687(A000120(n))%7` -/
def P15629023549052693275.Spec : Prop :=
  ∀ n, P15629023549052693275.a n = A207328 n

end A207328

/-! ## A207328.P8721381619634705548

`∑{p}[A057335(n), A097807(#)]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A207328

/-- `∑{p}[A057335(n), A097807(#)]` -/
def P8721381619634705548.Spec : Prop :=
  ∀ n, P8721381619634705548.a n = A207328 n

theorem P8721381619634705548.correct : P8721381619634705548.Spec := by
  intro n
  simp only [A207328]

end A207328

/-! ## A207328.P12385724007029863035

`∑{p}[A163755(A341916(n)), A097807(#)]`
-/

namespace A207328.P12385724007029863035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163755 (A341916 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A097807 p

end

end A207328.P12385724007029863035

namespace A207328

/-- `∑{p}[A163755(A341916(n)), A097807(#)]` -/
def P12385724007029863035.Spec : Prop :=
  ∀ n, P12385724007029863035.a n = A207328 n

end A207328

/-! ## A207328.P3093309852256331666

`4-abs(4-A000120(A000695(n)))`
-/

namespace A207328.P3093309852256331666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - |4 - A000120 (A000695 n).toNat|

end

end A207328.P3093309852256331666

namespace A207328

/-- `4-abs(4-A000120(A000695(n)))` -/
def P3093309852256331666.Spec : Prop :=
  ∀ n, P3093309852256331666.a n = A207328 n

end A207328

/-! ## A207328.P6417598605629680328

`A095401(A001316(n))%5`
-/

namespace A207328.P6417598605629680328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A095401 (A001316 n).toNat) 5

end

end A207328.P6417598605629680328

namespace A207328

/-- `A095401(A001316(n))%5` -/
def P6417598605629680328.Spec : Prop :=
  ∀ n, P6417598605629680328.a n = A207328 n

end A207328

/-! ## A207328.P12925231879284254712

`val(A222226(A102376(n)), 4)`
-/

namespace A207328.P12925231879284254712
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A222226 (A102376 n).toNat).toNat 4

end

end A207328.P12925231879284254712

namespace A207328

/-- `val(A222226(A102376(n)), 4)` -/
def P12925231879284254712.Spec : Prop :=
  ∀ n, (P12925231879284254712.a n : ℤ) = A207328 n

end A207328

/-! ## A207328.P3289759192136346824

`A086096(A001316(n)²)%5`
-/

namespace A207328.P3289759192136346824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A086096 (A001316 n ^ 2).toNat) 5

end

end A207328.P3289759192136346824

namespace A207328

/-- `A086096(A001316(n)²)%5` -/
def P3289759192136346824.Spec : Prop :=
  ∀ n, P3289759192136346824.a n = A207328 n

end A207328

/-! ## A207328.P636835114493258403

`A001221(A190803(A001316(n)²))`
-/

namespace A207328.P636835114493258403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A190803 (A001316 n ^ 2).toNat).toNat

end

end A207328.P636835114493258403

namespace A207328

/-- `A001221(A190803(A001316(n)²))` -/
def P636835114493258403.Spec : Prop :=
  ∀ n, P636835114493258403.a n = A207328 n

end A207328

/-! ## A207328.P10238432883238891945

`A303597(A000120(n)%p?[A000695(n)])`
-/

namespace A207328.P10238432883238891945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000695 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303597 (Int.tmod (A000120 n) (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))).toNat

end

end A207328.P10238432883238891945

namespace A207328

/-- `A303597(A000120(n)%p?[A000695(n)])` -/
def P10238432883238891945.Spec : Prop :=
  ∀ n, P10238432883238891945.a n = A207328 n

end A207328

/-! ## A207328.P8337117370330474063

`A049115(A186411(n+1))`
-/

namespace A207328.P8337117370330474063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049115 (A186411 (n + 1)).toNat

end

end A207328.P8337117370330474063

namespace A207328

/-- `A049115(A186411(n+1))` -/
def P8337117370330474063.Spec : Prop :=
  ∀ n, P8337117370330474063.a n = A207328 n

end A207328

/-!
# A207329: Number of distinct integers which can be represented as the product of factors of n, using each factor at most once.

The programs for A207329, there is no canonical definition to state claims against.
-/

/-! ## A207329.P2448571137005627117

`A069625(n+1)+1`
-/

namespace A207329.P2448571137005627117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069625 (n + 1) + 1

end

end A207329.P2448571137005627117

/-! ## A207329.P6554657742650130715

`A032741(∏{d}[n+1, #]/(n+1))+∏{e}[n+1, #+1]`
-/

namespace A207329.P6554657742650130715
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (SequenceMachineLib.roundAway (((∏ d ∈ Nat.divisors (f1 n), d : ℕ) : ℚ) / (n + 1 : ℚ))).toNat + ((∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1) : ℕ) : ℤ)

end

end A207329.P6554657742650130715

/-! ## A207329.P5795278360383180504

`A123580(A100577(n+1))`
-/

namespace A207329.P5795278360383180504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123580 (A100577 (n + 1)).toNat

end

end A207329.P5795278360383180504

/-! ## A207329.P11735994561628281332

`A299757(A130674(n+1))+1`
-/

namespace A207329.P11735994561628281332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299757 (A130674 (n + 1)).toNat + 1

end

end A207329.P11735994561628281332

/-! ## A207329.P4167480286839959077

`A271519(A283995(n+1))+1`
-/

namespace A207329.P4167480286839959077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271519 (A283995 (n + 1)).toNat + 1

end

end A207329.P4167480286839959077

/-!
# A207331: Array of indices (or logarithms) Modd p for odd numbers smaller than p relative to basis of smallest primitive root.

The programs for A207331, there is no canonical definition to state claims against.
-/

/-! ## A207331.P7846381634864932170

`A001842(A073031(n)*A122805(n+1))`
-/

namespace A207331.P7846381634864932170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001842 (A073031 n * A122805 (n + 1)).toNat

end

end A207331.P7846381634864932170

/-! ## A207331.P10874873723349744373

`A001222(A194029(n+1)^A067591(n))`
-/

namespace A207331.P10874873723349744373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway ((A194029 (n + 1) : ℚ) ^ (A067591 n : ℤ))).toNat

end

end A207331.P10874873723349744373

/-! ## A207331.P1419306351175820270

`A000005(A194029(n+1)^A067591(n))-1`
-/

namespace A207331.P1419306351175820270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway ((A194029 (n + 1) : ℚ) ^ (A067591 n : ℤ))).toNat - 1

end

end A207331.P1419306351175820270

/-! ## A207331.P9423443604417027801

`A000005(A194029(n+1)^A147785(n))-1`
-/

namespace A207331.P9423443604417027801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway ((A194029 (n + 1) : ℚ) ^ (A147785 n : ℤ))).toNat - 1

end

end A207331.P9423443604417027801

/-!
# A207332: Double factorials (prime(n)-2)!!.

The programs for A207332, the canonical program `A207332.P9994146433666114219` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207332 has offset 1).

The definition of A207332 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A207332.P9994146433666114219

`A006882(A000040(n+1)-2)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A207332

/-- `A006882(A000040(n+1)-2)` -/
def P9994146433666114219.Spec : Prop :=
  ∀ n, P9994146433666114219.a n = A207332 (n + 1)

theorem P9994146433666114219.correct : P9994146433666114219.Spec := by
  intro n
  simp only [A207332, Nat.add_sub_cancel]

end A207332

/-! ## A207332.P8728977479911538450

`A133221(p?[comp[n²]])`
-/

namespace A207332.P8728977479911538450
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133221 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A207332.P8728977479911538450

namespace A207332

/-- `A133221(p?[comp[n²]])` -/
def P8728977479911538450.Spec : Prop :=
  ∀ n, P8728977479911538450.a n = A207332 (n + 1)

end A207332

/-! ## A207332.P16721398280282810378

`A006882(p?[comp[4*n]]-2)`
-/

namespace A207332.P16721398280282810378
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006882 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) - 2)

end

end A207332.P16721398280282810378

namespace A207332

/-- `A006882(p?[comp[4*n]]-2)` -/
def P16721398280282810378.Spec : Prop :=
  ∀ n, P16721398280282810378.a n = A207332 (n + 1)

end A207332

/-! ## A207332.P7851120267833841710

`abs(A055634(record[∏{p}[1+n, #-1]]))`
-/

namespace A207332.P7851120267833841710
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A055634 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat|

end

end A207332.P7851120267833841710

namespace A207332

/-- `abs(A055634(record[∏{p}[1+n, #-1]]))` -/
def P7851120267833841710.Spec : Prop :=
  ∀ n, P7851120267833841710.a n = A207332 (n + 1)

end A207332

/-! ## A207332.P3403835593953298434

`A209388(A000040(n+1))`
-/

namespace A207332.P3403835593953298434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209388 (A000040 (n + 1)).toNat

end

end A207332.P3403835593953298434

namespace A207332

/-- `A209388(A000040(n+1))` -/
def P3403835593953298434.Spec : Prop :=
  ∀ n, P3403835593953298434.a n = A207332 (n + 1)

end A207332

/-!
# A207333: Allowed values of degrees of minimal polynomials of 2*cos(Pi/N).

The programs for A207333, there is no canonical definition to state claims against.
-/

/-! ## A207333.P3740267109317919636

`A095201(A323550(n+1))`
-/

namespace A207333.P3740267109317919636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095201 (A323550 (n + 1)).toNat

end

end A207333.P3740267109317919636

/-! ## A207333.P3351512846882584685

`A323608(record[A000010(2*(n+2))+1])`
-/

namespace A207333.P3351512846882584685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (2 * (n + 2)) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323608 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A207333.P3351512846882584685

/-! ## A207333.P903113971727380901

`A142721(A049225(n+2))`
-/

namespace A207333.P903113971727380901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142721 (A049225 (n + 2)).toNat

end

end A207333.P903113971727380901

/-!
# A207335: Number of minimal polynomials of 2*cos(Pi/N) with allowed degree given by A207333.

The programs for A207335, there is no canonical definition to state claims against.
-/

/-! ## A207335.P10241635483216032216

`runs[lcm(2, A035114(1+n))]`
-/

namespace A207335.P10241635483216032216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A035114 (1 + n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A207335.P10241635483216032216

/-! ## A207335.P18150811273923329871

`floor(A143422(n+2)+acot(n))`
-/

namespace A207335.P18150811273923329871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A143422 (n + 2) : ℝ) + SequenceMachineLib.acot (n : ℝ)⌋

end

end A207335.P18150811273923329871

/-! ## A207335.P15288968597818877660

`A143422(ceil(acot(n)+n)+1)`
-/

namespace A207335.P15288968597818877660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143422 (⌈SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌉ + 1).toNat

end

end A207335.P15288968597818877660

/-! ## A207335.P16368019462587679539

`runs[A035114(n+2)]+floor(acot(n))`
-/

namespace A207335.P16368019462587679539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035114 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℤ) + ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A207335.P16368019462587679539

/-! ## A207335.P1312304176020247269

`runs[A000045(A035114(n+1))]`
-/

namespace A207335.P1312304176020247269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A035114 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A207335.P1312304176020247269

/-! ## A207335.P8761340614703233479

`A143422(n+2)+A000007(n)`
-/

namespace A207335.P8761340614703233479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143422 (n + 2) + A000007 n

end

end A207335.P8761340614703233479

/-! ## A207335.P9065456458249137472

`A151933(n)+A143422(n+2)`
-/

namespace A207335.P9065456458249137472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n + A143422 (n + 2)

end

end A207335.P9065456458249137472

/-! ## A207335.P15071255933596161421

`A143422(n+2)+1-A057427(n)`
-/

namespace A207335.P15071255933596161421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143422 (n + 2) + 1 - A057427 n

end

end A207335.P15071255933596161421

/-! ## A207335.P13423864141577680123

`Δ[∑[A143422(n+1)]%A112849(n+1)]`
-/

namespace A207335.P13423864141577680123
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143422 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f2 j) (A112849 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A207335.P13423864141577680123

/-!
# A207336: One half of smallest positive nontrivial even solution of the congruence x^2 == 1 (mod A001748(n+2)), n>=1.

The programs for A207336, the canonical program `A207336.P470333082275016402` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207336 has offset 1).

The definition of A207336 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A208296, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A207336.P470333082275016402

`(3*A000040(n+3)-A208296(n+1))/2`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A207336

/-- `(3*A000040(n+3)-A208296(n+1))/2` -/
def P470333082275016402.Spec : Prop :=
  ∀ n, P470333082275016402.a n = (A207336 (n + 1) : ℚ)

end A207336

/-! ## A207336.P485592792547088775

`eq[gcd(3, n), A051699(2*n)]`
-/

namespace A207336.P485592792547088775
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 3 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A207336.P485592792547088775

namespace A207336

/-- `eq[gcd(3, n), A051699(2*n)]` -/
def P485592792547088775.Spec : Prop :=
  ∀ n, (P485592792547088775.a n : ℤ) = A207336 (n + 1)

end A207336

/-! ## A207336.P962146883789133105

`record[ceil(Δ[ratio[A020639(n+3)]])]`
-/

namespace A207336.P962146883789133105
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 3)

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℚ) / (f3 n : ℚ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f2 (n + 1) - f2 n⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207336.P962146883789133105

namespace A207336

/-- `record[ceil(Δ[ratio[A020639(n+3)]])]` -/
def P962146883789133105.Spec : Prop :=
  ∀ n, P962146883789133105.a n = A207336 (n + 1)

end A207336

/-! ## A207336.P2575115976383194509

`A300076(p?[2*n-n%3+5])`
-/

namespace A207336.P2575115976383194509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - ((n % 3 : ℕ) : ℤ) + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300076 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A207336.P2575115976383194509

namespace A207336

/-- `A300076(p?[2*n-n%3+5])` -/
def P2575115976383194509.Spec : Prop :=
  ∀ n, P2575115976383194509.a n = A207336 (n + 1)

end A207336

/-! ## A207336.P574075002419120158

`eq[1, A001222((2*n)%3+2*n+1)]+1`
-/

namespace A207336.P574075002419120158
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (2 * n % 3 + 2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A207336.P574075002419120158

namespace A207336

/-- `eq[1, A001222((2*n)%3+2*n+1)]+1` -/
def P574075002419120158.Spec : Prop :=
  ∀ n, (P574075002419120158.a n : ℤ) = A207336 (n + 1)

end A207336

/-! ## A207336.P18036934043084586186

`A001651(A181709(n+1))`
-/

namespace A207336.P18036934043084586186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (A181709 (n + 1)).toNat

end

end A207336.P18036934043084586186

namespace A207336

/-- `A001651(A181709(n+1))` -/
def P18036934043084586186.Spec : Prop :=
  ∀ n, P18036934043084586186.a n = A207336 (n + 1)

end A207336

/-! ## A207336.P10095549732334449709

`A080782(A006254(n+2))`
-/

namespace A207336.P10095549732334449709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080782 (A006254 (n + 2)).toNat

end

end A207336.P10095549732334449709

namespace A207336

/-- `A080782(A006254(n+2))` -/
def P10095549732334449709.Spec : Prop :=
  ∀ n, P10095549732334449709.a n = A207336 (n + 1)

end A207336

/-! ## A207336.P5960741679493431574

`A143097(A005097(n+2))`
-/

namespace A207336.P5960741679493431574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143097 (A005097 (n + 2)).toNat

end

end A207336.P5960741679493431574

namespace A207336

/-- `A143097(A005097(n+2))` -/
def P5960741679493431574.Spec : Prop :=
  ∀ n, P5960741679493431574.a n = A207336 (n + 1)

end A207336

/-! ## A207336.P15574546293060767681

`A106251(A165972(n+2))`
-/

namespace A207336.P15574546293060767681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106251 (A165972 (n + 2)).toNat

end

end A207336.P15574546293060767681

namespace A207336

/-- `A106251(A165972(n+2))` -/
def P15574546293060767681.Spec : Prop :=
  ∀ n, P15574546293060767681.a n = A207336 (n + 1)

end A207336

/-! ## A207336.P10704667669411801659

`A335129(A089192(n+2))`
-/

namespace A207336.P10704667669411801659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335129 (A089192 (n + 2)).toNat

end

end A207336.P10704667669411801659

namespace A207336

/-- `A335129(A089192(n+2))` -/
def P10704667669411801659.Spec : Prop :=
  ∀ n, P10704667669411801659.a n = A207336 (n + 1)

end A207336

/-! ## A207336.P7939444137797970223

`record[A300076(A006530(n+3))]`
-/

namespace A207336.P7939444137797970223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300076 (A006530 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207336.P7939444137797970223

namespace A207336

/-- `record[A300076(A006530(n+3))]` -/
def P7939444137797970223.Spec : Prop :=
  ∀ n, P7939444137797970223.a n = A207336 (n + 1)

end A207336

/-! ## A207336.P280414494333053550

`record[A300076(A014963(n+3))]`
-/

namespace A207336.P280414494333053550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300076 (A014963 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207336.P280414494333053550

namespace A207336

/-- `record[A300076(A014963(n+3))]` -/
def P280414494333053550.Spec : Prop :=
  ∀ n, P280414494333053550.a n = A207336 (n + 1)

end A207336

/-! ## A207336.P11460518942130248224

`eq[A060308(n+1), A147666(n)]`
-/

namespace A207336.P11460518942130248224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060308 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147666 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A207336.P11460518942130248224

namespace A207336

/-- `eq[A060308(n+1), A147666(n)]` -/
def P11460518942130248224.Spec : Prop :=
  ∀ n, (P11460518942130248224.a n : ℤ) = A207336 (n + 1)

end A207336

/-! ## A207336.P5306003457571673549

`eq[A020481(n+2), A130794(n)]`
-/

namespace A207336.P5306003457571673549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020481 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130794 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A207336.P5306003457571673549

namespace A207336

/-- `eq[A020481(n+2), A130794(n)]` -/
def P5306003457571673549.Spec : Prop :=
  ∀ n, (P5306003457571673549.a n : ℤ) = A207336 (n + 1)

end A207336

/-! ## A207336.P3315474513174862191

`eq[A020482(n+2), A147666(n)]`
-/

namespace A207336.P3315474513174862191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020482 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147666 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A207336.P3315474513174862191

namespace A207336

/-- `eq[A020482(n+2), A147666(n)]` -/
def P3315474513174862191.Spec : Prop :=
  ∀ n, (P3315474513174862191.a n : ℤ) = A207336 (n + 1)

end A207336

/-! ## A207336.P8016652664850463183

`A081115(n+3)/A024699(n+1)`
-/

namespace A207336.P8016652664850463183
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A081115 (n + 3) : ℚ) / (A024699 (n + 1) : ℚ)

end

end A207336.P8016652664850463183

namespace A207336

/-- `A081115(n+3)/A024699(n+1)` -/
def P8016652664850463183.Spec : Prop :=
  ∀ n, P8016652664850463183.a n = (A207336 (n + 1) : ℚ)

end A207336

/-! ## A207336.P10787819335240305941

`eq[A020482(n+2), A047266(n+1)]`
-/

namespace A207336.P10787819335240305941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020482 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047266 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A207336.P10787819335240305941

namespace A207336

/-- `eq[A020482(n+2), A047266(n+1)]` -/
def P10787819335240305941.Spec : Prop :=
  ∀ n, (P10787819335240305941.a n : ℤ) = A207336 (n + 1)

end A207336

/-! ## A207336.P9624742528869568043

`(A024702(n+3)+A024702(n+3))/A024699(n+1)`
-/

namespace A207336.P9624742528869568043
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024702 (n + 3) + A024702 (n + 3) : ℚ) / (A024699 (n + 1) : ℚ)

end

end A207336.P9624742528869568043

namespace A207336

/-- `(A024702(n+3)+A024702(n+3))/A024699(n+1)` -/
def P9624742528869568043.Spec : Prop :=
  ∀ n, P9624742528869568043.a n = (A207336 (n + 1) : ℚ)

end A207336

/-! ## A207336.P12677019881502255111

`A178804(A397571(n+2))`
-/

namespace A207336.P12677019881502255111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178804 (A397571 (n + 2)).toNat

end

end A207336.P12677019881502255111

namespace A207336

/-- `A178804(A397571(n+2))` -/
def P12677019881502255111.Spec : Prop :=
  ∀ n, P12677019881502255111.a n = A207336 (n + 1)

end A207336

/-! ## A207336.P8438061942740400249

`A110657(A208296(n+1))`
-/

namespace A207336.P8438061942740400249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110657 (A208296 (n + 1)).toNat

end

end A207336.P8438061942740400249

namespace A207336

/-- `A110657(A208296(n+1))` -/
def P8438061942740400249.Spec : Prop :=
  ∀ n, P8438061942740400249.a n = A207336 (n + 1)

end A207336

/-!
# A207337: Primes of the form (m^2+1)/10.

The programs for A207337, there is no canonical definition to state claims against.
-/

/-! ## A207337.P1599081809726230609

`∪[A154409(n+1), A154412(n+1)]`
-/

namespace A207337.P1599081809726230609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154409 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154412 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A207337.P1599081809726230609

/-! ## A207337.P14240503921523165743

`A014442(A002733(n+1))`
-/

namespace A207337.P14240503921523165743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014442 (A002733 (n + 1)).toNat

end

end A207337.P14240503921523165743

/-! ## A207337.P10737100519456399385

`record[A014442(A063206(1+n))]`
-/

namespace A207337.P10737100519456399385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014442 (A063206 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207337.P10737100519456399385

/-! ## A207337.P16150803296516788205

`record[A014442(A063226(n+1))]`
-/

namespace A207337.P16150803296516788205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014442 (A063226 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207337.P16150803296516788205

/-! ## A207337.P14718999806918041926

`A036408(or(1, A002733(n+1)))`
-/

namespace A207337.P14718999806918041926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036408 (Int.lor 1 (A002733 (n + 1))).toNat

end

end A207337.P14718999806918041926

/-! ## A207337.P2580486509214735073

`record[A014442(sqrt(A273374(n+1)))]`
-/

namespace A207337.P2580486509214735073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014442 (SequenceMachineLib.roundAway (Real.sqrt (A273374 (n + 1) : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207337.P2580486509214735073

/-! ## A207337.P17794507039684204294

`A056864(eq[A056864(n), A281793(n)])`
-/

namespace A207337.P17794507039684204294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056864 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281793 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056864 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A207337.P17794507039684204294

/-! ## A207337.P5914569449737604344

`A259036(A002733(n+1)%A016933(n)²)`
-/

namespace A207337.P5914569449737604344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259036 (Int.tmod (A002733 (n + 1)) (A016933 n ^ 2)).toNat

end

end A207337.P5914569449737604344

/-! ## A207337.P6983431819959189691

`record[A014442(A004525(A017329(n)))]`
-/

namespace A207337.P6983431819959189691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014442 (A004525 (A017329 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207337.P6983431819959189691

/-! ## A207337.P3140979404206499695

`p?[round(n/3)²+n²]`
-/

namespace A207337.P3140979404206499695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℚ) / 3) ^ 2 + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A207337.P3140979404206499695

/-! ## A207337.P16848636442586740482

`∩[A002144(n+1), A211440(n)]`
-/

namespace A207337.P16848636442586740482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211440 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A207337.P16848636442586740482

/-! ## A207337.P8980650274386783900

`∩[A002313(n+1), A211440(n)]`
-/

namespace A207337.P8980650274386783900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211440 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A207337.P8980650274386783900

/-! ## A207337.P15961841659071982374

`∩[A055025(n+1), A211440(n)]`
-/

namespace A207337.P15961841659071982374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055025 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211440 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A207337.P15961841659071982374

/-! ## A207337.P3130619402177106748

`∩[A002144(n+1), A220082(n+1)]`
-/

namespace A207337.P3130619402177106748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220082 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A207337.P3130619402177106748

/-! ## A207337.P6086892140993666243

`∩[A002313(n+1), A220082(n+1)]`
-/

namespace A207337.P6086892140993666243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220082 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A207337.P6086892140993666243

/-! ## A207337.P12535401729773706246

`∩[A055025(n+1), A220082(n+1)]`
-/

namespace A207337.P12535401729773706246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055025 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220082 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A207337.P12535401729773706246

/-! ## A207337.P17951844083802372080

`∩[A172480(n+1), A211440(n)]`
-/

namespace A207337.P17951844083802372080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172480 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211440 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A207337.P17951844083802372080

/-! ## A207337.P8771211934020523475

`∩[A172480(n+1), A220082(n+1)]`
-/

namespace A207337.P8771211934020523475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172480 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220082 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A207337.P8771211934020523475

/-! ## A207337.P1884730277583345919

`∩[A175768(n+1), A211440(n)]`
-/

namespace A207337.P1884730277583345919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175768 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211440 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A207337.P1884730277583345919

/-! ## A207337.P17161133199800025447

`∩[A175768(n+1), A220082(n+1)]`
-/

namespace A207337.P17161133199800025447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175768 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220082 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A207337.P17161133199800025447

/-!
# A207338: Triangle read by rows in which row n lists the prime factors of n with repetition, with a(1) = 1, but with the primes of the form 4k + 1 multiplied by -1.

The programs for A207338, there is no canonical definition to state claims against.
-/

/-! ## A207338.P7234940895826716323

`A209662(A027746(1+n))`
-/

namespace A207338.P7234940895826716323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209662 (A027746 (1 + n)).toNat

end

end A207338.P7234940895826716323

/-! ## A207338.P12590168661921423903

`∏{d}[A085392(A265110(n+1)²), A209662(#)]`
-/

namespace A207338.P12590168661921423903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085392 (A265110 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A209662 d

end

end A207338.P12590168661921423903

/-! ## A207338.P9070130870755604167

`A027746(n+1)*A209661(A307746(n+1))`
-/

namespace A207338.P9070130870755604167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027746 (n + 1) * A209661 (A307746 (n + 1)).toNat

end

end A207338.P9070130870755604167

/-! ## A207338.P11741477904137265340

`A027746(n+1)*A209661(2*A027746(n+1))`
-/

namespace A207338.P11741477904137265340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027746 (n + 1) * A209661 (2 * A027746 (n + 1)).toNat

end

end A207338.P11741477904137265340

/-! ## A207338.P4400609194523684024

`A027746(or(n+1, (n+1)%2))/A209661(A307746(n+1))`
-/

namespace A207338.P4400609194523684024
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027746 (Nat.lor (n + 1) ((n + 1) % 2)) : ℚ) / (A209661 (A307746 (n + 1)).toNat : ℚ)

end

end A207338.P4400609194523684024

/-! ## A207338.P5408827357585452873

`A027746(A000027(n+1))*A209661(A027746(n+1))`
-/

namespace A207338.P5408827357585452873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027746 (A000027 (n + 1)).toNat * A209661 (A027746 (n + 1)).toNat

end

end A207338.P5408827357585452873

/-! ## A207338.P5471347501266281755

`A006530(A265110(n+1))*A209661(A027746(n+1))`
-/

namespace A207338.P5471347501266281755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A265110 (n + 1)).toNat * A209661 (A027746 (n + 1)).toNat

end

end A207338.P5471347501266281755

/-! ## A207338.P10567238258506432074

`A006530(A265110(n+1))*A209661(A307746(n+1))`
-/

namespace A207338.P10567238258506432074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A265110 (n + 1)).toNat * A209661 (A307746 (n + 1)).toNat

end

end A207338.P10567238258506432074

/-! ## A207338.P1121530778402083265

`A087039(A265110(n+1)²)/A209661(A027746(n+1))`
-/

namespace A207338.P1121530778402083265
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087039 (A265110 (n + 1) ^ 2).toNat : ℚ) / (A209661 (A027746 (n + 1)).toNat : ℚ)

end

end A207338.P1121530778402083265

/-!
# A207339: Triangular numbers T from A000217 such that (4*T+1)/5 is prime.

The programs for A207339, there is no canonical definition to state claims against.
-/

/-! ## A207339.P3352627617384158807

`A000217((A002733(1+n)-1)/2)`
-/

namespace A207339.P3352627617384158807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (SequenceMachineLib.roundAway ((A002733 (1 + n) - 1 : ℚ) / 2)).toNat

end

end A207339.P3352627617384158807

/-! ## A207339.P11340036199756755585

`A001972(A002733(1+n)-3)`
-/

namespace A207339.P11340036199756755585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001972 (A002733 (1 + n) - 3).toNat

end

end A207339.P11340036199756755585

/-! ## A207339.P5809195084453785093

`A008795(A002733(n+1)-3)`
-/

namespace A207339.P5809195084453785093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008795 (A002733 (n + 1) - 3).toNat

end

end A207339.P5809195084453785093

/-! ## A207339.P17937393072069989899

`A001971(A002733(n+1))`
-/

namespace A207339.P17937393072069989899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001971 (A002733 (n + 1)).toNat

end

end A207339.P17937393072069989899

/-! ## A207339.P95628535497480743

`A209268(A002733(n+1)-2)`
-/

namespace A207339.P95628535497480743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209268 (A002733 (n + 1) - 2).toNat

end

end A207339.P95628535497480743

/-! ## A207339.P11245350835737407154

`A082184(A207337(n+1))`
-/

namespace A207339.P11245350835737407154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082184 (A207337 (n + 1)).toNat

end

end A207339.P11245350835737407154

/-!
# A207340: Number of n X n 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 0 and 1 1 1 vertically.

The programs for A207340, there is no canonical definition to state claims against.
-/

/-! ## A207340.P8987432131984802988

`A207346(∑[4*n]+1)`
-/

namespace A207340.P8987432131984802988
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207346 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207340.P8987432131984802988

/-! ## A207340.P6856082513480944196

`record[gcd(A114327(n), A207346(n+1))]`
-/

namespace A207340.P6856082513480944196
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A207346 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207340.P6856082513480944196

/-! ## A207340.P421250628222803073

`record[A053866(2*n+1)*A207346(n+1)]`
-/

namespace A207340.P421250628222803073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053866 (2 * n + 1) * A207346 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207340.P421250628222803073

/-!
# A207341: Number of nX3 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 0 and 1 1 1 vertically.

The programs for A207341, there is no canonical definition to state claims against.
-/

/-! ## A207341.P8620747941774780949

`A207774(∑[n+2]+4)`
-/

namespace A207341.P8620747941774780949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207774 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A207341.P8620747941774780949

/-! ## A207341.P1365872522578621473

`A207661(∑[n+2]+4)`
-/

namespace A207341.P1365872522578621473
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207661 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A207341.P1365872522578621473

/-! ## A207341.P17141817312416961197

`A207346(A034856(n+2))`
-/

namespace A207341.P17141817312416961197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207346 (A034856 (n + 2)).toNat

end

end A207341.P17141817312416961197

/-!
# A207342: Number of nX4 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 0 and 1 1 1 vertically.

The programs for A207342, there is no canonical definition to state claims against.
-/

/-! ## A207342.P11443705669455520510

`A207774(A141214(n)+7)`
-/

namespace A207342.P11443705669455520510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207774 (A141214 n + 7).toNat

end

end A207342.P11443705669455520510

/-! ## A207342.P14740133851579122643

`A207346(A141214(n+1))`
-/

namespace A207342.P14740133851579122643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207346 (A141214 (n + 1)).toNat

end

end A207342.P14740133851579122643

/-!
# A207343: Number of nX5 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 0 and 1 1 1 vertically.

The programs for A207343, there is no canonical definition to state claims against.
-/

/-! ## A207343.P3597967305317897651

`A207346(Δ[A264443(n)])`
-/

namespace A207343.P3597967305317897651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207346 (f1 (n + 1) - f1 n).toNat

end

end A207343.P3597967305317897651

/-!
# A207344: Number of nX6 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 0 and 1 1 1 vertically.

The programs for A207344, there is no canonical definition to state claims against.
-/

/-! ## A207344.P1383723484758578288

`A207346(A052905(n+3))`
-/

namespace A207344.P1383723484758578288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207346 (A052905 (n + 3)).toNat

end

end A207344.P1383723484758578288

/-!
# A207345: Number of nX7 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 0 and 1 1 1 vertically.

The programs for A207345, there is no canonical definition to state claims against.
-/

/-! ## A207345.P1843097577626802239

`A207346(C(n+7, 2)+n+1)`
-/

namespace A207345.P1843097577626802239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207346 (Nat.choose (n + 7) 2 + (n + 1))

end

end A207345.P1843097577626802239

/-!
# A207346: T(n,k)=Number of nXk 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 0 and 1 1 1 vertically.

The programs for A207346, there is no canonical definition to state claims against.
-/

/-! ## A207346.P16303535862334194441

`A207895(n+1)-A184955(n)%3`
-/

namespace A207346.P16303535862334194441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207895 (n + 1) - Int.tmod (A184955 n) 3

end

end A207346.P16303535862334194441

/-! ## A207346.P4518316043802517493

`A207895(n+1)-A055641(A005246(n))`
-/

namespace A207346.P4518316043802517493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207895 (n + 1) - A055641 (A005246 n).toNat

end

end A207346.P4518316043802517493

/-! ## A207346.P10356669150988857719

`A207895(n+1)-A102683(A001629(n))`
-/

namespace A207346.P10356669150988857719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207895 (n + 1) - A102683 (A001629 n).toNat

end

end A207346.P10356669150988857719

/-! ## A207346.P911586961979573598

`A207895(n+1)-A102683(A030239(n))`
-/

namespace A207346.P911586961979573598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207895 (n + 1) - A102683 (A030239 n).toNat

end

end A207346.P911586961979573598

/-! ## A207346.P12476979319823757195

`A207895(n+1)-A101637(A046630(n))`
-/

namespace A207346.P12476979319823757195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207895 (n + 1) - A101637 (A046630 n).toNat

end

end A207346.P12476979319823757195

/-!
# A207347: Number of 3 X n 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 0 and 1 1 1 vertically.

The programs for A207347, the canonical program `A207347.P7012448862978367937` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207347 has offset 1).

The definition of A207347 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 372 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207347.P7012448862978367937

`ogf((6+24x+12x^2+18x^3+18x^4+6x^6)/(1-2x-x^3+2x^4+x^5+x^6))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207347

/-- `ogf((6+24x+12x^2+18x^3+18x^4+6x^6)/(1-2x-x^3+2x^4+x^5+x^6))` -/
def P7012448862978367937.Spec : Prop :=
  ∀ n, P7012448862978367937.a n = A207347 (n + 1)

theorem P7012448862978367937.correct : P7012448862978367937.Spec := by
  intro n
  simp only [A207347, Nat.add_sub_cancel]

end A207347

/-! ## A207347.P4583626987683533857

`A207346(∑[n+2]+4)`
-/

namespace A207347.P4583626987683533857
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207346 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A207347.P4583626987683533857

namespace A207347

/-- `A207346(∑[n+2]+4)` -/
def P4583626987683533857.Spec : Prop :=
  ∀ n, P4583626987683533857.a n = A207347 (n + 1)

end A207347

/-!
# A207348: Number of 4Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 0 and 1 1 1 vertically.

The programs for A207348, there is no canonical definition to state claims against.
-/

/-! ## A207348.P17808809062906420840

`A207346(A141214(n)+7)`
-/

namespace A207348.P17808809062906420840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207346 (A141214 n + 7).toNat

end

end A207348.P17808809062906420840

/-!
# A207349: Number of 5Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 0 and 1 1 1 vertically.

The programs for A207349, there is no canonical definition to state claims against.
-/

/-! ## A207349.P1728135856113832781

`A207346(A155212(n)+13)`
-/

namespace A207349.P1728135856113832781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207346 (A155212 n + 13).toNat

end

end A207349.P1728135856113832781

/-!
# A207350: Number of 6Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 0 and 1 1 1 vertically.

The programs for A207350, there is no canonical definition to state claims against.
-/

/-! ## A207350.P4008877102163421052

`A207346(A056115(n)+21)`
-/

namespace A207350.P4008877102163421052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207346 (A056115 n + 21).toNat

end

end A207350.P4008877102163421052

/-!
# A207351: Number of 7Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 0 and 1 1 1 vertically.

The programs for A207351, there is no canonical definition to state claims against.
-/

/-! ## A207351.P4478644516413720930

`A207346(A167487(n+5))`
-/

namespace A207351.P4478644516413720930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207346 (A167487 (n + 5)).toNat

end

end A207351.P4478644516413720930

/-!
# A207352: Number of n X n 0..2 arrays avoiding the pattern z+1 z+1 z horizontally and z-1 z-1 z vertically.

The programs for A207352, there is no canonical definition to state claims against.
-/

/-! ## A207352.P7456954577502494150

`A207358((n+1)²+n²)`
-/

namespace A207352.P7456954577502494150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207358 ((n + 1) ^ 2 + n ^ 2)

end

end A207352.P7456954577502494150

/-!
# A207353: Number of nX3 0..2 arrays avoiding the pattern z+1 z+1 z horizontally and z-1 z-1 z vertically.

The programs for A207353, there is no canonical definition to state claims against.
-/

/-! ## A207353.P9498782623007518850

`A207358(∑[n+2]+4)`
-/

namespace A207353.P9498782623007518850
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207358 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A207353.P9498782623007518850

/-!
# A207354: Number of n X 4 0..2 arrays avoiding the pattern z+1 z+1 z horizontally and z-1 z-1 z vertically.

The programs for A207354, there is no canonical definition to state claims against.
-/

/-! ## A207354.P5961023677408405659

`A207358(A141214(n)+7)`
-/

namespace A207354.P5961023677408405659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207358 (A141214 n + 7).toNat

end

end A207354.P5961023677408405659

/-! ## A207354.P4037745189580729727

`A207358(A141214(n+1))`
-/

namespace A207354.P4037745189580729727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207358 (A141214 (n + 1)).toNat

end

end A207354.P4037745189580729727

/-!
# A207355: Number of nX5 0..2 arrays avoiding the pattern z+1 z+1 z horizontally and z-1 z-1 z vertically.

The programs for A207355, there is no canonical definition to state claims against.
-/

/-! ## A207355.P963497721101921714

`A207358(C(n+6, 2)-n)`
-/

namespace A207355.P963497721101921714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207358 (Nat.choose (n + 6) 2 - n)

end

end A207355.P963497721101921714

/-!
# A207356: Number of nX6 0..2 arrays avoiding the pattern z+1 z+1 z horizontally and z-1 z-1 z vertically.

The programs for A207356, there is no canonical definition to state claims against.
-/

/-! ## A207356.P6961645977618772698

`A207358(A374007(n+1))`
-/

namespace A207356.P6961645977618772698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207358 (A374007 (n + 1)).toNat

end

end A207356.P6961645977618772698

/-! ## A207356.P5689514648907814585

`A207358(C(n+6, 2)+n+1)`
-/

namespace A207356.P5689514648907814585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207358 (Nat.choose (n + 6) 2 + n + 1)

end

end A207356.P5689514648907814585

/-!
# A207357: Number of nX7 0..2 arrays avoiding the pattern z+1 z+1 z horizontally and z-1 z-1 z vertically.

The programs for A207357, there is no canonical definition to state claims against.
-/

/-! ## A207357.P14160898585813007260

`A207358(A374008(n+1))`
-/

namespace A207357.P14160898585813007260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207358 (A374008 (n + 1)).toNat

end

end A207357.P14160898585813007260

/-!
# A207358: T(n,k)=Number of nXk 0..2 arrays avoiding the pattern z+1 z+1 z horizontally and z-1 z-1 z vertically.

The programs for A207358, there is no canonical definition to state claims against.
-/

/-! ## A207358.P11084271278054508101

`A207989(n+1)-A055641(A098051(n))`
-/

namespace A207358.P11084271278054508101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207989 (n + 1) - A055641 (A098051 n).toNat

end

end A207358.P11084271278054508101

/-! ## A207358.P9891283122193721138

`A207989(n+1)-A010054(A207050(n+1))`
-/

namespace A207358.P9891283122193721138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207989 (n + 1) - A010054 (A207050 (n + 1)).toNat

end

end A207358.P9891283122193721138

/-! ## A207358.P13025627482617916282

`A207989(n+1)-A321379(A164363(n+1))`
-/

namespace A207358.P13025627482617916282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207989 (n + 1) - A321379 (A164363 (n + 1)).toNat

end

end A207358.P13025627482617916282

/-! ## A207358.P6485368608596123737

`and(A207201(A187829(n+1)), A207989(n+1))`
-/

namespace A207358.P6485368608596123737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A207201 (A187829 (n + 1)).toNat) (A207989 (n + 1))

end

end A207358.P6485368608596123737

/-!
# A207359: Indices n, not squarefree, where A055231(n) = A055231(n-A055231(n)).

The programs for A207359, there is no canonical definition to state claims against.
-/

/-! ## A207359.P226347609047878920

`record[9*A006530(A177735(n))]`
-/

namespace A207359.P226347609047878920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A006530 (A177735 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207359.P226347609047878920

/-! ## A207359.P5292853904218680853

`A028234(8*A054979(n+1))`
-/

namespace A207359.P5292853904218680853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028234 (8 * A054979 (n + 1)).toNat

end

end A207359.P5292853904218680853

/-! ## A207359.P11892928704892818001

`filter[A366786(n+1), A267142(#)]`
-/

namespace A207359.P11892928704892818001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366786 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267142 (f1 j).toNat = 1) n)

end

end A207359.P11892928704892818001

/-! ## A207359.P11583463235488523170

`eq[A089655(n+1), A109216(n)]`
-/

namespace A207359.P11583463235488523170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089655 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109216 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A207359.P11583463235488523170

/-! ## A207359.P16082848697289589105

`filter[A323785(2*n+1), A359429(#)]`
-/

namespace A207359.P16082848697289589105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323785 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359429 (f1 j).toNat = 1) n)

end

end A207359.P16082848697289589105

/-!
# A207360: Numbers n, not squarefree, satisfying A055231(n) = A055231(n + A055231(n)).

The programs for A207360, there is no canonical definition to state claims against.
-/

/-! ## A207360.P12836166093565908488

`record[A234001(∑[A040003(n)])]`
-/

namespace A207360.P12836166093565908488
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040003 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234001 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207360.P12836166093565908488

/-! ## A207360.P12405363619760778574

`A234001(2*A219016(n+1))`
-/

namespace A207360.P12405363619760778574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234001 (2 * A219016 (n + 1)).toNat

end

end A207360.P12405363619760778574

/-! ## A207360.P3285258594373256624

`record[A234001(Δ[A238410(n+1)])]`
-/

namespace A207360.P3285258594373256624
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238410 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234001 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207360.P3285258594373256624

/-! ## A207360.P1130441593244826966

`∩[A364056(n+1), A397742(n+1)]`
-/

namespace A207360.P1130441593244826966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364056 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397742 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A207360.P1130441593244826966

/-! ## A207360.P6834365489725492464

`∩[A364056(n+1), A399125(n+1)]`
-/

namespace A207360.P6834365489725492464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364056 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399125 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A207360.P6834365489725492464

/-!
# A207361: Displacement under constant discrete unit surge.

The programs for A207361, the canonical program `A207361.P12031027832509957040` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207361 has offset 0).

The definition of A207361 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A207361.P12031027832509957040

`ogf((x+5x^2+2x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207361

/-- `ogf((x+5x^2+2x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P12031027832509957040.Spec : Prop :=
  ∀ n, P12031027832509957040.a n = A207361 n

theorem P12031027832509957040.correct : P12031027832509957040.Spec := by
  intro n
  simp only [A207361]

end A207361

/-! ## A207361.P11033788706148189340

`a(n-1)+n²*(n+1)*(2*n+1)/6` with `a(0)=0`
-/

namespace A207361.P11033788706148189340
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (n ^ 2 * (n + 1) * (2 * n + 1) : ℚ) / 6

end

end A207361.P11033788706148189340

namespace A207361

/-- `a(n-1)+n²*(n+1)*(2*n+1)/6` -/
def P11033788706148189340.Spec : Prop :=
  ∀ n, P11033788706148189340.a n = (A207361 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11033788706148189340.correct : P11033788706148189340.Spec := by
  sequence_tactic Tactics.generating_function [A207361] [A207361.P11033788706148189340.a, A207361.P12031027832509957040.a] [] {numerator := [0, 1, 5, 2], denominator := [1, -6, 15, -20, 15, -6, 1], expansion := "canonical", seeds := 1, shifts := [1], features := []}

end A207361

/-! ## A207361.P9469068837298587120

`n*(1+n)*(2+n)*(1+11*n+8*n²)/120`
-/

namespace A207361.P9469068837298587120
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (1 + n) * (2 + n) * (1 + 11 * n + 8 * n ^ 2) : ℚ) / 120

end

end A207361.P9469068837298587120

namespace A207361

/-- `n*(1+n)*(2+n)*(1+11*n+8*n²)/120` -/
def P9469068837298587120.Spec : Prop :=
  ∀ n, P9469068837298587120.a n = (A207361 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P9469068837298587120.correct : P9469068837298587120.Spec := by
  sequence_tactic Tactics.generating_function [A207361] [A207361.P9469068837298587120.a, A207361.P12031027832509957040.a] [] {numerator := [0, 1, 5, 2], denominator := [1, -6, 15, -20, 15, -6, 1], expansion := "canonical", features := []}

end A207361

/-! ## A207361.P11062927426509652483

`∑[n*∑[gcd(n, n)²]]`
-/

namespace A207361.P11062927426509652483
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207361.P11062927426509652483

namespace A207361

/-- `∑[n*∑[gcd(n, n)²]]` -/
def P11062927426509652483.Spec : Prop :=
  ∀ n, (P11062927426509652483.a n : ℤ) = A207361 n

end A207361

/-! ## A207361.P560528107143583340

`∑[∑[and(n, n)²]*n]`
-/

namespace A207361.P560528107143583340
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207361.P560528107143583340

namespace A207361

/-- `∑[∑[and(n, n)²]*n]` -/
def P560528107143583340.Spec : Prop :=
  ∀ n, (P560528107143583340.a n : ℤ) = A207361 n

end A207361

/-! ## A207361.P3798302306668097293

`floor(∑[n/acot(∑[n²])])`
-/

namespace A207361.P3798302306668097293
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) / SequenceMachineLib.acot ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A207361.P3798302306668097293

namespace A207361

/-- `floor(∑[n/acot(∑[n²])])` -/
def P3798302306668097293.Spec : Prop :=
  ∀ n, P3798302306668097293.a n = A207361 n

end A207361

/-! ## A207361.P10785075814881452680

`or(∑[n*∑[n²]], char[1])`
-/

namespace A207361.P10785075814881452680
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f2 j)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (∑ j ∈ Finset.range (n + 1), f1 j) (if ∃ j, f3 j = n then 1 else 0)

end

end A207361.P10785075814881452680

namespace A207361

/-- `or(∑[n*∑[n²]], char[1])` -/
def P10785075814881452680.Spec : Prop :=
  ∀ n, (P10785075814881452680.a n : ℤ) = A207361 n

end A207361

/-! ## A207361.P13798834690305936757

`xor(1, xor(1, ∑[n*∑[n²]]))`
-/

namespace A207361.P13798834690305936757
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A207361.P13798834690305936757

namespace A207361

/-- `xor(1, xor(1, ∑[n*∑[n²]]))` -/
def P13798834690305936757.Spec : Prop :=
  ∀ n, (P13798834690305936757.a n : ℤ) = A207361 n

end A207361

/-! ## A207361.P14677378321649506188

`∑[n*∑[∑[a(n-1)+2]]]` with `a(0)=0, a(1)=1`
-/

namespace A207361.P14677378321649506188
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f3 =>
  f3 (n - 1) + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207361.P14677378321649506188

namespace A207361

/-- `∑[n*∑[∑[a(n-1)+2]]]` -/
def P14677378321649506188.Spec : Prop :=
  ∀ n, (P14677378321649506188.a n : ℤ) = A207361 n

end A207361

/-! ## A207361.P2554719244631425167

`∑[A108678(n)]-A108678(n)`
-/

namespace A207361.P2554719244631425167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108678 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A108678 n

end

end A207361.P2554719244631425167

namespace A207361

/-- `∑[A108678(n)]-A108678(n)` -/
def P2554719244631425167.Spec : Prop :=
  ∀ n, P2554719244631425167.a n = A207361 n

end A207361

/-! ## A207361.P12170425230565383298

`A061927(n+1)-A006322(n+1)`
-/

namespace A207361.P12170425230565383298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061927 (n + 1) - A006322 (n + 1)

end

end A207361.P12170425230565383298

namespace A207361

/-- `A061927(n+1)-A006322(n+1)` -/
def P12170425230565383298.Spec : Prop :=
  ∀ n, P12170425230565383298.a n = A207361 n

end A207361

/-! ## A207361.P5183314293356260050

`A277229(n)+A000332(n+2)`
-/

namespace A207361.P5183314293356260050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277229 n + A000332 (n + 2)

end

end A207361.P5183314293356260050

namespace A207361

/-- `A277229(n)+A000332(n+2)` -/
def P5183314293356260050.Spec : Prop :=
  ∀ n, P5183314293356260050.a n = A207361 n

end A207361

/-! ## A207361.P13839311474698877707

`∑[∑{#}[n, n*#²]]`
-/

namespace A207361.P13839311474698877707
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), n * k ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207361.P13839311474698877707

namespace A207361

/-- `∑[∑{#}[n, n*#²]]` -/
def P13839311474698877707.Spec : Prop :=
  ∀ n, (P13839311474698877707.a n : ℤ) = A207361 n

end A207361

/-! ## A207361.P5964176237288324587

`∑[n*∑[fp[sqrt(n+1)]]]`
-/

namespace A207361.P5964176237288324587
noncomputable section

def f3 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n + 1 : ℝ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f3 j) 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207361.P5964176237288324587

namespace A207361

/-- `∑[n*∑[fp[sqrt(n+1)]]]` -/
def P5964176237288324587.Spec : Prop :=
  ∀ n, (P5964176237288324587.a n : ℤ) = A207361 n

end A207361

/-! ## A207361.P2092272571616857752

`∑[n*∑[n²]]%A161941(n+1)`
-/

namespace A207361.P2092272571616857752
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (A161941 (n + 1))

end

end A207361.P2092272571616857752

namespace A207361

/-- `∑[n*∑[n²]]%A161941(n+1)` -/
def P2092272571616857752.Spec : Prop :=
  ∀ n, P2092272571616857752.a n = A207361 n

end A207361

/-!
# A207362: Number of n X n 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A207362, there is no canonical definition to state claims against.
-/

/-! ## A207362.P14003327049645068921

`A207368(∑[4*n]+1)`
-/

namespace A207362.P14003327049645068921
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207368 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207362.P14003327049645068921

/-! ## A207362.P13577953213866122617

`record[A207368(Δ[A235355(n)])]`
-/

namespace A207362.P13577953213866122617
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207368 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207362.P13577953213866122617

/-! ## A207362.P11167307135448550255

`record[A207368(A330613(n+1))]`
-/

namespace A207362.P11167307135448550255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207368 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207362.P11167307135448550255

/-! ## A207362.P9005152842990546072

`record[A003982(n)*A207368(n+1)]`
-/

namespace A207362.P9005152842990546072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A207368 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207362.P9005152842990546072

/-! ## A207362.P15888125446254410148

`record[A207368(n+1)*A214505(n)]`
-/

namespace A207362.P15888125446254410148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207368 (n + 1) * A214505 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207362.P15888125446254410148

/-!
# A207363: Number of n X 3 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A207363, the canonical program `A207363.P4627691153910834279` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207363 has offset 1).

The definition of A207363 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207363.P13305449601220291656

`ogf((6+24x+6x^2+9x^3+6x^4-2x^5-2x^6+x^7)/(1-2x-2x^2+6x^3-6x^5+2x^6+2x^7-x^8))`
-/

namespace A207363.P13305449601220291656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 24, 6, 9, 6, -2, -2, 1] [1, -2, -2, 6, 0, -6, 2, 2, -1] n

end

end A207363.P13305449601220291656

namespace A207363

/-- `ogf((6+24x+6x^2+9x^3+6x^4-2x^5-2x^6+x^7)/(1-2x-2x^2+6x^3-6x^5+2x^6+2x^7-x^8))` -/
def P13305449601220291656.Spec : Prop :=
  ∀ n, P13305449601220291656.a n = A207363 (n + 1)

end A207363

/-! ## A207363.P4627691153910834279

`(C(n+3, 2)-(n+1)%2)*C(n+3, 2)`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207363

/-- `(C(n+3, 2)-(n+1)%2)*C(n+3, 2)` -/
def P4627691153910834279.Spec : Prop :=
  ∀ n, P4627691153910834279.a n = A207363 (n + 1)

theorem P4627691153910834279.correct : P4627691153910834279.Spec := by
  intro n
  simp only [A207363, Nat.add_sub_cancel]

end A207363

/-! ## A207363.P15570499137765733908

`(∑[n+2]+1)*(∑[n+2]+1-char[2*n])`
-/

namespace A207363.P15570499137765733908
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℤ) * (((∑ j ∈ Finset.range (n + 1), f2 j + 1 : ℕ) : ℤ) - ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ))

end

end A207363.P15570499137765733908

namespace A207363

/-- `(∑[n+2]+1)*(∑[n+2]+1-char[2*n])` -/
def P15570499137765733908.Spec : Prop :=
  ∀ n, P15570499137765733908.a n = A207363 (n + 1)

end A207363

/-! ## A207363.P6941275910560271417

`floor((A137928(n+2)+n+1)²/4)`
-/

namespace A207363.P6941275910560271417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((A137928 (n + 2) + (n + 1 : ℤ)) ^ 2 : ℚ) / 4⌋

end

end A207363.P6941275910560271417

namespace A207363

/-- `floor((A137928(n+2)+n+1)²/4)` -/
def P6941275910560271417.Spec : Prop :=
  ∀ n, P6941275910560271417.a n = A207363 (n + 1)

end A207363

/-! ## A207363.P8853478121404890579

`A002419(n+2)-A002492(A008619(n))`
-/

namespace A207363.P8853478121404890579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002419 (n + 2) - A002492 (A008619 n).toNat

end

end A207363.P8853478121404890579

namespace A207363

/-- `A002419(n+2)-A002492(A008619(n))` -/
def P8853478121404890579.Spec : Prop :=
  ∀ n, P8853478121404890579.a n = A207363 (n + 1)

end A207363

/-! ## A207363.P15217251612006811711

`floor(((char[2*n]-A002378(n+2))/2)²)`
-/

namespace A207363.P15217251612006811711
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - A002378 (n + 2) : ℚ) / 2) ^ 2⌋

end

end A207363.P15217251612006811711

namespace A207363

/-- `floor(((char[2*n]-A002378(n+2))/2)²)` -/
def P15217251612006811711.Spec : Prop :=
  ∀ n, P15217251612006811711.a n = A207363 (n + 1)

end A207363

/-! ## A207363.P5938418277113586685

`A002378(A000217(n+2))-A045896(n+1)`
-/

namespace A207363.P5938418277113586685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 (A000217 (n + 2)).toNat - A045896 (n + 1)

end

end A207363.P5938418277113586685

namespace A207363

/-- `A002378(A000217(n+2))-A045896(n+1)` -/
def P5938418277113586685.Spec : Prop :=
  ∀ n, P5938418277113586685.a n = A207363 (n + 1)

end A207363

/-! ## A207363.P677271853558284030

`A207368(A034856(n+2))`
-/

namespace A207363.P677271853558284030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207368 (A034856 (n + 2)).toNat

end

end A207363.P677271853558284030

namespace A207363

/-- `A207368(A034856(n+2))` -/
def P677271853558284030.Spec : Prop :=
  ∀ n, P677271853558284030.a n = A207363 (n + 1)

end A207363

/-! ## A207363.P9729702717533480768

`A355498(A085046(n+2))`
-/

namespace A207363.P9729702717533480768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355498 (A085046 (n + 2)).toNat

end

end A207363.P9729702717533480768

namespace A207363

/-- `A355498(A085046(n+2))` -/
def P9729702717533480768.Spec : Prop :=
  ∀ n, P9729702717533480768.a n = A207363 (n + 1)

end A207363

/-! ## A207363.P10391191458028593702

`A002620(or(1, n+1)+(n+2)²)`
-/

namespace A207363.P10391191458028593702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (Nat.lor 1 (n + 1) + (n + 2) ^ 2)

end

end A207363.P10391191458028593702

namespace A207363

/-- `A002620(or(1, n+1)+(n+2)²)` -/
def P10391191458028593702.Spec : Prop :=
  ∀ n, P10391191458028593702.a n = A207363 (n + 1)

end A207363

/-!
# A207364: Number of n X 4 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A207364, the canonical program `A207364.P4503126614471380378` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207364 has offset 1).

The definition of A207364 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207364.P4503126614471380378

`ogf((9+63x+54x^2+46x^3+15x^4-19x^5-22x^6+9x^7+10x^8-4x^9-2x^10+x^11)/(1-2x-4x^2+10x^3+5x^4-20x^5+20x^7-5x^8-10x^9+4x^10+2x^11-x^12))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207364

/-- `ogf((9+63x+54x^2+46x^3+15x^4-19x^5-22x^6+9x^7+10x^8-4x^9-2x^10+x^11)/(1-2x-4x^2+10x^3+5x^4-20x^5+20x^7-5x^8-10x^9+4x^10+2x^11-x^12))` -/
def P4503126614471380378.Spec : Prop :=
  ∀ n, P4503126614471380378.a n = A207364 (n + 1)

theorem P4503126614471380378.correct : P4503126614471380378.Spec := by
  intro n
  simp only [A207364, Nat.add_sub_cancel]

end A207364

/-! ## A207364.P2023101553866119751

`A207368(∑[n+4]+3)`
-/

namespace A207364.P2023101553866119751
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207368 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A207364.P2023101553866119751

namespace A207364

/-- `A207368(∑[n+4]+3)` -/
def P2023101553866119751.Spec : Prop :=
  ∀ n, P2023101553866119751.a n = A207364 (n + 1)

end A207364

/-!
# A207365: Number of nX5 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A207365, there is no canonical definition to state claims against.
-/

/-! ## A207365.P9967067950117167176

`A207368(A046691(n+3))`
-/

namespace A207365.P9967067950117167176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207368 (A046691 (n + 3)).toNat

end

end A207365.P9967067950117167176

/-!
# A207366: Number of nX6 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A207366, there is no canonical definition to state claims against.
-/

/-! ## A207366.P10470446642183093405

`A207368(A052905(n+3))`
-/

namespace A207366.P10470446642183093405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207368 (A052905 (n + 3)).toNat

end

end A207366.P10470446642183093405

/-!
# A207367: Number of nX7 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A207367, there is no canonical definition to state claims against.
-/

/-! ## A207367.P15850575274804720447

`A207368(A055999(n+4))`
-/

namespace A207367.P15850575274804720447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207368 (A055999 (n + 4)).toNat

end

end A207367.P15850575274804720447

/-!
# A207368: T(n,k)=Number of nXk 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A207368, there is no canonical definition to state claims against.
-/

/-! ## A207368.P16682982324626171080

`A208013(n+1)-A184955(n)%3`
-/

namespace A207368.P16682982324626171080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208013 (n + 1) - Int.tmod (A184955 n) 3

end

end A207368.P16682982324626171080

/-! ## A207368.P8885465549745955893

`A208013(n+1)-A055641(A005246(n))`
-/

namespace A207368.P8885465549745955893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208013 (n + 1) - A055641 (A005246 n).toNat

end

end A207368.P8885465549745955893

/-! ## A207368.P7267907419618584282

`A208013(n+1)-A102683(A001629(n))`
-/

namespace A207368.P7267907419618584282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208013 (n + 1) - A102683 (A001629 n).toNat

end

end A207368.P7267907419618584282

/-! ## A207368.P11316671755325332663

`A208013(n+1)-A102683(A030239(n))`
-/

namespace A207368.P11316671755325332663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208013 (n + 1) - A102683 (A030239 n).toNat

end

end A207368.P11316671755325332663

/-! ## A207368.P17797048364642135928

`A208013(n+1)-A101637(A046630(n))`
-/

namespace A207368.P17797048364642135928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208013 (n + 1) - A101637 (A046630 n).toNat

end

end A207368.P17797048364642135928

/-!
# A207369: Number of 4Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A207369, there is no canonical definition to state claims against.
-/

/-! ## A207369.P5148902467424190104

`A207026(n+1)/A207025(n+1)*A207026(n+1)`
-/

namespace A207369.P5148902467424190104
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207026 (n + 1) : ℚ) / (A207025 (n + 1) : ℚ) * (A207026 (n + 1) : ℚ)

end

end A207369.P5148902467424190104

/-! ## A207369.P18165143513981200433

`A207026(n+1)/A207027(n+1)*A207370(n+1)`
-/

namespace A207369.P18165143513981200433
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207026 (n + 1) : ℚ) / (A207027 (n + 1) : ℚ) * (A207370 (n + 1) : ℚ)

end

end A207369.P18165143513981200433

/-! ## A207369.P7747197919029410073

`A207370(n+1)/A207371(n+1)*A207370(n+1)`
-/

namespace A207369.P7747197919029410073
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207370 (n + 1) : ℚ) / (A207371 (n + 1) : ℚ) * (A207370 (n + 1) : ℚ)

end

end A207369.P7747197919029410073

/-! ## A207369.P10478868543897601775

`(A207026(n+1)/A207027(n+1))²*A207371(n+1)`
-/

namespace A207369.P10478868543897601775
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A207026 (n + 1) : ℚ) / (A207027 (n + 1) : ℚ)) ^ 2 * (A207371 (n + 1) : ℚ)

end

end A207369.P10478868543897601775

/-! ## A207369.P1623422659185978387

`A207026(n+1)²/A207025(n+1)`
-/

namespace A207369.P1623422659185978387
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207026 (n + 1) ^ 2 : ℚ) / (A207025 (n + 1) : ℚ)

end

end A207369.P1623422659185978387

/-! ## A207369.P13559819926958657072

`A207370(n+1)²/A207371(n+1)`
-/

namespace A207369.P13559819926958657072
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207370 (n + 1) ^ 2 : ℚ) / (A207371 (n + 1) : ℚ)

end

end A207369.P13559819926958657072

/-!
# A207370: Number of 5Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A207370, there is no canonical definition to state claims against.
-/

/-! ## A207370.P126524163599491962

`A207026(n+1)/A207025(n+1)*A207027(n+1)`
-/

namespace A207370.P126524163599491962
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207026 (n + 1) : ℚ) / (A207025 (n + 1) : ℚ) * (A207027 (n + 1) : ℚ)

end

end A207370.P126524163599491962

/-! ## A207370.P1655003534303665379

`A207027(n+1)/A207026(n+1)*A207369(n+1)`
-/

namespace A207370.P1655003534303665379
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207027 (n + 1) : ℚ) / (A207026 (n + 1) : ℚ) * (A207369 (n + 1) : ℚ)

end

end A207370.P1655003534303665379

/-! ## A207370.P6174842902684435436

`sqrt(A207369(n+1))*sqrt(A207371(n+1))`
-/

namespace A207370.P6174842902684435436
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A207369 (n + 1) : ℝ) * Real.sqrt (A207371 (n + 1) : ℝ)

end

end A207370.P6174842902684435436

/-! ## A207370.P567892679698569500

`A207026(n+1)/A207027(n+1)*A207371(n+1)`
-/

namespace A207370.P567892679698569500
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207026 (n + 1) : ℚ) / (A207027 (n + 1) : ℚ) * (A207371 (n + 1) : ℚ)

end

end A207370.P567892679698569500

/-! ## A207370.P2916196056541112025

`sqrt(A207369(n+1)*A207371(n+1))`
-/

namespace A207370.P2916196056541112025
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A207369 (n + 1) * A207371 (n + 1) : ℝ)

end

end A207370.P2916196056541112025

/-!
# A207371: Number of 6Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A207371, there is no canonical definition to state claims against.
-/

/-! ## A207371.P12080916521948834040

`A207027(n+1)/A207026(n+1)*A207370(n+1)`
-/

namespace A207371.P12080916521948834040
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207027 (n + 1) : ℚ) / (A207026 (n + 1) : ℚ) * (A207370 (n + 1) : ℚ)

end

end A207371.P12080916521948834040

/-! ## A207371.P6140475017089695791

`A207370(n+1)/A207369(n+1)*A207370(n+1)`
-/

namespace A207371.P6140475017089695791
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207370 (n + 1) : ℚ) / (A207369 (n + 1) : ℚ) * (A207370 (n + 1) : ℚ)

end

end A207371.P6140475017089695791

/-! ## A207371.P12539987323962545740

`(A207370(n+1)/A207026(n+1))²*A207025(n+1)`
-/

namespace A207371.P12539987323962545740
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A207370 (n + 1) : ℚ) / (A207026 (n + 1) : ℚ)) ^ 2 * (A207025 (n + 1) : ℚ)

end

end A207371.P12539987323962545740

/-! ## A207371.P14345023228256602733

`(A207027(n+1)/A207026(n+1))²*A207369(n+1)`
-/

namespace A207371.P14345023228256602733
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A207027 (n + 1) : ℚ) / (A207026 (n + 1) : ℚ)) ^ 2 * (A207369 (n + 1) : ℚ)

end

end A207371.P14345023228256602733

/-! ## A207371.P6854214985966366106

`A207027(n+1)/A207028(n+1)*A207372(n+1)`
-/

namespace A207371.P6854214985966366106
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207027 (n + 1) : ℚ) / (A207028 (n + 1) : ℚ) * (A207372 (n + 1) : ℚ)

end

end A207371.P6854214985966366106

/-! ## A207371.P9137680746367600934

`A207027(n+1)²/A207025(n+1)`
-/

namespace A207371.P9137680746367600934
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207027 (n + 1) ^ 2 : ℚ) / (A207025 (n + 1) : ℚ)

end

end A207371.P9137680746367600934

/-! ## A207371.P15215099870078462655

`A207370(n+1)²/A207369(n+1)`
-/

namespace A207371.P15215099870078462655
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207370 (n + 1) ^ 2 : ℚ) / (A207369 (n + 1) : ℚ)

end

end A207371.P15215099870078462655

/-!
# A207372: Number of 7Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A207372, there is no canonical definition to state claims against.
-/

/-! ## A207372.P17958562717259766480

`A207027(n+1)/A207025(n+1)*A207028(n+1)`
-/

namespace A207372.P17958562717259766480
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207027 (n + 1) : ℚ) / (A207025 (n + 1) : ℚ) * (A207028 (n + 1) : ℚ)

end

end A207372.P17958562717259766480

/-! ## A207372.P655118949695627985

`A207028(n+1)/A207026(n+1)*A207370(n+1)`
-/

namespace A207372.P655118949695627985
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207028 (n + 1) : ℚ) / (A207026 (n + 1) : ℚ) * (A207370 (n + 1) : ℚ)

end

end A207372.P655118949695627985

/-! ## A207372.P14058202822867646582

`A207028(n+1)/A207027(n+1)*A207371(n+1)`
-/

namespace A207372.P14058202822867646582
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207028 (n + 1) : ℚ) / (A207027 (n + 1) : ℚ) * (A207371 (n + 1) : ℚ)

end

end A207372.P14058202822867646582

/-! ## A207372.P5685573727539812975

`A207368(A167499(n+5)+2)`
-/

namespace A207372.P5685573727539812975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207368 (A167499 (n + 5) + 2).toNat

end

end A207372.P5685573727539812975

/-!
# A207373: Numbers whose square is the product of a number and its reverse.

The programs for A207373, there is no canonical definition to state claims against.
-/

/-! ## A207373.P4781017754117719541

`sqrt(A076750(n+1))`
-/

namespace A207373.P4781017754117719541
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A076750 (n + 1) : ℝ)

end

end A207373.P4781017754117719541

/-!
# A207374: Composites of the form 24n - 1.

The programs for A207374, the canonical program `A207374.P13770049416812500922` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207374 has offset 1).

The definition of A207374 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2972 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207374.P13770049416812500922

`filter[A183010(n+1), A373979(#)]`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A207374

/-- `filter[A183010(n+1), A373979(#)]` -/
def P13770049416812500922.Spec : Prop :=
  ∀ n, P13770049416812500922.a n = A207374 (n + 1)

theorem P13770049416812500922.correct : P13770049416812500922.Spec := by
  intro n
  simp only [A207374, Nat.add_sub_cancel]

end A207374

/-! ## A207374.P1896822161408864332

`∩[A092256(n+1), A183010(n)]`
-/

namespace A207374.P1896822161408864332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092256 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183010 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A207374.P1896822161408864332

namespace A207374

/-- `∩[A092256(n+1), A183010(n)]` -/
def P1896822161408864332.Spec : Prop :=
  ∀ n, (P1896822161408864332.a n : ℤ) = A207374 (n + 1)

end A207374

/-! ## A207374.P14418820315682568557

`filter[A133655(3*n), A373979(#)]`
-/

namespace A207374.P14418820315682568557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133655 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373979 (f1 j).toNat = 1) n)

end

end A207374.P14418820315682568557

namespace A207374

/-- `filter[A133655(3*n), A373979(#)]` -/
def P14418820315682568557.Spec : Prop :=
  ∀ n, P14418820315682568557.a n = A207374 (n + 1)

end A207374

/-! ## A207374.P17160497352454069206

`∩[A004771(n), A092256(n+1)]`
-/

namespace A207374.P17160497352454069206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004771 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092256 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A207374.P17160497352454069206

namespace A207374

/-- `∩[A004771(n), A092256(n+1)]` -/
def P17160497352454069206.Spec : Prop :=
  ∀ n, (P17160497352454069206.a n : ℤ) = A207374 (n + 1)

end A207374

/-! ## A207374.P2955147411177631842

`∩[A092256(n+1), A133655(n)]`
-/

namespace A207374.P2955147411177631842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092256 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133655 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A207374.P2955147411177631842

namespace A207374

/-- `∩[A092256(n+1), A133655(n)]` -/
def P2955147411177631842.Spec : Prop :=
  ∀ n, (P2955147411177631842.a n : ℤ) = A207374 (n + 1)

end A207374

/-! ## A207374.P1933159667271850586

`filter[a(n-1)+24, A005171(#)]` with `a(0)=47`
-/

namespace A207374.P1933159667271850586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [47] fun n f1 =>
  f1 (n - 1) + 24

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j) = 1) n)

end

end A207374.P1933159667271850586

namespace A207374

/-- `filter[a(n-1)+24, A005171(#)]` -/
def P1933159667271850586.Spec : Prop :=
  ∀ n, (P1933159667271850586.a n : ℤ) = A207374 (n + 1)

end A207374

/-! ## A207374.P15536782291223615356

`filter[A183010(n+1), A005171(#)]`
-/

namespace A207374.P15536782291223615356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183010 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A207374.P15536782291223615356

namespace A207374

/-- `filter[A183010(n+1), A005171(#)]` -/
def P15536782291223615356.Spec : Prop :=
  ∀ n, P15536782291223615356.a n = A207374 (n + 1)

end A207374

/-! ## A207374.P16989720206699434941

`filter[A183010(n+1), A066247(#)]`
-/

namespace A207374.P16989720206699434941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183010 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A207374.P16989720206699434941

namespace A207374

/-- `filter[A183010(n+1), A066247(#)]` -/
def P16989720206699434941.Spec : Prop :=
  ∀ n, P16989720206699434941.a n = A207374 (n + 1)

end A207374

/-! ## A207374.P9517042594267071420

`filter[A183010(n+1), A202238(#)]`
-/

namespace A207374.P9517042594267071420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183010 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A207374.P9517042594267071420

namespace A207374

/-- `filter[A183010(n+1), A202238(#)]` -/
def P9517042594267071420.Spec : Prop :=
  ∀ n, P9517042594267071420.a n = A207374 (n + 1)

end A207374

/-! ## A207374.P5920338572649850808

`filter[A183010(n+1), A292438(#)]`
-/

namespace A207374.P5920338572649850808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183010 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A207374.P5920338572649850808

namespace A207374

/-- `filter[A183010(n+1), A292438(#)]` -/
def P5920338572649850808.Spec : Prop :=
  ∀ n, P5920338572649850808.a n = A207374 (n + 1)

end A207374

/-! ## A207374.P15295374323307899537

`filter[A183010(n+1), A323162(#)]`
-/

namespace A207374.P15295374323307899537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183010 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A207374.P15295374323307899537

namespace A207374

/-- `filter[A183010(n+1), A323162(#)]` -/
def P15295374323307899537.Spec : Prop :=
  ∀ n, P15295374323307899537.a n = A207374 (n + 1)

end A207374

/-! ## A207374.P6406327626015865109

`filter[A133655(3*n), A066247(#)]`
-/

namespace A207374.P6406327626015865109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133655 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A207374.P6406327626015865109

namespace A207374

/-- `filter[A133655(3*n), A066247(#)]` -/
def P6406327626015865109.Spec : Prop :=
  ∀ n, P6406327626015865109.a n = A207374 (n + 1)

end A207374

/-! ## A207374.P11146738689742124400

`filter[A133655(3*n), A202238(#)]`
-/

namespace A207374.P11146738689742124400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133655 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A207374.P11146738689742124400

namespace A207374

/-- `filter[A133655(3*n), A202238(#)]` -/
def P11146738689742124400.Spec : Prop :=
  ∀ n, P11146738689742124400.a n = A207374 (n + 1)

end A207374

/-! ## A207374.P4935401879564336289

`filter[A133655(3*n), A323162(#)]`
-/

namespace A207374.P4935401879564336289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133655 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A207374.P4935401879564336289

namespace A207374

/-- `filter[A133655(3*n), A323162(#)]` -/
def P4935401879564336289.Spec : Prop :=
  ∀ n, P4935401879564336289.a n = A207374 (n + 1)

end A207374

/-! ## A207374.P10210881438176684824

`filter[A017653(2*n+1), A005171(#)]`
-/

namespace A207374.P10210881438176684824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017653 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A207374.P10210881438176684824

namespace A207374

/-- `filter[A017653(2*n+1), A005171(#)]` -/
def P10210881438176684824.Spec : Prop :=
  ∀ n, P10210881438176684824.a n = A207374 (n + 1)

end A207374

/-! ## A207374.P3403241951927256166

`∩[A004215(n+1), A092256(n+1)]`
-/

namespace A207374.P3403241951927256166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004215 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092256 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A207374.P3403241951927256166

namespace A207374

/-- `∩[A004215(n+1), A092256(n+1)]` -/
def P3403241951927256166.Spec : Prop :=
  ∀ n, (P3403241951927256166.a n : ℤ) = A207374 (n + 1)

end A207374

/-! ## A207374.P1858597592352160947

`∩[A092256(n+1), A214328(n+1)]`
-/

namespace A207374.P1858597592352160947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092256 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214328 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A207374.P1858597592352160947

namespace A207374

/-- `∩[A092256(n+1), A214328(n+1)]` -/
def P1858597592352160947.Spec : Prop :=
  ∀ n, (P1858597592352160947.a n : ℤ) = A207374 (n + 1)

end A207374

/-! ## A207374.P17972849165400057749

`∩[A004214(n+1), A092256(n+1)]`
-/

namespace A207374.P17972849165400057749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004214 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092256 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A207374.P17972849165400057749

namespace A207374

/-- `∩[A004214(n+1), A092256(n+1)]` -/
def P17972849165400057749.Spec : Prop :=
  ∀ n, (P17972849165400057749.a n : ℤ) = A207374 (n + 1)

end A207374

/-! ## A207374.P4338894659442747315

`∩[A004436(n+1), A092256(n+1)]`
-/

namespace A207374.P4338894659442747315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092256 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A207374.P4338894659442747315

namespace A207374

/-- `∩[A004436(n+1), A092256(n+1)]` -/
def P4338894659442747315.Spec : Prop :=
  ∀ n, (P4338894659442747315.a n : ℤ) = A207374 (n + 1)

end A207374

/-! ## A207374.P1924213927417712017

`∩[A004440(n+1), A092256(n+1)]`
-/

namespace A207374.P1924213927417712017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004440 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092256 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A207374.P1924213927417712017

namespace A207374

/-- `∩[A004440(n+1), A092256(n+1)]` -/
def P1924213927417712017.Spec : Prop :=
  ∀ n, (P1924213927417712017.a n : ℤ) = A207374 (n + 1)

end A207374

/-!
# A207375: Irregular array read by rows in which row n lists the (one or two) central divisors of n in increasing order.

The programs for A207375, there is no canonical definition to state claims against.
-/

/-! ## A207375.P6955897793776818445

`A162348(comp[2*n²])`
-/

namespace A207375.P6955897793776818445
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162348 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A207375.P6955897793776818445

/-! ## A207375.P4884204757147648442

`A178686(A068976(n+1))+A057058(n+1)`
-/

namespace A207375.P4884204757147648442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178686 (A068976 (n + 1)).toNat + A057058 (n + 1)

end

end A207375.P4884204757147648442

/-! ## A207375.P10117527961157625689

`A280738(n+1)+A025466(A045663(n))`
-/

namespace A207375.P10117527961157625689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280738 (n + 1) + A025466 (A045663 n).toNat

end

end A207375.P10117527961157625689

/-! ## A207375.P8499851275480053338

`A190783(A190783(n))*A280738(n+1)`
-/

namespace A207375.P8499851275480053338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190783 (A190783 n).toNat * A280738 (n + 1)

end

end A207375.P8499851275480053338

/-! ## A207375.P4344652709035385747

`A027750(lt[A141021(3*n), A120750(n+1)])`
-/

namespace A207375.P4344652709035385747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141021 (3 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120750 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027750 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A207375.P4344652709035385747

/-!
# A207376: Sum of central divisors of n.

The programs for A207376, there is no canonical definition to state claims against.
-/

/-! ## A207376.P13409732348407146719

`A000203(n+1)-A323643(n+1)`
-/

namespace A207376.P13409732348407146719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A323643 (n + 1)

end

end A207376.P13409732348407146719

/-! ## A207376.P7408295253463958069

`A063655(1+n)/Δ[A028392(n)]`
-/

namespace A207376.P7408295253463958069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028392 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063655 (1 + n) : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A207376.P7408295253463958069

/-! ## A207376.P3364435509394642099

`A063655(n+1)-A037213(n+1)`
-/

namespace A207376.P3364435509394642099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063655 (n + 1) - A037213 (n + 1)

end

end A207376.P3364435509394642099

/-! ## A207376.P15991324213752289597

`A063655(n+1)/2*A275437(n)`
-/

namespace A207376.P15991324213752289597
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063655 (n + 1) : ℚ) / 2 * (A275437 n : ℚ)

end

end A207376.P15991324213752289597

/-! ## A207376.P4347915494340563600

`A063655(n+1)/(2-A049240(n+1))`
-/

namespace A207376.P4347915494340563600
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063655 (n + 1) : ℚ) / (2 - A049240 (n + 1) : ℚ)

end

end A207376.P4347915494340563600

/-! ## A207376.P6613392653872203225

`A078898(A063655(n+1)*A275437(n))`
-/

namespace A207376.P6613392653872203225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A063655 (n + 1) * A275437 n).toNat

end

end A207376.P6613392653872203225

/-! ## A207376.P16061884916263217194

`A033677(n+1)+A033676(n+1)%A033677(n+1)`
-/

namespace A207376.P16061884916263217194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (n + 1) + Int.tmod (A033676 (n + 1)) (A033677 (n + 1))

end

end A207376.P16061884916263217194

/-! ## A207376.P12701851408114633833

`A033677(n+1)+A063655(n+1)%A033677(n+1)`
-/

namespace A207376.P12701851408114633833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (n + 1) + Int.tmod (A063655 (n + 1)) (A033677 (n + 1))

end

end A207376.P12701851408114633833

/-! ## A207376.P13044367682583163749

`A026922(A262767(n+1)*A275437(n))`
-/

namespace A207376.P13044367682583163749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026922 (A262767 (n + 1) * A275437 n).toNat

end

end A207376.P13044367682583163749

/-! ## A207376.P5734371836543317045

`A001065(n+1)+n+1-A323643(n+1)`
-/

namespace A207376.P5734371836543317045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (n + 1) + (n + 1 : ℤ) - A323643 (n + 1)

end

end A207376.P5734371836543317045

/-! ## A207376.P15932200211619245697

`abs(A323643(n+1)-A064987(n+1)/(n+1))`
-/

namespace A207376.P15932200211619245697
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A323643 (n + 1) : ℚ) - (A064987 (n + 1) : ℚ) / (n + 1 : ℚ)|

end

end A207376.P15932200211619245697

/-! ## A207376.P1991322466614937447

`abs(A323643(n+1)-(A237588(n+1)+Δ[n²]))`
-/

namespace A207376.P1991322466614937447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A323643 (n + 1) - (A237588 (n + 1) + ((f1 (n + 1) : ℤ) - (f1 n : ℤ)))|

end

end A207376.P1991322466614937447

/-! ## A207376.P10269650679650389816

`A000593(n+1)+A146076(n+1)-A323643(n+1)`
-/

namespace A207376.P10269650679650389816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000593 (n + 1) + (A146076 (n + 1) - A323643 (n + 1))

end

end A207376.P10269650679650389816

/-! ## A207376.P9538260749968765274

`A079667(n+1)+A117004(n+1)-A323643(n+1)`
-/

namespace A207376.P9538260749968765274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079667 (n + 1) + (A117004 (n + 1) - A323643 (n + 1))

end

end A207376.P9538260749968765274

/-! ## A207376.P2317919004882675943

`A011772(n+1)+A344765(n+1)-A323643(n+1)`
-/

namespace A207376.P2317919004882675943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011772 (n + 1) + (A344765 (n + 1) - A323643 (n + 1))

end

end A207376.P2317919004882675943

/-!
# A207377: Triangle read by rows in which row n lists the parts of the last section of the set of partitions of n in nondecreasing order.

The programs for A207377, there is no canonical definition to state claims against.
-/

/-! ## A207377.P5061684136093181554

`A135010(n+1)-A015526(A350332(n+5))`
-/

namespace A207377.P5061684136093181554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135010 (n + 1) - A015526 (A350332 (n + 5)).toNat

end

end A207377.P5061684136093181554

/-! ## A207377.P1671724343779504702

`A135010(A334926(3*n+2)+n)`
-/

namespace A207377.P1671724343779504702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135010 (A334926 (3 * n + 2) + (n : ℤ)).toNat

end

end A207377.P1671724343779504702

/-! ## A207377.P1248110352557211847

`A135010(n+1)-A025469(A059119(n))`
-/

namespace A207377.P1248110352557211847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135010 (n + 1) - A025469 (A059119 n).toNat

end

end A207377.P1248110352557211847

/-! ## A207377.P9160445117363637068

`A135010(n+1)-A010054(A298911(n+2))`
-/

namespace A207377.P9160445117363637068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135010 (n + 1) - A010054 (A298911 (n + 2)).toNat

end

end A207377.P9160445117363637068

/-!
# A207378: Triangle read by rows in which row n lists the parts of the last section of the set of partitions of n in nonincreasing order.

The programs for A207378, there is no canonical definition to state claims against.
-/

/-! ## A207378.P2526823141210350990

`or(A138151(n+1), A179527(A155495(n)))`
-/

namespace A207378.P2526823141210350990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A138151 (n + 1)) (A179527 (A155495 n).toNat)

end

end A207378.P2526823141210350990

/-! ## A207378.P5432794319243187859

`A138151(n+1)+A025469(A094216(n+1))`
-/

namespace A207378.P5432794319243187859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138151 (n + 1) + A025469 (A094216 (n + 1)).toNat

end

end A207378.P5432794319243187859

/-! ## A207378.P7783652603873349009

`A138121(n+1)+A010051(A223864(n+1))`
-/

namespace A207378.P7783652603873349009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138121 (n + 1) + A010051 (A223864 (n + 1)).toNat

end

end A207378.P7783652603873349009

/-! ## A207378.P5381354267506951724

`or(A138151(n+1), A316345(A008292(n+1)))`
-/

namespace A207378.P5381354267506951724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A138151 (n + 1)) (A316345 (A008292 (n + 1)).toNat)

end

end A207378.P5381354267506951724

/-! ## A207378.P4723030396182352115

`A138151(A138138(A006128(n+1)))`
-/

namespace A207378.P4723030396182352115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138151 (A138138 (A006128 (n + 1)).toNat).toNat

end

end A207378.P4723030396182352115

/-!
# A207379: Triangle read by rows: T(n,k) = number of parts that are in the k-th column of the last section of the set of partitions of n.

The programs for A207379, there is no canonical definition to state claims against.
-/

/-! ## A207379.P4429018789851163744

`A294903(A136170(n))`
-/

namespace A207379.P4429018789851163744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294903 (A136170 n).toNat

end

end A207379.P4429018789851163744

/-! ## A207379.P8127033261845222968

`A122922(7*A095133(n+1))`
-/

namespace A207379.P8127033261845222968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122922 (7 * A095133 (n + 1)).toNat

end

end A207379.P8127033261845222968

/-! ## A207379.P1341677554300268526

`A004218(6^A220163(n+1))`
-/

namespace A207379.P1341677554300268526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004218 (SequenceMachineLib.roundAway ((6 : ℚ) ^ (A220163 (n + 1) : ℤ))).toNat

end

end A207379.P1341677554300268526

/-! ## A207379.P6985148169076376725

`A215887(6^A220163(n+1))`
-/

namespace A207379.P6985148169076376725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215887 (SequenceMachineLib.roundAway ((6 : ℚ) ^ (A220163 (n + 1) : ℤ))).toNat

end

end A207379.P6985148169076376725

/-! ## A207379.P1134979189867783208

`A055642(A001248(n+1)%A110519(n))`
-/

namespace A207379.P1134979189867783208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (Int.tmod (A001248 (n + 1)) (A110519 n)).toNat

end

end A207379.P1134979189867783208

/-!
# A207380: Total area of the shadows of the three views of a three-dimensional version of the modular table of partitions with n sections.

The programs for A207380, there is no canonical definition to state claims against.
-/

/-! ## A207380.P18136782791658655404

`A066186(n)+A000217(n)+A006128(n)`
-/

namespace A207380.P18136782791658655404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066186 n + A000217 n + A006128 n

end

end A207380.P18136782791658655404

/-! ## A207380.P16901959772875454440

`n*A000041(n)+A000217(n)+A006128(n)`
-/

namespace A207380.P16901959772875454440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000041 n + A000217 n + A006128 n

end

end A207380.P16901959772875454440

/-! ## A207380.P16490318434267211467

`A066186(n)+A210970(n)-A006128(n)`
-/

namespace A207380.P16490318434267211467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066186 n + (A210970 n - A006128 n)

end

end A207380.P16490318434267211467

/-! ## A207380.P5423181658459929280

`A006128(n)-(∑[A001489(n)]-A066186(n))`
-/

namespace A207380.P5423181658459929280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006128 n - (∑ j ∈ Finset.range (n + 1), f1 j - A066186 n)

end

end A207380.P5423181658459929280

/-! ## A207380.P7688876417924695296

`A006128(n)-(A001489(∑[n])-A066186(n))`
-/

namespace A207380.P7688876417924695296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006128 n - (A001489 (∑ j ∈ Finset.range (n + 1), f1 j) - A066186 n)

end

end A207380.P7688876417924695296

/-!
# A207381: Total sum of the odd-indexed parts of all partitions of n.

The programs for A207381, there is no canonical definition to state claims against.
-/

/-! ## A207381.P4147163250860039634

`A066897(n+1)+A207382(n+1)`
-/

namespace A207381.P4147163250860039634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066897 (n + 1) + A207382 (n + 1)

end

end A207381.P4147163250860039634

/-! ## A207381.P1203366403457914132

`A066186(n+1)-A207382(n+1)`
-/

namespace A207381.P1203366403457914132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066186 (n + 1) - A207382 (n + 1)

end

end A207381.P1203366403457914132

/-! ## A207381.P603291474296062951

`A207382(n+1)+A090868(2*(n+1))`
-/

namespace A207381.P603291474296062951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207382 (n + 1) + A090868 (2 * (n + 1))

end

end A207381.P603291474296062951

/-! ## A207381.P18089187960590584019

`(n+1)*A000041(n+1)-A207382(n+1)`
-/

namespace A207381.P18089187960590584019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000041 (n + 1) - A207382 (n + 1)

end

end A207381.P18089187960590584019

/-! ## A207381.P12629569980639821389

`A066898(n+1)+A209423(n+1)+A207382(n+1)`
-/

namespace A207381.P12629569980639821389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066898 (n + 1) + (A209423 (n + 1) + A207382 (n + 1))

end

end A207381.P12629569980639821389

/-! ## A207381.P13265163444071882551

`A006128(n+1)+A207382(n+1)-A066898(n+1)`
-/

namespace A207381.P13265163444071882551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006128 (n + 1) + (A207382 (n + 1) - A066898 (n + 1))

end

end A207381.P13265163444071882551

/-!
# A207382: Sum of the even-indexed parts of all partitions of n.

The programs for A207382, there is no canonical definition to state claims against.
-/

/-! ## A207382.P11157680172481618172

`A066186(n+1)-A207381(n+1)`
-/

namespace A207382.P11157680172481618172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066186 (n + 1) - A207381 (n + 1)

end

end A207382.P11157680172481618172

/-! ## A207382.P10239097014150422017

`A207381(n+1)-A066897(n+1)`
-/

namespace A207382.P10239097014150422017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207381 (n + 1) - A066897 (n + 1)

end

end A207382.P10239097014150422017

/-! ## A207382.P5962856597581473309

`A207381(n+1)-A090868(2*(n+1))`
-/

namespace A207382.P5962856597581473309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207381 (n + 1) - A090868 (2 * (n + 1))

end

end A207382.P5962856597581473309

/-! ## A207382.P1250160742297356142

`(n+1)*A000041(n+1)-A207381(n+1)`
-/

namespace A207382.P1250160742297356142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000041 (n + 1) - A207381 (n + 1)

end

end A207382.P1250160742297356142

/-! ## A207382.P10361975000032038593

`A066898(n+1)+A207381(n+1)-A006128(n+1)`
-/

namespace A207382.P10361975000032038593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066898 (n + 1) + (A207381 (n + 1) - A006128 (n + 1))

end

end A207382.P10361975000032038593

/-! ## A207382.P17806856764470708256

`A207381(n+1)-(A209423(n+1)+A066898(n+1))`
-/

namespace A207382.P17806856764470708256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207381 (n + 1) - (A209423 (n + 1) + A066898 (n + 1))

end

end A207382.P17806856764470708256

/-!
# A207383: Triangle read by rows: T(n,k) is the sum of parts of size k in the last section of the set of partitions of n.

The programs for A207383, there is no canonical definition to state claims against.
-/

/-! ## A207383.P1374222023868324815

`(col(n)+1)*A182703(C(row(n)+1, 2)+col(n)+1)`
-/

namespace A207383.P1374222023868324815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 1 : ℤ) * A182703 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + (SequenceMachineLib.triCol n + 1))

end

end A207383.P1374222023868324815

/-! ## A207383.P11040580055472398786

`A182703(n+1)*(col(n)+1)`
-/

namespace A207383.P11040580055472398786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182703 (n + 1) * (SequenceMachineLib.triCol n + 1 : ℤ)

end

end A207383.P11040580055472398786

/-! ## A207383.P17663524271496161581

`A002260(1+n)*A182703(n+1)`
-/

namespace A207383.P17663524271496161581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (1 + n) * A182703 (n + 1)

end

end A207383.P17663524271496161581

/-! ## A207383.P8632685210823624289

`A182703(n+1)*(A002262(n)+1)`
-/

namespace A207383.P8632685210823624289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182703 (n + 1) * (A002262 n + 1)

end

end A207383.P8632685210823624289

/-! ## A207383.P858192637137182528

`A299769(n+1)/A002260(n+1)`
-/

namespace A207383.P858192637137182528
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A299769 (n + 1) : ℚ) / (A002260 (n + 1) : ℚ)

end

end A207383.P858192637137182528

/-! ## A207383.P1449959406222460568

`A138785(n+1)/A299768(n+1)*A299769(n+1)`
-/

namespace A207383.P1449959406222460568
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A138785 (n + 1) : ℚ) / (A299768 (n + 1) : ℚ) * (A299769 (n + 1) : ℚ)

end

end A207383.P1449959406222460568

/-! ## A207383.P18287545249218917785

`A004736(A038722(n+1))*A182703(n+1)`
-/

namespace A207383.P18287545249218917785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (A038722 (n + 1)).toNat * A182703 (n + 1)

end

end A207383.P18287545249218917785

/-! ## A207383.P15878921319398116975

`A182703(n+1)*A207377(∑[A182703(n+1)])`
-/

namespace A207383.P15878921319398116975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182703 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182703 (n + 1) * A207377 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A207383.P15878921319398116975

/-! ## A207383.P7033236567803021789

`A182703(n+1)/A228524(n+1)*A228527(n+1)`
-/

namespace A207383.P7033236567803021789
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182703 (n + 1) : ℚ) / (A228524 (n + 1) : ℚ) * (A228527 (n + 1) : ℚ)

end

end A207383.P7033236567803021789

/-!
# A207384: A206815(n+1)-A206815(n).

The programs for A207384, there is no canonical definition to state claims against.
-/

/-! ## A207384.P12583707215275719858

`A206815(n+2)-A206815(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A207384.P12583707215275719858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206815 (n + 2) - A206815 (n + 1)

end

end A207384.P12583707215275719858

/-! ## A207384.P18393897681773307540

`Δ[A206815(1+n)]`
-/

namespace A207384.P18393897681773307540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206815 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A207384.P18393897681773307540

/-!
# A207385: A206818(n+1)-A206818(n).

The programs for A207385, there is no canonical definition to state claims against.
-/

/-! ## A207385.P6137773255470902969

`A206818(n+2)-A206818(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A207385.P6137773255470902969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206818 (n + 2) - A206818 (n + 1)

end

end A207385.P6137773255470902969

/-! ## A207385.P18155478409682047501

`Δ[A206818(1+n)]`
-/

namespace A207385.P18155478409682047501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206818 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A207385.P18155478409682047501

/-! ## A207385.P4493493416614903520

`Δ[comp[A206815(1+n)-1]]`
-/

namespace A207385.P4493493416614903520
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206815 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A207385.P4493493416614903520

/-!
# A207386: G.f.: Sum_{n>=0} Product_{k=1..n} (q^k - 1) where q = (1+x)/(1+x^3).

The programs for A207386, there is no canonical definition to state claims against.
-/

/-! ## A207386.P13818392837881153900

`A166711(floor(A002720(n)/(n+1)))`
-/

namespace A207386.P13818392837881153900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166711 ⌊(A002720 n : ℚ) / (n + 1 : ℚ)⌋.toNat

end

end A207386.P13818392837881153900

/-! ## A207386.P7548066842453020525

`A008611(A218677(n)+A026490(n+1))`
-/

namespace A207386.P7548066842453020525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (A218677 n + A026490 (n + 1)).toNat

end

end A207386.P7548066842453020525

/-! ## A207386.P8354614367306056856

`A004396(ceil(A002720(n)/A002113(n+2)))`
-/

namespace A207386.P8354614367306056856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 ⌈(A002720 n : ℚ) / (A002113 (n + 2) : ℚ)⌉.toNat

end

end A207386.P8354614367306056856

/-!
# A207387: Number of n X n 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207387, there is no canonical definition to state claims against.
-/

/-! ## A207387.P2313512103412689077

`A207391(∑[4*n]+1)`
-/

namespace A207387.P2313512103412689077
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207391 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207387.P2313512103412689077

/-! ## A207387.P14415894430658860722

`record[A207391(Δ[A235355(n)])]`
-/

namespace A207387.P14415894430658860722
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207391 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207387.P14415894430658860722

/-! ## A207387.P5533422371956803552

`record[A003982(n)*A207391(n+1)]`
-/

namespace A207387.P5533422371956803552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A207391 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207387.P5533422371956803552

/-!
# A207388: Number of n X 5 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207388, the canonical program `A207388.P7407571902104400433` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207388 has offset 1).

The definition of A207388 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207388.P7407571902104400433

`ogf((14+112x-132x^2+12x^3+12x^4-2x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207388

/-- `ogf((14+112x-132x^2+12x^3+12x^4-2x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P7407571902104400433.Spec : Prop :=
  ∀ n, P7407571902104400433.a n = A207388 (n + 1)

theorem P7407571902104400433.correct : P7407571902104400433.Spec := by
  intro n
  simp only [A207388, Nat.add_sub_cancel]

end A207388

/-! ## A207388.P4269556994596813741

`A207391(A046691(n+3))`
-/

namespace A207388.P4269556994596813741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207391 (A046691 (n + 3)).toNat

end

end A207388.P4269556994596813741

namespace A207388

/-- `A207391(A046691(n+3))` -/
def P4269556994596813741.Spec : Prop :=
  ∀ n, P4269556994596813741.a n = A207388 (n + 1)

end A207388

/-!
# A207389: Number of n X 6 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207389, the canonical program `A207389.P2726529604894547298` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207389 has offset 1).

The definition of A207389 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207389.P2726529604894547298

`ogf((21+294x-339x^2-62x^3+139x^4-36x^5+3x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207389

/-- `ogf((21+294x-339x^2-62x^3+139x^4-36x^5+3x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P2726529604894547298.Spec : Prop :=
  ∀ n, P2726529604894547298.a n = A207389 (n + 1)

theorem P2726529604894547298.correct : P2726529604894547298.Spec := by
  intro n
  simp only [A207389, Nat.add_sub_cancel]

end A207389

/-! ## A207389.P2343481308374107025

`A207391(A052905(n+3))`
-/

namespace A207389.P2343481308374107025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207391 (A052905 (n + 3)).toNat

end

end A207389.P2343481308374107025

namespace A207389

/-- `A207391(A052905(n+3))` -/
def P2343481308374107025.Spec : Prop :=
  ∀ n, P2343481308374107025.a n = A207389 (n + 1)

end A207389

/-!
# A207390: Number of n X 7 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207390, the canonical program `A207390.P8469767903641271238` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207390 has offset 1).

The definition of A207390 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207390.P8469767903641271238

`ogf((31+713x-705x^2-677x^3+961x^4-341x^5+45x^6-3x^7)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207390

/-- `ogf((31+713x-705x^2-677x^3+961x^4-341x^5+45x^6-3x^7)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))` -/
def P8469767903641271238.Spec : Prop :=
  ∀ n, P8469767903641271238.a n = A207390 (n + 1)

theorem P8469767903641271238.correct : P8469767903641271238.Spec := by
  intro n
  simp only [A207390, Nat.add_sub_cancel]

end A207390

/-! ## A207390.P10161985264250033701

`A207391(A055999(n+4))`
-/

namespace A207390.P10161985264250033701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207391 (A055999 (n + 4)).toNat

end

end A207390.P10161985264250033701

namespace A207390

/-- `A207391(A055999(n+4))` -/
def P10161985264250033701.Spec : Prop :=
  ∀ n, P10161985264250033701.a n = A207390 (n + 1)

end A207390

/-!
# A207391: T(n,k)=Number of nXk 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207391, there is no canonical definition to state claims against.
-/

/-! ## A207391.P1754715704034392072

`A207938(n+1)-A016389(A119502(n))`
-/

namespace A207391.P1754715704034392072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207938 (n + 1) - A016389 (A119502 n).toNat

end

end A207391.P1754715704034392072

/-! ## A207391.P13561142362640576208

`A207938(n+1)-A016389(A152656(n))`
-/

namespace A207391.P13561142362640576208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207938 (n + 1) - A016389 (A152656 n).toNat

end

end A207391.P13561142362640576208

/-! ## A207391.P14334204503204610926

`A207938(n+1)-A070204(A126331(n))`
-/

namespace A207391.P14334204503204610926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207938 (n + 1) - A070204 (A126331 n).toNat

end

end A207391.P14334204503204610926

/-! ## A207391.P10124205305049746231

`A207938(n+1)-A359472(A060281(n+1))`
-/

namespace A207391.P10124205305049746231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207938 (n + 1) - A359472 (A060281 (n + 1)).toNat

end

end A207391.P10124205305049746231

/-! ## A207391.P10747714556199842965

`A207938(n+1)-A014083(n)%A095107(n+1)`
-/

namespace A207391.P10747714556199842965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207938 (n + 1) - Int.tmod (A014083 n) (A095107 (n + 1))

end

end A207391.P10747714556199842965

/-!
# A207392: Number of 3Xn 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207392, there is no canonical definition to state claims against.
-/

/-! ## A207392.P11654549199057983671

`A207391(∑[n+2]+4)`
-/

namespace A207392.P11654549199057983671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207391 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A207392.P11654549199057983671

/-! ## A207392.P15452922719306945119

`A207519(A167614(n+1))`
-/

namespace A207392.P15452922719306945119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207519 (A167614 (n + 1)).toNat

end

end A207392.P15452922719306945119

/-!
# A207394: Number of 5Xn 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207394, there is no canonical definition to state claims against.
-/

/-! ## A207394.P7522485450667758249

`A207391(A167499(n+3))`
-/

namespace A207394.P7522485450667758249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207391 (A167499 (n + 3)).toNat

end

end A207394.P7522485450667758249

/-!
# A207395: Number of 6Xn 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207395, there is no canonical definition to state claims against.
-/

/-! ## A207395.P12617683456067698721

`A207391(A167499(n+4)+1)`
-/

namespace A207395.P12617683456067698721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207391 (A167499 (n + 4) + 1).toNat

end

end A207395.P12617683456067698721

/-!
# A207396: Number of 7Xn 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207396, there is no canonical definition to state claims against.
-/

/-! ## A207396.P10777008906630851388

`A207391(A167487(n+5))`
-/

namespace A207396.P10777008906630851388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207391 (A167487 (n + 5)).toNat

end

end A207396.P10777008906630851388

/-!
# A207397: G.f.: Sum_{n>=0} Product_{k=1..n} (q^k - 1) where q = (1+x)/(1+x^2).

The programs for A207397, there is no canonical definition to state claims against.
-/

/-! ## A207397.P8113106696320901682

`A055253(A218677(n)+A091703(n))`
-/

namespace A207397.P8113106696320901682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055253 (A218677 n + A091703 n).toNat

end

end A207397.P8113106696320901682

/-! ## A207397.P10130481927248411982

`A285899(A000111(n))+A166298(n)`
-/

namespace A207397.P10130481927248411982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285899 (A000111 n).toNat + A166298 n

end

end A207397.P10130481927248411982

/-! ## A207397.P4606097809198845548

`A008616(A322380(n)+A191365(n))`
-/

namespace A207397.P4606097809198845548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008616 (A322380 n + A191365 n).toNat

end

end A207397.P4606097809198845548

/-!
# A207398: Number of n X n 0..1 arrays avoiding 0 0 1 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207398, there is no canonical definition to state claims against.
-/

/-! ## A207398.P11470662162286502239

`A207403(1+∑[4*n])`
-/

namespace A207398.P11470662162286502239
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207403 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A207398.P11470662162286502239

/-!
# A207399: Number of n X 4 0..1 arrays avoiding 0 0 1 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207399, the canonical program `A207399.P4412924810248399750` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207399 has offset 1).

The definition of A207399 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207399.P4412924810248399750

`ogf((9+36x-26x^2+4x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207399

/-- `ogf((9+36x-26x^2+4x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P4412924810248399750.Spec : Prop :=
  ∀ n, P4412924810248399750.a n = A207399 (n + 1)

theorem P4412924810248399750.correct : P4412924810248399750.Spec := by
  intro n
  simp only [A207399, Nat.add_sub_cancel]

end A207399

/-! ## A207399.P9464341139234365875

`(n+1)^4+6*(n+1)^3+7*(n+1)²-6*(n+1)+1`
-/

namespace A207399.P9464341139234365875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 4 + 6 * (n + 1) ^ 3 + 7 * (n + 1) ^ 2 : ℤ) - (6 * (n + 1) : ℤ) + 1

end

end A207399.P9464341139234365875

namespace A207399

/-- `(n+1)^4+6*(n+1)^3+7*(n+1)²-6*(n+1)+1` -/
def P9464341139234365875.Spec : Prop :=
  ∀ n, P9464341139234365875.a n = A207399 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9464341139234365875.correct : P9464341139234365875.Spec := by
  sequence_tactic Tactics.generating_function [A207399] [A207399.P9464341139234365875.a, A207399.P4412924810248399750.a] [] {numerator := [9, 36, -26, 4, 1], denominator := [1, -5, 10, -10, 5, -1], expansion := "canonical", features := []}

end A207399

/-! ## A207399.P5043176824389124441

`record[(3-(n²+n))²]`
-/

namespace A207399.P5043176824389124441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - (n ^ 2 + n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207399.P5043176824389124441

namespace A207399

/-- `record[(3-(n²+n))²]` -/
def P5043176824389124441.Spec : Prop :=
  ∀ n, P5043176824389124441.a n = A207399 (n + 1)

end A207399

/-! ## A207399.P8171274820893473283

`8*C(∑[n+2], 2)+1`
-/

namespace A207399.P8171274820893473283
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 + 1

end

end A207399.P8171274820893473283

namespace A207399

/-- `8*C(∑[n+2], 2)+1` -/
def P8171274820893473283.Spec : Prop :=
  ∀ n, (P8171274820893473283.a n : ℤ) = A207399 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8171274820893473283.correct : P8171274820893473283.Spec := by
  sequence_tactic Tactics.generating_function [A207399] [A207399.P8171274820893473283.f1, A207399.P8171274820893473283.a, A207399.P4412924810248399750.a] [] {numerator := [9, 36, -26, 4, 1], denominator := [1, -5, 10, -10, 5, -1], expansion := "canonical", features := ["choose", "sum"]}

end A207399

/-! ## A207399.P15476107229214268465

`∑[a(n-1)+2]²` with `a(0)=3, a(1)=6`
-/

namespace A207399.P15476107229214268465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 6] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A207399.P15476107229214268465

namespace A207399

/-- `∑[a(n-1)+2]²` -/
def P15476107229214268465.Spec : Prop :=
  ∀ n, (P15476107229214268465.a n : ℤ) = A207399 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15476107229214268465.correct : P15476107229214268465.Spec := by
  sequence_tactic Tactics.keepers_merged [A207399] [A207399.P15476107229214268465.f1, A207399.P15476107229214268465.a, A207399.P4412924810248399750.a] []

end A207399

/-! ## A207399.P1331905798710352864

`record[(n-5)*n+3]^2`
-/

namespace A207399.P1331905798710352864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 5) * (n : ℤ) + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2

end

end A207399.P1331905798710352864

namespace A207399

/-- `record[(n-5)*n+3]^2` -/
def P1331905798710352864.Spec : Prop :=
  ∀ n, P1331905798710352864.a n = A207399 (n + 1)

end A207399

/-! ## A207399.P2772220143987655460

`(3-lcm(n+2, n+3))^2`
-/

namespace A207399.P2772220143987655460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - (Nat.lcm (n + 2) (n + 3) : ℤ)) ^ 2

end

end A207399.P2772220143987655460

namespace A207399

/-- `(3-lcm(n+2, n+3))^2` -/
def P2772220143987655460.Spec : Prop :=
  ∀ n, P2772220143987655460.a n = A207399 (n + 1)

end A207399

/-! ## A207399.P16162968010181086873

`∑[record[xor(1, n+1)+3]]^2`
-/

namespace A207399.P16162968010181086873
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n + 1) + 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A207399.P16162968010181086873

namespace A207399

/-- `∑[record[xor(1, n+1)+3]]^2` -/
def P16162968010181086873.Spec : Prop :=
  ∀ n, (P16162968010181086873.a n : ℤ) = A207399 (n + 1)

end A207399

/-! ## A207399.P1106937910607595923

`or(1, ((n+2)²-1+n)²)`
-/

namespace A207399.P1106937910607595923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((((n + 2) ^ 2 : ℤ) - 1 + (n : ℤ)) ^ 2)

end

end A207399.P1106937910607595923

namespace A207399

/-- `or(1, ((n+2)²-1+n)²)` -/
def P1106937910607595923.Spec : Prop :=
  ∀ n, P1106937910607595923.a n = A207399 (n + 1)

end A207399

/-! ## A207399.P8620347354370527802

`(∑[a(n-1)-2]-n)²` with `a(0)=-3`
-/

namespace A207399.P8620347354370527802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-3] fun n f1 =>
  f1 (n - 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)) ^ 2

end

end A207399.P8620347354370527802

namespace A207399

/-- `(∑[a(n-1)-2]-n)²` -/
def P8620347354370527802.Spec : Prop :=
  ∀ n, P8620347354370527802.a n = A207399 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8620347354370527802.correct : P8620347354370527802.Spec := by
  sequence_tactic Tactics.keepers_merged [A207399] [A207399.P8620347354370527802.f1, A207399.P8620347354370527802.a, A207399.P4412924810248399750.a] []

end A207399

/-! ## A207399.P3141731437736511735

`and(-3, ((n+2)²+n-1)²)`
-/

namespace A207399.P3141731437736511735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-3) ((((n + 2) ^ 2 : ℤ) + ((n : ℤ) - 1)) ^ 2)

end

end A207399.P3141731437736511735

namespace A207399

/-- `and(-3, ((n+2)²+n-1)²)` -/
def P3141731437736511735.Spec : Prop :=
  ∀ n, P3141731437736511735.a n = A207399 (n + 1)

end A207399

/-! ## A207399.P7348989994916746528

`∑[ogf((6-2x^2)/(1-2x+x^2))]²/4`
-/

namespace A207399.P7348989994916746528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 0, -2] [1, -2, 1] n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℤ) : ℚ) / 4

end

end A207399.P7348989994916746528

namespace A207399

/-- `∑[ogf((6-2x^2)/(1-2x+x^2))]²/4` -/
def P7348989994916746528.Spec : Prop :=
  ∀ n, P7348989994916746528.a n = (A207399 (n + 1) : ℚ)

end A207399

/-! ## A207399.P8459674056089510914

`lcm(2, ((n+2)²+n-1)²)/2`
-/

namespace A207399.P8459674056089510914
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 ((((n + 2) ^ 2 : ℤ) + ((n : ℤ) - 1)) ^ 2) : ℚ) / 2

end

end A207399.P8459674056089510914

namespace A207399

/-- `lcm(2, ((n+2)²+n-1)²)/2` -/
def P8459674056089510914.Spec : Prop :=
  ∀ n, P8459674056089510914.a n = (A207399 (n + 1) : ℚ)

end A207399

/-! ## A207399.P16140056036247550459

`C(2, n+3)+((n+2)²+n-1)²`
-/

namespace A207399.P16140056036247550459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 (n + 3) : ℤ) + (((n + 2) ^ 2 : ℤ) + ((n : ℤ) - 1)) ^ 2

end

end A207399.P16140056036247550459

namespace A207399

/-- `C(2, n+3)+((n+2)²+n-1)²` -/
def P16140056036247550459.Spec : Prop :=
  ∀ n, P16140056036247550459.a n = A207399 (n + 1)

end A207399

/-! ## A207399.P6855465370978461091

`((n+2)²+n-1)²/gcd(n, n+1)`
-/

namespace A207399.P6855465370978461091
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((((n + 2) ^ 2 : ℤ) + ((n : ℤ) - 1)) ^ 2 : ℚ) / (Nat.gcd n (n + 1) : ℚ)

end

end A207399.P6855465370978461091

namespace A207399

/-- `((n+2)²+n-1)²/gcd(n, n+1)` -/
def P6855465370978461091.Spec : Prop :=
  ∀ n, P6855465370978461091.a n = (A207399 (n + 1) : ℚ)

end A207399

/-! ## A207399.P12928553900587968135

`(Δ[a(n-1)+(n+1)²]+n-1)²` with `a(0)=0`
-/

namespace A207399.P12928553900587968135
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) + (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + ((n : ℤ) - 1)) ^ 2

end

end A207399.P12928553900587968135

namespace A207399

/-- `(Δ[a(n-1)+(n+1)²]+n-1)²` -/
def P12928553900587968135.Spec : Prop :=
  ∀ n, P12928553900587968135.a n = A207399 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12928553900587968135.correct : P12928553900587968135.Spec := by
  sequence_tactic Tactics.keepers_merged [A207399] [A207399.P12928553900587968135.f1, A207399.P12928553900587968135.a, A207399.P4412924810248399750.a] []

end A207399

/-! ## A207399.P16881235098809535271

`(A082111(n)+2)²`
-/

namespace A207399.P16881235098809535271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A082111 n + 2) ^ 2

end

end A207399.P16881235098809535271

namespace A207399

/-- `(A082111(n)+2)²` -/
def P16881235098809535271.Spec : Prop :=
  ∀ n, P16881235098809535271.a n = A207399 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16881235098809535271.correct : P16881235098809535271.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A207399] [A207399.P16881235098809535271.a, A207399.P4412924810248399750.a] [A082111, A082111.P6693655869700550753.a]

end A207399

/-! ## A207399.P4816104873895385252

`(A028557(n)+3)²`
-/

namespace A207399.P4816104873895385252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A028557 n + 3) ^ 2

end

end A207399.P4816104873895385252

namespace A207399

/-- `(A028557(n)+3)²` -/
def P4816104873895385252.Spec : Prop :=
  ∀ n, P4816104873895385252.a n = A207399 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4816104873895385252.correct : P4816104873895385252.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A207399] [A207399.P4816104873895385252.a, A207399.P4412924810248399750.a] [A028557, A028557.P14629390258788046737.a]

end A207399

/-! ## A207399.P17062022758411083249

`(A028878(n)-n)²`
-/

namespace A207399.P17062022758411083249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A028878 n - (n : ℤ)) ^ 2

end

end A207399.P17062022758411083249

namespace A207399

/-- `(A028878(n)-n)²` -/
def P17062022758411083249.Spec : Prop :=
  ∀ n, P17062022758411083249.a n = A207399 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17062022758411083249.correct : P17062022758411083249.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A207399] [A207399.P17062022758411083249.a, A207399.P4412924810248399750.a] [A028878, A028878.P2945989185203519759.a]

end A207399

/-! ## A207399.P18295895988441312521

`∑[A103517(n)+2]²`
-/

namespace A207399.P18295895988441312521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A207399.P18295895988441312521

namespace A207399

/-- `∑[A103517(n)+2]²` -/
def P18295895988441312521.Spec : Prop :=
  ∀ n, P18295895988441312521.a n = A207399 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18295895988441312521.correct : P18295895988441312521.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A207399] [A207399.P18295895988441312521.f1, A207399.P18295895988441312521.a, A207399.P4412924810248399750.a] [A103517, A103517.P5904106709824261984.a]

end A207399

