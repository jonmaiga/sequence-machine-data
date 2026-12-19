import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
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
import Seq.B000.C022
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B007.C001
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
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A289700: Numbers k such that k!6 - 36 is prime, where k!6 is the sextuple factorial number (A085158).

The programs for A289700, there is no canonical definition to state claims against.
-/

/-! ## A289700.P784829913977352820

`A084654(n+1)+∑[A084658(2*n+5)]`
-/

namespace A289700.P784829913977352820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084658 (2 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084654 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A289700.P784829913977352820

/-! ## A289700.P8358457564984963016

`or(A014311(3*n+2), A205675(A083065(n)))`
-/

namespace A289700.P8358457564984963016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A014311 (3 * n + 2)) (A205675 (A083065 n).toNat)

end

end A289700.P8358457564984963016

/-!
# A289705: Number of 4-cycles in the n-triangular honeycomb queen graph.

The programs for A289705, the canonical program `A289705.P14765127513192569788` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289705 has offset 1).

The definition of A289705 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289705.P14765127513192569788

`ogf((15x^2+36x^3+6x^4-21x^5)/(1-4x+4x^2+4x^3-10x^4+4x^5+4x^6-4x^7+x^8))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289705

/-- `ogf((15x^2+36x^3+6x^4-21x^5)/(1-4x+4x^2+4x^3-10x^4+4x^5+4x^6-4x^7+x^8))` -/
def P14765127513192569788.Spec : Prop :=
  ∀ n, P14765127513192569788.a n = A289705 (n + 1)

theorem P14765127513192569788.correct : P14765127513192569788.Spec := by
  intro n
  simp only [A289705, Nat.add_sub_cancel]

end A289705

/-! ## A289705.P11460712362297676645

`A111859(A155450(n+1)+A060884(2*n))`
-/

namespace A289705.P11460712362297676645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111859 (A155450 (n + 1) + A060884 (2 * n)).toNat

end

end A289705.P11460712362297676645

namespace A289705

/-- `A111859(A155450(n+1)+A060884(2*n))` -/
def P11460712362297676645.Spec : Prop :=
  ∀ n, P11460712362297676645.a n = A289705 (n + 1)

end A289705

/-!
# A289706: Number of 5-cycles in the n-triangular honeycomb queen graph.

The programs for A289706, the canonical program `A289706.P13405064615962996426` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289706 has offset 1).

The definition of A289706 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289706.P13405064615962996426

`ogf((24x^2+228x^3+468x^4+192x^5-336x^6-288x^7)/(1-4x+3x^2+8x^3-14x^4+14x^6-8x^7-3x^8+4x^9-x^10))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289706

/-- `ogf((24x^2+228x^3+468x^4+192x^5-336x^6-288x^7)/(1-4x+3x^2+8x^3-14x^4+14x^6-8x^7-3x^8+4x^9-x^10))` -/
def P13405064615962996426.Spec : Prop :=
  ∀ n, P13405064615962996426.a n = A289706 (n + 1)

theorem P13405064615962996426.correct : P13405064615962996426.Spec := by
  intro n
  simp only [A289706, Nat.add_sub_cancel]

end A289706

/-!
# A289709: Number of independent vertex sets and vertex covers in the n-triangular honeycomb queen graph.

The programs for A289709, there is no canonical definition to state claims against.
-/

/-! ## A289709.P5849477278798267766

`6*A283117(n+1)-2*A326611(n+1)-3*2^ceil((n+1)/2)`
-/

namespace A289709.P5849477278798267766
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (6 * A283117 (n + 1) - 2 * A326611 (n + 1) : ℚ) - 3 * (2 : ℚ) ^ (⌈(n + 1 : ℚ) / 2⌉ : ℤ)

end

end A289709.P5849477278798267766

/-! ## A289709.P1146245442238928188

`A001223(A103882(n))+A000984(n)`
-/

namespace A289709.P1146245442238928188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (A103882 n).toNat + A000984 n

end

end A289709.P1146245442238928188

/-! ## A289709.P15531906710189851163

`A329559(n+1)+A002264(A181999(n+2))`
-/

namespace A289709.P15531906710189851163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329559 (n + 1) + A002264 (A181999 (n + 2)).toNat

end

end A289709.P15531906710189851163

/-!
# A289710: Triangle T(n,r) read by rows: order of the semigroup of orientation-preserving partial transformations of n elements with breath r.

The programs for A289710, there is no canonical definition to state claims against.
-/

/-! ## A289710.P15045505074929342950

`A007318(n)*A055572(A069270(n))`
-/

namespace A289710.P15045505074929342950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A055572 (A069270 n).toNat

end

end A289710.P15045505074929342950

/-!
# A289711: Triangle T(n,p) read by rows: the order of the semigroup of orientation-preserving partial transformations of n elements with height p.

The programs for A289711, there is no canonical definition to state claims against.
-/

/-! ## A289711.P644426070844722745

`A101818(n+1)-A319058(A289710(n))`
-/

namespace A289711.P644426070844722745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101818 (n + 1) - A319058 (A289710 n).toNat

end

end A289711.P644426070844722745

/-! ## A289711.P3436599046317060520

`A008277(n+1)*A018253(A081572(n))`
-/

namespace A289711.P3436599046317060520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008277 (n + 1) * A018253 (A081572 n).toNat

end

end A289711.P3436599046317060520

/-! ## A289711.P1421455025667643859

`A101818(n+1)/A178340(A035041(n))`
-/

namespace A289711.P1421455025667643859
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A101818 (n + 1) : ℚ) / (A178340 (A035041 n).toNat : ℚ)

end

end A289711.P1421455025667643859

/-!
# A289713: The order of the semigroup of orientation-preserving partial transformations on n elements.

The programs for A289713, there is no canonical definition to state claims against.
-/

/-! ## A289713.P17368190323289285167

`A034887(ceil(cosh(2*n)))`
-/

namespace A289713.P17368190323289285167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034887 ⌈Real.cosh (2 * n : ℝ)⌉.toNat

end

end A289713.P17368190323289285167

/-!
# A289715: The order of the semigroup of orientation-preserving full transformations on n elements.

The programs for A289715, the canonical program `A289715.P5247963101703617559` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289715 has offset 1).

The definition of A289715 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289715.P5247963101703617559

`A002457(n)-A002378(n)`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A289715

/-- `A002457(n)-A002378(n)` -/
def P5247963101703617559.Spec : Prop :=
  ∀ n, P5247963101703617559.a n = A289715 (n + 1)

theorem P5247963101703617559.correct : P5247963101703617559.Spec := by
  intro n
  simp only [A289715, Nat.add_sub_cancel]

end A289715

/-! ## A289715.P7190170431241834755

`(n+1)/2*C(2*(n+1), n+1)-(n+1)*n`
-/

namespace A289715.P7190170431241834755
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 * (Nat.choose (2 * (n + 1)) (n + 1) : ℚ) - ((n + 1) * n : ℚ)

end

end A289715.P7190170431241834755

namespace A289715

/-- `(n+1)/2*C(2*(n+1), n+1)-(n+1)*n` -/
def P7190170431241834755.Spec : Prop :=
  ∀ n, P7190170431241834755.a n = (A289715 (n + 1) : ℚ)

end A289715

/-! ## A289715.P2549007382265863541

`A002457(n)-∑[2*n]`
-/

namespace A289715.P2549007382265863541
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002457 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A289715.P2549007382265863541

namespace A289715

/-- `A002457(n)-∑[2*n]` -/
def P2549007382265863541.Spec : Prop :=
  ∀ n, P2549007382265863541.a n = A289715 (n + 1)

end A289715

/-! ## A289715.P10585671801531688523

`(1+n)*(A001700(n)-n)`
-/

namespace A289715.P10585671801531688523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * (A001700 n - (n : ℤ))

end

end A289715.P10585671801531688523

namespace A289715

/-- `(1+n)*(A001700(n)-n)` -/
def P10585671801531688523.Spec : Prop :=
  ∀ n, P10585671801531688523.a n = A289715 (n + 1)

end A289715

/-! ## A289715.P4070046301225765607

`(n+1)*(Δ[A024718(n)]-n)`
-/

namespace A289715.P4070046301225765607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024718 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f1 (n + 1) - f1 n - (n : ℤ))

end

end A289715.P4070046301225765607

namespace A289715

/-- `(n+1)*(Δ[A024718(n)]-n)` -/
def P4070046301225765607.Spec : Prop :=
  ∀ n, P4070046301225765607.a n = A289715 (n + 1)

end A289715

/-! ## A289715.P8353189388746040554

`A100071(Δ[n²])-∑[2*n]`
-/

namespace A289715.P8353189388746040554
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100071 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A289715.P8353189388746040554

namespace A289715

/-- `A100071(Δ[n²])-∑[2*n]` -/
def P8353189388746040554.Spec : Prop :=
  ∀ n, P8353189388746040554.a n = A289715 (n + 1)

end A289715

/-! ## A289715.P4836669561907652890

`(n+1)*(A010763(n)+1-n)`
-/

namespace A289715.P4836669561907652890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A010763 n + (1 - (n : ℤ)))

end

end A289715.P4836669561907652890

namespace A289715

/-- `(n+1)*(A010763(n)+1-n)` -/
def P4836669561907652890.Spec : Prop :=
  ∀ n, P4836669561907652890.a n = A289715 (n + 1)

end A289715

/-! ## A289715.P18104154247365213806

`(n+1)*(A088218(n+1)-n)`
-/

namespace A289715.P18104154247365213806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A088218 (n + 1) - (n : ℤ))

end

end A289715.P18104154247365213806

namespace A289715

/-- `(n+1)*(A088218(n+1)-n)` -/
def P18104154247365213806.Spec : Prop :=
  ∀ n, P18104154247365213806.a n = A289715 (n + 1)

end A289715

/-! ## A289715.P10885280967537758283

`A056040(2*n+1)-∑[2*n]`
-/

namespace A289715.P10885280967537758283
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056040 (2 * n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A289715.P10885280967537758283

namespace A289715

/-- `A056040(2*n+1)-∑[2*n]` -/
def P10885280967537758283.Spec : Prop :=
  ∀ n, P10885280967537758283.a n = A289715 (n + 1)

end A289715

/-! ## A289715.P1667307583501646454

`A274707(2*(n+1))-(n²+n)`
-/

namespace A289715.P1667307583501646454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274707 (2 * (n + 1)) - (n ^ 2 + n : ℤ)

end

end A289715.P1667307583501646454

namespace A289715

/-- `A274707(2*(n+1))-(n²+n)` -/
def P1667307583501646454.Spec : Prop :=
  ∀ n, P1667307583501646454.a n = A289715 (n + 1)

end A289715

/-! ## A289715.P8538806537199843386

`(n+1)*(∑[A097613(n+1)]-n)`
-/

namespace A289715.P8538806537199843386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097613 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ))

end

end A289715.P8538806537199843386

namespace A289715

/-- `(n+1)*(∑[A097613(n+1)]-n)` -/
def P8538806537199843386.Spec : Prop :=
  ∀ n, P8538806537199843386.a n = A289715 (n + 1)

end A289715

/-! ## A289715.P5720702035888922897

`(n+1)*(A260878(n+1)-(n+1))`
-/

namespace A289715.P5720702035888922897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A260878 (n + 1) - (n + 1 : ℤ))

end

end A289715.P5720702035888922897

namespace A289715

/-- `(n+1)*(A260878(n+1)-(n+1))` -/
def P5720702035888922897.Spec : Prop :=
  ∀ n, P5720702035888922897.a n = A289715 (n + 1)

end A289715

/-! ## A289715.P10654274933640719155

`(A001405(2*n+1)-n)*(n+1)`
-/

namespace A289715.P10654274933640719155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001405 (2 * n + 1) - (n : ℤ)) * (n + 1 : ℤ)

end

end A289715.P10654274933640719155

namespace A289715

/-- `(A001405(2*n+1)-n)*(n+1)` -/
def P10654274933640719155.Spec : Prop :=
  ∀ n, P10654274933640719155.a n = A289715 (n + 1)

end A289715

/-! ## A289715.P3488072243993302928

`(A037952(2*n+1)-n)*(n+1)`
-/

namespace A289715.P3488072243993302928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A037952 (2 * n + 1) - (n : ℤ)) * (n + 1 : ℤ)

end

end A289715.P3488072243993302928

namespace A289715

/-- `(A037952(2*n+1)-n)*(n+1)` -/
def P3488072243993302928.Spec : Prop :=
  ∀ n, P3488072243993302928.a n = A289715 (n + 1)

end A289715

/-! ## A289715.P2618808638946895862

`(n+1)*(A052473(n+3)-(n+2))`
-/

namespace A289715.P2618808638946895862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A052473 (n + 3) - (n + 2 : ℤ))

end

end A289715.P2618808638946895862

namespace A289715

/-- `(n+1)*(A052473(n+3)-(n+2))` -/
def P2618808638946895862.Spec : Prop :=
  ∀ n, P2618808638946895862.a n = A289715 (n + 1)

end A289715

/-! ## A289715.P3009129018851904929

`(A057977(2*n+1)-n)*(n+1)`
-/

namespace A289715.P3009129018851904929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A057977 (2 * n + 1) - (n : ℤ)) * (n + 1 : ℤ)

end

end A289715.P3009129018851904929

namespace A289715

/-- `(A057977(2*n+1)-n)*(n+1)` -/
def P3009129018851904929.Spec : Prop :=
  ∀ n, P3009129018851904929.a n = A289715 (n + 1)

end A289715

/-! ## A289715.P13931313969087108805

`(A063549(2*n+1)-n)*(n+1)`
-/

namespace A289715.P13931313969087108805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A063549 (2 * n + 1) - (n : ℤ)) * (n + 1 : ℤ)

end

end A289715.P13931313969087108805

namespace A289715

/-- `(A063549(2*n+1)-n)*(n+1)` -/
def P13931313969087108805.Spec : Prop :=
  ∀ n, P13931313969087108805.a n = A289715 (n + 1)

end A289715

/-! ## A289715.P9373518117592563109

`(A138364(2*n+1)-n)*(n+1)`
-/

namespace A289715.P9373518117592563109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A138364 (2 * n + 1) - (n : ℤ)) * (n + 1 : ℤ)

end

end A289715.P9373518117592563109

namespace A289715

/-- `(A138364(2*n+1)-n)*(n+1)` -/
def P9373518117592563109.Spec : Prop :=
  ∀ n, P9373518117592563109.a n = A289715 (n + 1)

end A289715

/-! ## A289715.P12385012097992139395

`(n+1)*(A100320(n+1)/4-n)`
-/

namespace A289715.P12385012097992139395
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((A100320 (n + 1) : ℚ) / 4 - (n : ℚ))

end

end A289715.P12385012097992139395

namespace A289715

/-- `(n+1)*(A100320(n+1)/4-n)` -/
def P12385012097992139395.Spec : Prop :=
  ∀ n, P12385012097992139395.a n = (A289715 (n + 1) : ℚ)

end A289715

/-! ## A289715.P15593278105373246827

`(n+1)*(Δ[n²]*A000108(n)-n)`
-/

namespace A289715.P15593278105373246827
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * A000108 n - (n : ℤ))

end

end A289715.P15593278105373246827

namespace A289715

/-- `(n+1)*(Δ[n²]*A000108(n)-n)` -/
def P15593278105373246827.Spec : Prop :=
  ∀ n, P15593278105373246827.a n = A289715 (n + 1)

end A289715

/-!
# A289717: The order of the semigroup of orientation-preserving or reserving partial transformations of n elements.

The programs for A289717, there is no canonical definition to state claims against.
-/

/-! ## A289717.P7441558903453172208

`A026502(3*a(n-1))-1` with `a(0)=1`
-/

namespace A289717.P7441558903453172208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A026502 (3 * a (n - 1)).toNat - 1

end

end A289717.P7441558903453172208

/-!
# A289718: The order of the semigroup of orientation-preserving or reserving full transformations of n elements.

The programs for A289718, the canonical program `A289718.P14152002450367989878` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289718 has offset 1).

The definition of A289718 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289718.P14152002450367989878

`A005430(n+1)-(n+1)*A006004(n+1)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A289718

/-- `A005430(n+1)-(n+1)*A006004(n+1)` -/
def P14152002450367989878.Spec : Prop :=
  ∀ n, P14152002450367989878.a n = A289718 (n + 1)

theorem P14152002450367989878.correct : P14152002450367989878.Spec := by
  intro n
  simp only [A289718, Nat.add_sub_cancel]

end A289718

/-! ## A289718.P8589696985255983473

`(n+1)*C(2*(n+1), n+1)-(n+1)²*((n+1)²-2*(n+1)+5)/2+n+1`
-/

namespace A289718.P8589696985255983473
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * Nat.choose (2 * (n + 1)) (n + 1) : ℚ) - (((n + 1) ^ 2 : ℤ) * (((n + 1) ^ 2 : ℤ) - (2 * (n + 1) : ℤ) + 5) : ℚ) / 2 + (n + 1 : ℚ)

end

end A289718.P8589696985255983473

namespace A289718

/-- `(n+1)*C(2*(n+1), n+1)-(n+1)²*((n+1)²-2*(n+1)+5)/2+n+1` -/
def P8589696985255983473.Spec : Prop :=
  ∀ n, P8589696985255983473.a n = (A289718 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8589696985255983473.correct : P8589696985255983473.Spec := by
  intro n
  simp only [A289718, Nat.add_sub_cancel, A289718.P8589696985255983473.a, A289718.P14152002450367989878.a, A005430, A005430.P3213108425417519818.a, A006004, A006004.P1095636762425067350.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A289718

/-! ## A289718.P2281961077843322488

`∑[Δ[A289720(n)]-2*n]`
-/

namespace A289718.P2281961077843322488
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289720 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A289718.P2281961077843322488

namespace A289718

/-- `∑[Δ[A289720(n)]-2*n]` -/
def P2281961077843322488.Spec : Prop :=
  ∀ n, P2281961077843322488.a n = A289718 (n + 1)

end A289718

/-! ## A289718.P2821240119543918575

`A289720(n+1)-∑[A004277(n)]`
-/

namespace A289718.P2821240119543918575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289720 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A289718.P2821240119543918575

namespace A289718

/-- `A289720(n+1)-∑[A004277(n)]` -/
def P2821240119543918575.Spec : Prop :=
  ∀ n, P2821240119543918575.a n = A289718 (n + 1)

end A289718

/-! ## A289718.P957137920976523417

`A289720(n+1)-A002061(n+1)`
-/

namespace A289718.P957137920976523417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289720 (n + 1) - A002061 (n + 1)

end

end A289718.P957137920976523417

namespace A289718

/-- `A289720(n+1)-A002061(n+1)` -/
def P957137920976523417.Spec : Prop :=
  ∀ n, P957137920976523417.a n = A289718 (n + 1)

end A289718

/-!
# A289719: a(n) = (n/2)*binomial(2*n, n) + 1.

The programs for A289719, the canonical program `A289719.P778349536821734412` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289719 has offset 0).

The definition of A289719 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289719.P778349536821734412

`1+n/2*C(2*n, n)`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289719

/-- `1+n/2*C(2*n, n)` -/
def P778349536821734412.Spec : Prop :=
  ∀ n, P778349536821734412.a n = (A289719 n : ℚ)

end A289719

/-! ## A289719.P390100052557574892

`n/2*C(2*n, n)+1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A289719.P390100052557574892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (Nat.choose (2 * n) n : ℚ) + 1

end

end A289719.P390100052557574892

namespace A289719

/-- `n/2*C(2*n, n)+1` -/
def P390100052557574892.Spec : Prop :=
  ∀ n, P390100052557574892.a n = (A289719 n : ℚ)

end A289719

/-! ## A289719.P844490297662242461

`∑{#}[n, #*C(n, #)²]+1`
-/

namespace A289719.P844490297662242461
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), k * Nat.choose n k ^ 2 + 1

end

end A289719.P844490297662242461

namespace A289719

/-- `∑{#}[n, #*C(n, #)²]+1` -/
def P844490297662242461.Spec : Prop :=
  ∀ n, (P844490297662242461.a n : ℤ) = A289719 n

end A289719

/-! ## A289719.P3476304003784106437

`n*record[a(n-1)/(floor(n/2)/n-1)]+1` with `a(0)=-1`
-/

namespace A289719.P3476304003784106437
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [-1] fun n f1 =>
  f1 (n - 1) / ((⌊(n : ℚ) / 2⌋ : ℚ) / (n : ℚ) - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1

end

end A289719.P3476304003784106437

namespace A289719

/-- `n*record[a(n-1)/(floor(n/2)/n-1)]+1` -/
def P3476304003784106437.Spec : Prop :=
  ∀ n, P3476304003784106437.a n = (A289719 n : ℚ)

end A289719

/-! ## A289719.P9739922575524905837

`1+n*A088218(n)`
-/

namespace A289719.P9739922575524905837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + (n : ℤ) * A088218 n

end

end A289719.P9739922575524905837

namespace A289719

/-- `1+n*A088218(n)` -/
def P9739922575524905837.Spec : Prop :=
  ∀ n, P9739922575524905837.a n = A289719 n

end A289719

/-! ## A289719.P1369595819095415179

`record[A274707(n+1)+1]`
-/

namespace A289719.P1369595819095415179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274707 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A289719.P1369595819095415179

namespace A289719

/-- `record[A274707(n+1)+1]` -/
def P1369595819095415179.Spec : Prop :=
  ∀ n, P1369595819095415179.a n = A289719 n

end A289719

/-! ## A289719.P9239420379378763818

`abs(n*A110556(n))+1`
-/

namespace A289719.P9239420379378763818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) * A110556 n| + 1

end

end A289719.P9239420379378763818

namespace A289719

/-- `abs(n*A110556(n))+1` -/
def P9239420379378763818.Spec : Prop :=
  ∀ n, P9239420379378763818.a n = A289719 n

end A289719

/-! ## A289719.P12946902423334329787

`∑[n]*A000108(n)+1`
-/

namespace A289719.P12946902423334329787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A000108 n + 1

end

end A289719.P12946902423334329787

namespace A289719

/-- `∑[n]*A000108(n)+1` -/
def P12946902423334329787.Spec : Prop :=
  ∀ n, P12946902423334329787.a n = A289719 n

end A289719

/-! ## A289719.P11928536520254396433

`n*record[A138364(n)]+1`
-/

namespace A289719.P11928536520254396433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138364 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1

end

end A289719.P11928536520254396433

namespace A289719

/-- `n*record[A138364(n)]+1` -/
def P11928536520254396433.Spec : Prop :=
  ∀ n, P11928536520254396433.a n = A289719 n

end A289719

/-! ## A289719.P421464403719460433

`n*A210736(2*n)+1`
-/

namespace A289719.P421464403719460433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A210736 (2 * n) + 1

end

end A289719.P421464403719460433

namespace A289719

/-- `n*A210736(2*n)+1` -/
def P421464403719460433.Spec : Prop :=
  ∀ n, P421464403719460433.a n = A289719 n

end A289719

/-! ## A289719.P7755373194282098842

`n/2*A000984(n)+1`
-/

namespace A289719.P7755373194282098842
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A000984 n : ℚ) + 1

end

end A289719.P7755373194282098842

namespace A289719

/-- `n/2*A000984(n)+1` -/
def P7755373194282098842.Spec : Prop :=
  ∀ n, P7755373194282098842.a n = (A289719 n : ℚ)

end A289719

/-! ## A289719.P18269475327936592416

`n*A260878(n)-(n-1)`
-/

namespace A289719.P18269475327936592416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A260878 n - ((n : ℤ) - 1)

end

end A289719.P18269475327936592416

namespace A289719

/-- `n*A260878(n)-(n-1)` -/
def P18269475327936592416.Spec : Prop :=
  ∀ n, P18269475327936592416.a n = A289719 n

end A289719

/-! ## A289719.P8024964034491576758

`A100071(A004273(n))+1`
-/

namespace A289719.P8024964034491576758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100071 (A004273 n).toNat + 1

end

end A289719.P8024964034491576758

namespace A289719

/-- `A100071(A004273(n))+1` -/
def P8024964034491576758.Spec : Prop :=
  ∀ n, P8024964034491576758.a n = A289719 n

end A289719

/-! ## A289719.P9316433948085835198

`record[A056040(n)+A000035(n)]`
-/

namespace A289719.P9316433948085835198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056040 n + A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A289719.P9316433948085835198

namespace A289719

/-- `record[A056040(n)+A000035(n)]` -/
def P9316433948085835198.Spec : Prop :=
  ∀ n, P9316433948085835198.a n = A289719 n

end A289719

/-! ## A289719.P4849178328455204386

`record[A088705(n)+A056040(n)]`
-/

namespace A289719.P4849178328455204386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088705 n + A056040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A289719.P4849178328455204386

namespace A289719

/-- `record[A088705(n)+A056040(n)]` -/
def P4849178328455204386.Spec : Prop :=
  ∀ n, P4849178328455204386.a n = A289719 n

end A289719

/-! ## A289719.P2323458166279286807

`record[or(A040001(n), A056040(n))]`
-/

namespace A289719.P2323458166279286807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A040001 n) (A056040 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A289719.P2323458166279286807

namespace A289719

/-- `record[or(A040001(n), A056040(n))]` -/
def P2323458166279286807.Spec : Prop :=
  ∀ n, P2323458166279286807.a n = A289719 n

end A289719

/-! ## A289719.P4549308748853796983

`A100071(A014681(2*n))+1`
-/

namespace A289719.P4549308748853796983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100071 (A014681 (2 * n)).toNat + 1

end

end A289719.P4549308748853796983

namespace A289719

/-- `A100071(A014681(2*n))+1` -/
def P4549308748853796983.Spec : Prop :=
  ∀ n, P4549308748853796983.a n = A289719 n

end A289719

/-! ## A289719.P11365899556976081601

`A132820(n+1)-A010763(n)`
-/

namespace A289719.P11365899556976081601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132820 (n + 1) - A010763 n

end

end A289719.P11365899556976081601

namespace A289719

/-- `A132820(n+1)-A010763(n)` -/
def P11365899556976081601.Spec : Prop :=
  ∀ n, P11365899556976081601.a n = A289719 n

end A289719

/-! ## A289719.P2348490900501467177

`A000108(n)*A000217(n)+1`
-/

namespace A289719.P2348490900501467177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n * A000217 n + 1

end

end A289719.P2348490900501467177

namespace A289719

/-- `A000108(n)*A000217(n)+1` -/
def P2348490900501467177.Spec : Prop :=
  ∀ n, P2348490900501467177.a n = A289719 n

end A289719

/-! ## A289719.P14062612626018432151

`A001790(n)*A335063(n)+1`
-/

namespace A289719.P14062612626018432151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001790 n * A335063 n + 1

end

end A289719.P14062612626018432151

namespace A289719

/-- `A001790(n)*A335063(n)+1` -/
def P14062612626018432151.Spec : Prop :=
  ∀ n, P14062612626018432151.a n = A289719 n

end A289719

/-!
# A289720: a(n) = 1 + n*binomial(2*n,n) - n^2*(n^2 - 2*n + 3)/2.

The programs for A289720, the canonical program `A289720.P13268582425627970939` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289720 has offset 0).

The definition of A289720 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289720.P13268582425627970939

`1+n*C(2*n, n)-n²*(n²-2*n+3)/2`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289720

/-- `1+n*C(2*n, n)-n²*(n²-2*n+3)/2` -/
def P13268582425627970939.Spec : Prop :=
  ∀ n, P13268582425627970939.a n = (A289720 n : ℚ)

end A289720

/-! ## A289720.P3862864586725017095

`A026478(A292713(n))+n`
-/

namespace A289720.P3862864586725017095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026478 (A292713 n).toNat + (n : ℤ)

end

end A289720.P3862864586725017095

namespace A289720

/-- `A026478(A292713(n))+n` -/
def P3862864586725017095.Spec : Prop :=
  ∀ n, P3862864586725017095.a n = A289720 n

end A289720

/-!
# A289721: Let a(0)=1. Then a(n) = sums of consecutive strings of positive integers of length 3*n, starting with the integer 2.

The programs for A289721, the canonical program `A289721.P8756889637263718007` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289721 has offset 0).

The definition of A289721 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289721.P1657530553229328427

`ogf((1+5x+15x^2+5x^3+x^4)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A289721.P1657530553229328427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, 15, 5, 1] [1, -4, 6, -4, 1] n

end

end A289721.P1657530553229328427

namespace A289721

/-- `ogf((1+5x+15x^2+5x^3+x^4)/(1-4x+6x^2-4x^3+x^4))` -/
def P1657530553229328427.Spec : Prop :=
  ∀ n, P1657530553229328427.a n = A289721 n

/-- Found by the tactic `generating_function`. -/
theorem P1657530553229328427.correct : P1657530553229328427.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A289721, Nat.add_sub_cancel, A289721.P1657530553229328427.a, A289721.P8756889637263718007.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A289721

/-! ## A289721.P8756889637263718007

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=9, a(2)=45, a(3)=135, a(4)=306`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289721

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P8756889637263718007.Spec : Prop :=
  ∀ n, P8756889637263718007.a n = A289721 n

theorem P8756889637263718007.correct : P8756889637263718007.Spec := by
  intro n
  simp only [A289721]

end A289721

/-! ## A289721.P12002889008458850703

`9*(n^3+n)/2+1-ceil(n/(n+1))`
-/

namespace A289721.P12002889008458850703
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  9 * ((n ^ 3 + n : ℚ) / 2) + 1 - (⌈(n : ℚ) / (n + 1 : ℚ)⌉ : ℚ)

end

end A289721.P12002889008458850703

namespace A289721

/-- `9*(n^3+n)/2+1-ceil(n/(n+1))` -/
def P12002889008458850703.Spec : Prop :=
  ∀ n, P12002889008458850703.a n = (A289721 n : ℚ)

end A289721

/-! ## A289721.P9849168128959863669

`Δ[C(A139482(n+1), 2)]`
-/

namespace A289721.P9849168128959863669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A139482 (n + 1)).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A289721.P9849168128959863669

namespace A289721

/-- `Δ[C(A139482(n+1), 2)]` -/
def P9849168128959863669.Spec : Prop :=
  ∀ n, P9849168128959863669.a n = A289721 n

end A289721

/-! ## A289721.P17408261975106807987

`Δ[C(n²+A089071(n+1)-n, 2)]`
-/

namespace A289721.P17408261975106807987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((n ^ 2 : ℤ) + (A089071 (n + 1) - (n : ℤ))).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A289721.P17408261975106807987

namespace A289721

/-- `Δ[C(n²+A089071(n+1)-n, 2)]` -/
def P17408261975106807987.Spec : Prop :=
  ∀ n, P17408261975106807987.a n = A289721 n

end A289721

/-! ## A289721.P857864939292907484

`(A079908(A005843(n))+A079908(n))/2`
-/

namespace A289721.P857864939292907484
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A079908 (A005843 n).toNat + A079908 n : ℚ) / 2

end

end A289721.P857864939292907484

namespace A289721

/-- `(A079908(A005843(n))+A079908(n))/2` -/
def P857864939292907484.Spec : Prop :=
  ∀ n, P857864939292907484.a n = (A289721 n : ℚ)

end A289721

/-! ## A289721.P10699499453554762373

`record[A000125(n+1-A001057(n+1))+n]`
-/

namespace A289721.P10699499453554762373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000125 ((n + 1 : ℤ) - A001057 (n + 1)).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A289721.P10699499453554762373

namespace A289721

/-- `record[A000125(n+1-A001057(n+1))+n]` -/
def P10699499453554762373.Spec : Prop :=
  ∀ n, P10699499453554762373.a n = A289721 n

end A289721

/-! ## A289721.P16495924587964916697

`Δ[A000217(A005893(n)-A000217(n+1))]`
-/

namespace A289721.P16495924587964916697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A005893 n - A000217 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A289721.P16495924587964916697

namespace A289721

/-- `Δ[A000217(A005893(n)-A000217(n+1))]` -/
def P16495924587964916697.Spec : Prop :=
  ∀ n, P16495924587964916697.a n = A289721 n

end A289721

/-!
# A289723: Primes of the form 3^k - 20.

The programs for A289723, there is no canonical definition to state claims against.
-/

/-! ## A289723.P4634852587472293037

`3^A219041(n+1)-20`
-/

namespace A289723.P4634852587472293037
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A219041 (n + 1) : ℤ) - 20

end

end A289723.P4634852587472293037

/-! ## A289723.P4832264668695921535

`A000244(A219041(n+1))-20`
-/

namespace A289723.P4832264668695921535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 (A219041 (n + 1)).toNat - 20

end

end A289723.P4832264668695921535

/-!
# A289724: Primes of the form 3^k - 22.

The programs for A289724, there is no canonical definition to state claims against.
-/

/-! ## A289724.P15356076338951827331

`3^A219043(n+1)-22`
-/

namespace A289724.P15356076338951827331
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A219043 (n + 1) : ℤ) - 22

end

end A289724.P15356076338951827331

/-!
# A289725: Primes of the form 3^k - 26.

The programs for A289725, there is no canonical definition to state claims against.
-/

/-! ## A289725.P16718803578761646592

`3^A219045(n+1)-26`
-/

namespace A289725.P16718803578761646592
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A219045 (n + 1) : ℤ) - 26

end

end A289725.P16718803578761646592

/-!
# A289727: Primes of the form k!6-6, where k!6 is the sextuple factorial number (A085158).

The programs for A289727, there is no canonical definition to state claims against.
-/

/-! ## A289727.P418409242517205276

`A085158(A289685(n+1))-6`
-/

namespace A289727.P418409242517205276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (A289685 (n + 1)).toNat - 6

end

end A289727.P418409242517205276

/-!
# A289728: Primes of the form k!6-8, where k!6 is the sextuple factorial number (A085158).

The programs for A289728, there is no canonical definition to state claims against.
-/

/-! ## A289728.P5951520765910866404

`A085158(A289686(n+1))-8`
-/

namespace A289728.P5951520765910866404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (A289686 (n + 1)).toNat - 8

end

end A289728.P5951520765910866404

/-! ## A289728.P5371222307714846909

`p?[A085158(n)-8]`
-/

namespace A289728.P5371222307714846909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 n - 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A289728.P5371222307714846909

/-!
# A289729: Primes of the form k!6-9, where k!6 is the sextuple factorial number (A085158).

The programs for A289729, there is no canonical definition to state claims against.
-/

/-! ## A289729.P13543164949535523677

`A085158(A289687(n+1))-9`
-/

namespace A289729.P13543164949535523677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (A289687 (n + 1)).toNat - 9

end

end A289729.P13543164949535523677

/-!
# A289730: Primes of the form k!6-12, where k!6 is the sextuple factorial number (A085158).

The programs for A289730, there is no canonical definition to state claims against.
-/

/-! ## A289730.P1695402532658774881

`A085158(A289688(n+1))-12`
-/

namespace A289730.P1695402532658774881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (A289688 (n + 1)).toNat - 12

end

end A289730.P1695402532658774881

/-!
# A289732: Primes of the form k!6-18, where k!6 is the sextuple factorial number (A085158).

The programs for A289732, there is no canonical definition to state claims against.
-/

/-! ## A289732.P1195006372986566434

`A085158(A289696(n+1))-18`
-/

namespace A289732.P1195006372986566434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (A289696 (n + 1)).toNat - 18

end

end A289732.P1195006372986566434

/-!
# A289733: Primes of the form k!6-24, where k!6 is the sextuple factorial number (A085158).

The programs for A289733, there is no canonical definition to state claims against.
-/

/-! ## A289733.P5765575204065689257

`A085158(A289697(n+1))-24`
-/

namespace A289733.P5765575204065689257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (A289697 (n + 1)).toNat - 24

end

end A289733.P5765575204065689257

/-! ## A289733.P11808906631261590867

`p?[A085158(n)-24]`
-/

namespace A289733.P11808906631261590867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 n - 24

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A289733.P11808906631261590867

/-!
# A289734: Primes of the form k!6-27, where k!6 is the sextuple factorial number (A085158).

The programs for A289734, there is no canonical definition to state claims against.
-/

/-! ## A289734.P3970249855504759159

`A085158(A289698(n+1))-27`
-/

namespace A289734.P3970249855504759159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (A289698 (n + 1)).toNat - 27

end

end A289734.P3970249855504759159

/-!
# A289735: Primes of the form k!6-32, where k!6 is the sextuple factorial number (A085158).

The programs for A289735, there is no canonical definition to state claims against.
-/

/-! ## A289735.P2972165901848983198

`A085158(A289699(n+1))-32`
-/

namespace A289735.P2972165901848983198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (A289699 (n + 1)).toNat - 32

end

end A289735.P2972165901848983198

/-!
# A289737: Primes of the form k!6-48, where k!6 is the sextuple factorial number (A085158).

The programs for A289737, there is no canonical definition to state claims against.
-/

/-! ## A289737.P1592007127062242084

`A085158(A289701(n+1))-48`
-/

namespace A289737.P1592007127062242084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (A289701 (n + 1)).toNat - 48

end

end A289737.P1592007127062242084

/-!
# A289738: Numbers k whose sum of divisors equals the sum of divisors of 2*k-1.

The programs for A289738, there is no canonical definition to state claims against.
-/

/-! ## A289738.P17152794285004505328

`ceil(A232355(n+1)/2)`
-/

namespace A289738.P17152794285004505328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A232355 (n + 1) : ℚ) / 2⌉

end

end A289738.P17152794285004505328

/-! ## A289738.P5166719905970175961

`round(A232355(1+n)/2)`
-/

namespace A289738.P5166719905970175961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A232355 (1 + n) : ℚ) / 2)

end

end A289738.P5166719905970175961

/-! ## A289738.P2896333269154596831

`(A232355(2*n+1-n)+1)/2`
-/

namespace A289738.P2896333269154596831
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A232355 ((2 * n : ℤ) + (1 - (n : ℤ))).toNat + 1 : ℚ) / 2

end

end A289738.P2896333269154596831

/-! ## A289738.P12414421690239132978

`record[(A232355(A126759(n))+1)/2]`
-/

namespace A289738.P12414421690239132978
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A232355 (A126759 n).toNat + 1 : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A289738.P12414421690239132978

/-! ## A289738.P6955252852798263922

`record[(A232355(A331743(n))+1)/2]`
-/

namespace A289738.P6955252852798263922
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A232355 (A331743 n).toNat + 1 : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A289738.P6955252852798263922

/-!
# A289739: Expansion of solution to dy/dx = y + exp(y).

The programs for A289739, there is no canonical definition to state claims against.
-/

/-! ## A289739.P15794833039684017269

`∑[A266329(abs(n-1))]-1`
-/

namespace A289739.P15794833039684017269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266329 |(n : ℤ) - 1|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A289739.P15794833039684017269

/-! ## A289739.P9936211958013646585

`A266329(n-1)+a(n-1)` with `a(0)=0, a(1)=1`
-/

namespace A289739.P9936211958013646585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A266329 (n - 1) + a (n - 1)

end

end A289739.P9936211958013646585

/-! ## A289739.P16645825761711336503

`A034973(A088716(n)+2*n)`
-/

namespace A289739.P16645825761711336503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034973 (A088716 n + (2 * n : ℤ)).toNat

end

end A289739.P16645825761711336503

/-!
# A289740: Prime powers P for which the number of modulo P residues among sums of three sixth powers is less than P.

The programs for A289740, there is no canonical definition to state claims against.
-/

/-! ## A289740.P11712997324433358435

`A289631(n+2)^A115518(A239550(n))`
-/

namespace A289740.P11712997324433358435
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A289631 (n + 2) : ℚ) ^ (A115518 (A239550 n).toNat : ℤ)

end

end A289740.P11712997324433358435

/-! ## A289740.P4948329244365071939

`A289631(n+2)%A391977(A042937(n))`
-/

namespace A289740.P4948329244365071939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A289631 (n + 2)) (A391977 (A042937 n).toNat)

end

end A289740.P4948329244365071939

/-! ## A289740.P3891866733971206573

`A182665(A079379(n+1))*A289631(n+2)`
-/

namespace A289740.P3891866733971206573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182665 (A079379 (n + 1)).toNat * A289631 (n + 2)

end

end A289740.P3891866733971206573

/-!
# A289741: a(n) = Kronecker symbol (-20/n).

The programs for A289741, the canonical program `A289741.P10662754367866448877` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289741 has offset 0).

The definition of A289741 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289741.P10662754367866448877

`A080891(n)*A101455(n)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A289741

/-- `A080891(n)*A101455(n)` -/
def P10662754367866448877.Spec : Prop :=
  ∀ n, P10662754367866448877.a n = A289741 n

theorem P10662754367866448877.correct : P10662754367866448877.Spec := by
  intro n
  simp only [A289741]

end A289741

/-!
# A289744: Coefficients in expansion of q*E'_8 where E_8 is the Eisenstein Series (A008410).

The programs for A289744, the canonical program `A289744.P10289619435437853700` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289744 has offset 1).

The definition of A289744 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A013955, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A289744.P10289619435437853700

`480*(n+1)*A013955(n+1)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A289744

/-- `480*(n+1)*A013955(n+1)` -/
def P10289619435437853700.Spec : Prop :=
  ∀ n, P10289619435437853700.a n = A289744 (n + 1)

theorem P10289619435437853700.correct : P10289619435437853700.Spec := by
  intro n
  simp only [A289744, Nat.add_sub_cancel]

end A289744

/-! ## A289744.P5061057855589503523

`480*A282060(n+1)`
-/

namespace A289744.P5061057855589503523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  480 * A282060 (n + 1)

end

end A289744.P5061057855589503523

namespace A289744

/-- `480*A282060(n+1)` -/
def P5061057855589503523.Spec : Prop :=
  ∀ n, P5061057855589503523.a n = A289744 (n + 1)

end A289744

/-! ## A289744.P13276246862665396409

`(1+n)*A008410(1+n)`
-/

namespace A289744.P13276246862665396409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A008410 (1 + n)

end

end A289744.P13276246862665396409

namespace A289744

/-- `(1+n)*A008410(1+n)` -/
def P13276246862665396409.Spec : Prop :=
  ∀ n, P13276246862665396409.a n = A289744 (n + 1)

end A289744

/-! ## A289744.P4664384375057546098

`A008410(n+1)/(n+1)^(-1)`
-/

namespace A289744.P4664384375057546098
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008410 (n + 1) : ℚ) / (n + 1 : ℚ) ^ (-1 : ℤ)

end

end A289744.P4664384375057546098

namespace A289744

/-- `A008410(n+1)/(n+1)^(-1)` -/
def P4664384375057546098.Spec : Prop :=
  ∀ n, P4664384375057546098.a n = (A289744 (n + 1) : ℚ)

end A289744

/-! ## A289744.P3998478803532378485

`A008410(A008619(2*n))*A008619(2*n)`
-/

namespace A289744.P3998478803532378485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008410 (A008619 (2 * n)).toNat * A008619 (2 * n)

end

end A289744.P3998478803532378485

namespace A289744

/-- `A008410(A008619(2*n))*A008619(2*n)` -/
def P3998478803532378485.Spec : Prop :=
  ∀ n, P3998478803532378485.a n = A289744 (n + 1)

end A289744

/-! ## A289744.P9679760539384071288

`A008410(n-log2(1/2))*A158416(2*n)`
-/

namespace A289744.P9679760539384071288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008410 (SequenceMachineLib.roundAway ((n : ℝ) - Real.logb 2 ((1 : ℚ) / 2 : ℝ))).toNat * A158416 (2 * n)

end

end A289744.P9679760539384071288

namespace A289744

/-- `A008410(n-log2(1/2))*A158416(2*n)` -/
def P9679760539384071288.Spec : Prop :=
  ∀ n, P9679760539384071288.a n = A289744 (n + 1)

end A289744

/-! ## A289744.P101716285253951338

`A008410(A029579(2*n))*A029579(2*n)`
-/

namespace A289744.P101716285253951338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008410 (A029579 (2 * n)).toNat * A029579 (2 * n)

end

end A289744.P101716285253951338

namespace A289744

/-- `A008410(A029579(2*n))*A029579(2*n)` -/
def P101716285253951338.Spec : Prop :=
  ∀ n, P101716285253951338.a n = A289744 (n + 1)

end A289744

/-! ## A289744.P13340941396534563494

`record[A008410(A080465(n))*A080465(n)]`
-/

namespace A289744.P13340941396534563494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008410 (A080465 (n + 10)).toNat * A080465 (n + 10)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A289744.P13340941396534563494

namespace A289744

/-- `record[A008410(A080465(n))*A080465(n)]` -/
def P13340941396534563494.Spec : Prop :=
  ∀ n, P13340941396534563494.a n = A289744 (n + 1)

end A289744

/-!
# A289745: Coefficients in expansion of -q*E'_10 where E_10 is the Eisenstein Series (A013974).

The programs for A289745, the canonical program `A289745.P15768420138054802924` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289745 has offset 1).

The definition of A289745 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A013957, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A289745.P15768420138054802924

`264*(n+1)*A013957(n+1)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A289745

/-- `264*(n+1)*A013957(n+1)` -/
def P15768420138054802924.Spec : Prop :=
  ∀ n, P15768420138054802924.a n = A289745 (n + 1)

theorem P15768420138054802924.correct : P15768420138054802924.Spec := by
  intro n
  simp only [A289745, Nat.add_sub_cancel]

end A289745

/-! ## A289745.P5470337908902072372

`264*A282254(n+1)`
-/

namespace A289745.P5470337908902072372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  264 * A282254 (n + 1)

end

end A289745.P5470337908902072372

namespace A289745

/-- `264*A282254(n+1)` -/
def P5470337908902072372.Spec : Prop :=
  ∀ n, P5470337908902072372.a n = A289745 (n + 1)

end A289745

/-! ## A289745.P5106711338813371389

`abs((n+1)*A013974(n+1))`
-/

namespace A289745.P5106711338813371389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n + 1 : ℤ) * A013974 (n + 1)|

end

end A289745.P5106711338813371389

namespace A289745

/-- `abs((n+1)*A013974(n+1))` -/
def P5106711338813371389.Spec : Prop :=
  ∀ n, P5106711338813371389.a n = A289745 (n + 1)

end A289745

/-! ## A289745.P11773082053864556925

`-(A013974(A000027(n+1))*(n+1))`
-/

namespace A289745.P11773082053864556925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A013974 (A000027 (n + 1)).toNat * (n + 1 : ℤ))

end

end A289745.P11773082053864556925

namespace A289745

/-- `-(A013974(A000027(n+1))*(n+1))` -/
def P11773082053864556925.Spec : Prop :=
  ∀ n, P11773082053864556925.a n = A289745 (n + 1)

end A289745

/-! ## A289745.P15701160753414450023

`-((n+1)*A013974((n+1)%A029828(n)))`
-/

namespace A289745.P15701160753414450023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((n + 1 : ℤ) * A013974 (Int.tmod (n + 1 : ℤ) (A029828 n)).toNat)

end

end A289745.P15701160753414450023

namespace A289745

/-- `-((n+1)*A013974((n+1)%A029828(n)))` -/
def P15701160753414450023.Spec : Prop :=
  ∀ n, P15701160753414450023.a n = A289745 (n + 1)

end A289745

/-! ## A289745.P16217412815701071916

`-((n+1)*A013974(n+1)%A029829(n+1))`
-/

namespace A289745.P16217412815701071916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((n + 1 : ℤ) * Int.tmod (A013974 (n + 1)) (A029829 (n + 1)))

end

end A289745.P16217412815701071916

namespace A289745

/-- `-((n+1)*A013974(n+1)%A029829(n+1))` -/
def P16217412815701071916.Spec : Prop :=
  ∀ n, P16217412815701071916.a n = A289745 (n + 1)

end A289745

/-! ## A289745.P9762463529394945305

`(n+1)*-A013974(n+1)%A029830(n+1)`
-/

namespace A289745.P9762463529394945305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * Int.tmod (-A013974 (n + 1)) (A029830 (n + 1))

end

end A289745.P9762463529394945305

namespace A289745

/-- `(n+1)*-A013974(n+1)%A029830(n+1)` -/
def P9762463529394945305.Spec : Prop :=
  ∀ n, P9762463529394945305.a n = A289745 (n + 1)

end A289745

/-! ## A289745.P17648886349602510891

`A013974(n+1)/A006352(n+1)*A076835(n+1)`
-/

namespace A289745.P17648886349602510891
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013974 (n + 1) : ℚ) / (A006352 (n + 1) : ℚ) * (A076835 (n + 1) : ℚ)

end

end A289745.P17648886349602510891

namespace A289745

/-- `A013974(n+1)/A006352(n+1)*A076835(n+1)` -/
def P17648886349602510891.Spec : Prop :=
  ∀ n, P17648886349602510891.a n = (A289745 (n + 1) : ℚ)

end A289745

/-! ## A289745.P17622976753924515766

`A013974(n+1)/A058550(n+1)*A289746(n+1)`
-/

namespace A289745.P17622976753924515766
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013974 (n + 1) : ℚ) / (A058550 (n + 1) : ℚ) * (A289746 (n + 1) : ℚ)

end

end A289745.P17622976753924515766

namespace A289745

/-- `A013974(n+1)/A058550(n+1)*A289746(n+1)` -/
def P17622976753924515766.Spec : Prop :=
  ∀ n, P17622976753924515766.a n = (A289745 (n + 1) : ℚ)

end A289745

/-! ## A289745.P13851479904885682592

`(n-A109613(2*n))*A013974(n+1)`
-/

namespace A289745.P13851479904885682592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - A109613 (2 * n)) * A013974 (n + 1)

end

end A289745.P13851479904885682592

namespace A289745

/-- `(n-A109613(2*n))*A013974(n+1)` -/
def P13851479904885682592.Spec : Prop :=
  ∀ n, P13851479904885682592.a n = A289745 (n + 1)

end A289745

/-!
# A289746: Coefficients in expansion of -q*E'_14 where E_14 is the Eisenstein Series (A058550).

The programs for A289746, the canonical program `A289746.P10294771378129521522` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289746 has offset 1).

The definition of A289746 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A282597, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A289746.P10294771378129521522

`24*A282597(n+1)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A289746

/-- `24*A282597(n+1)` -/
def P10294771378129521522.Spec : Prop :=
  ∀ n, P10294771378129521522.a n = A289746 (n + 1)

theorem P10294771378129521522.correct : P10294771378129521522.Spec := by
  intro n
  simp only [A289746, Nat.add_sub_cancel]

end A289746

/-! ## A289746.P1467768803467097631

`24*(n+1)*A013961(n+1)`
-/

namespace A289746.P1467768803467097631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (24 * (n + 1) : ℤ) * A013961 (n + 1)

end

end A289746.P1467768803467097631

namespace A289746

/-- `24*(n+1)*A013961(n+1)` -/
def P1467768803467097631.Spec : Prop :=
  ∀ n, P1467768803467097631.a n = A289746 (n + 1)

end A289746

/-! ## A289746.P4040857778780158954

`(n+1)*abs(A058550(n+1))`
-/

namespace A289746.P4040857778780158954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * |A058550 (n + 1)|

end

end A289746.P4040857778780158954

namespace A289746

/-- `(n+1)*abs(A058550(n+1))` -/
def P4040857778780158954.Spec : Prop :=
  ∀ n, P4040857778780158954.a n = A289746 (n + 1)

end A289746

/-! ## A289746.P10112475923215928851

`A058550(n+1)/A006352(n+1)*A076835(n+1)`
-/

namespace A289746.P10112475923215928851
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A058550 (n + 1) : ℚ) / (A006352 (n + 1) : ℚ) * (A076835 (n + 1) : ℚ)

end

end A289746.P10112475923215928851

namespace A289746

/-- `A058550(n+1)/A006352(n+1)*A076835(n+1)` -/
def P10112475923215928851.Spec : Prop :=
  ∀ n, P10112475923215928851.a n = (A289746 (n + 1) : ℚ)

end A289746

/-! ## A289746.P9927442441932526096

`A058550(n+1)/A013974(n+1)*A289745(n+1)`
-/

namespace A289746.P9927442441932526096
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A058550 (n + 1) : ℚ) / (A013974 (n + 1) : ℚ) * (A289745 (n + 1) : ℚ)

end

end A289746.P9927442441932526096

namespace A289746

/-- `A058550(n+1)/A013974(n+1)*A289745(n+1)` -/
def P9927442441932526096.Spec : Prop :=
  ∀ n, P9927442441932526096.a n = (A289746 (n + 1) : ℚ)

end A289746

/-!
# A289748: Thue-Morse constant converted to base -2.

The programs for A289748, the canonical program `A289748.P17496550279472659491` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289748 has offset 1).

The definition of A289748 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A289748.P10581356307658276224

`char[comp[2*(xor(n, 2*n)+1)]]`
-/

namespace A289748.P10581356307658276224
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (Nat.xor n (2 * n) + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A289748.P10581356307658276224

namespace A289748

/-- `char[comp[2*(xor(n, 2*n)+1)]]` -/
def P10581356307658276224.Spec : Prop :=
  ∀ n, (P10581356307658276224.a n : ℤ) = A289748 (n + 1)

end A289748

/-! ## A289748.P10666529300104167958

`char[or(n, char[xor(n, 2*n)+2])]`
-/

namespace A289748.P10666529300104167958
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n) + 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (if ∃ j, f2 j = n then 1 else 0)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A289748.P10666529300104167958

namespace A289748

/-- `char[or(n, char[xor(n, 2*n)+2])]` -/
def P10666529300104167958.Spec : Prop :=
  ∀ n, (P10666529300104167958.a n : ℤ) = A289748 (n + 1)

end A289748

/-! ## A289748.P6028603934201486137

`1-char[2*(xor(n, 2*n)+1)]`
-/

namespace A289748.P6028603934201486137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (Nat.xor n (2 * n) + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A289748.P6028603934201486137

namespace A289748

/-- `1-char[2*(xor(n, 2*n)+1)]` -/
def P6028603934201486137.Spec : Prop :=
  ∀ n, P6028603934201486137.a n = A289748 (n + 1)

end A289748

/-! ## A289748.P5042882802223346717

`char[or(floor(atan(n)+n), char[xor(n, Δ[n²])])]`
-/

namespace A289748.P5042882802223346717
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) ((f3 (n + 1) : ℤ) - (f3 n : ℤ))

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ⌊Real.arctan (n : ℝ) + (n : ℝ)⌋ ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A289748.P5042882802223346717

namespace A289748

/-- `char[or(floor(atan(n)+n), char[xor(n, Δ[n²])])]` -/
def P5042882802223346717.Spec : Prop :=
  ∀ n, (P5042882802223346717.a n : ℤ) = A289748 (n + 1)

end A289748

/-! ## A289748.P17496550279472659491

`(a(n-2)+val(n-2, 2))%2` with `a(0)=1, a(1)=1, a(2)=0`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289748

/-- `(a(n-2)+val(n-2, 2))%2` -/
def P17496550279472659491.Spec : Prop :=
  ∀ n, (P17496550279472659491.a n : ℤ) = A289748 (n + 1)

theorem P17496550279472659491.correct : P17496550279472659491.Spec := by
  intro n
  simp only [A289748, Nat.add_sub_cancel]

end A289748

/-! ## A289748.P17215480547116113476

`and(1, gcd(n, A341292(n)))`
-/

namespace A289748.P17215480547116113476
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (Int.gcd (n : ℤ) (A341292 n))

end

end A289748.P17215480547116113476

namespace A289748

/-- `and(1, gcd(n, A341292(n)))` -/
def P17215480547116113476.Spec : Prop :=
  ∀ n, (P17215480547116113476.a n : ℤ) = A289748 (n + 1)

end A289748

/-! ## A289748.P4060558830227050924

`char[(n+1)*A254377(n)]`
-/

namespace A289748.P4060558830227050924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A254377 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A289748.P4060558830227050924

namespace A289748

/-- `char[(n+1)*A254377(n)]` -/
def P4060558830227050924.Spec : Prop :=
  ∀ n, (P4060558830227050924.a n : ℤ) = A289748 (n + 1)

end A289748

/-! ## A289748.P482706606483799458

`A254377((n-1)%(n+1))`
-/

namespace A289748.P482706606483799458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254377 (Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ)).toNat

end

end A289748.P482706606483799458

namespace A289748

/-- `A254377((n-1)%(n+1))` -/
def P482706606483799458.Spec : Prop :=
  ∀ n, P482706606483799458.a n = A289748 (n + 1)

end A289748

/-! ## A289748.P16666052855579478885

`char[comp[A092246(n+1)+1]]`
-/

namespace A289748.P16666052855579478885
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092246 (n + 1) + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A289748.P16666052855579478885

namespace A289748

/-- `char[comp[A092246(n+1)+1]]` -/
def P16666052855579478885.Spec : Prop :=
  ∀ n, (P16666052855579478885.a n : ℤ) = A289748 (n + 1)

end A289748

/-! ## A289748.P492124156598709608

`char[comp[2*(A048724(n)+1)]]`
-/

namespace A289748.P492124156598709608
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A048724 n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A289748.P492124156598709608

namespace A289748

/-- `char[comp[2*(A048724(n)+1)]]` -/
def P492124156598709608.Spec : Prop :=
  ∀ n, (P492124156598709608.a n : ℤ) = A289748 (n + 1)

end A289748

/-! ## A289748.P14512482618312722822

`char[char[A230709(n+2)]+n]`
-/

namespace A289748.P14512482618312722822
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230709 (n + 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A289748.P14512482618312722822

namespace A289748

/-- `char[char[A230709(n+2)]+n]` -/
def P14512482618312722822.Spec : Prop :=
  ∀ n, (P14512482618312722822.a n : ℤ) = A289748 (n + 1)

end A289748

/-! ## A289748.P11010959512019118491

`1-char[A114389(n+1)+1]`
-/

namespace A289748.P11010959512019118491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114389 (n + 1) + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A289748.P11010959512019118491

namespace A289748

/-- `1-char[A114389(n+1)+1]` -/
def P11010959512019118491.Spec : Prop :=
  ∀ n, P11010959512019118491.a n = A289748 (n + 1)

end A289748

/-! ## A289748.P2091232382111434948

`1-char[2*A026147(n+1)]`
-/

namespace A289748.P2091232382111434948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A026147 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A289748.P2091232382111434948

namespace A289748

/-- `1-char[2*A026147(n+1)]` -/
def P2091232382111434948.Spec : Prop :=
  ∀ n, P2091232382111434948.a n = A289748 (n + 1)

end A289748

/-! ## A289748.P17885398040139276134

`char[(n+1)*(1-A228495(n))]`
-/

namespace A289748.P17885398040139276134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (1 - A228495 n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A289748.P17885398040139276134

namespace A289748

/-- `char[(n+1)*(1-A228495(n))]` -/
def P17885398040139276134.Spec : Prop :=
  ∀ n, (P17885398040139276134.a n : ℤ) = A289748 (n + 1)

end A289748

/-! ## A289748.P11810183534681156446

`A254651(record[lcm(3, n)-n]-n)`
-/

namespace A289748.P11810183534681156446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 3 n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254651 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℤ)).toNat

end

end A289748.P11810183534681156446

namespace A289748

/-- `A254651(record[lcm(3, n)-n]-n)` -/
def P11810183534681156446.Spec : Prop :=
  ∀ n, P11810183534681156446.a n = A289748 (n + 1)

end A289748

/-! ## A289748.P4229796532668561054

`char[comp[A283975(3*(n+1))+1]]`
-/

namespace A289748.P4229796532668561054
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283975 (3 * (n + 1)) + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A289748.P4229796532668561054

namespace A289748

/-- `char[comp[A283975(3*(n+1))+1]]` -/
def P4229796532668561054.Spec : Prop :=
  ∀ n, (P4229796532668561054.a n : ℤ) = A289748 (n + 1)

end A289748

/-! ## A289748.P12352625264886248822

`A127254(A267354(n))`
-/

namespace A289748.P12352625264886248822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127254 (A267354 n).toNat

end

end A289748.P12352625264886248822

namespace A289748

/-- `A127254(A267354(n))` -/
def P12352625264886248822.Spec : Prop :=
  ∀ n, P12352625264886248822.a n = A289748 (n + 1)

end A289748

/-! ## A289748.P18189260665365536336

`A179020(A266724(n))`
-/

namespace A289748.P18189260665365536336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179020 (A266724 n).toNat

end

end A289748.P18189260665365536336

namespace A289748

/-- `A179020(A266724(n))` -/
def P18189260665365536336.Spec : Prop :=
  ∀ n, P18189260665365536336.a n = A289748 (n + 1)

end A289748

/-! ## A289748.P3563203976422881788

`A159638(A325689(n+1))`
-/

namespace A289748.P3563203976422881788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159638 (A325689 (n + 1)).toNat

end

end A289748.P3563203976422881788

namespace A289748

/-- `A159638(A325689(n+1))` -/
def P3563203976422881788.Spec : Prop :=
  ∀ n, P3563203976422881788.a n = A289748 (n + 1)

end A289748

/-! ## A289748.P11232046388546543361

`A097325(A360393(n+2))`
-/

namespace A289748.P11232046388546543361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097325 (A360393 (n + 2)).toNat

end

end A289748.P11232046388546543361

namespace A289748

/-- `A097325(A360393(n+2))` -/
def P11232046388546543361.Spec : Prop :=
  ∀ n, P11232046388546543361.a n = A289748 (n + 1)

end A289748

/-!
# A289749: Number of ways not ending in 011 to write n in base phi.

The programs for A289749, there is no canonical definition to state claims against.
-/

/-! ## A289749.P4923998793327308626

`A294204(A004925(n))`
-/

namespace A289749.P4923998793327308626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294204 (A004925 n).toNat

end

end A289749.P4923998793327308626

/-! ## A289749.P15214623222064090236

`A000119(A028310(89*n)-1)`
-/

namespace A289749.P15214623222064090236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000119 (A028310 (89 * n) - 1).toNat

end

end A289749.P15214623222064090236

/-!
# A289750: a(1) = 3 and a(n+1) - a(n) = 2*p where p is the least possible prime.

The programs for A289750, there is no canonical definition to state claims against.
-/

/-! ## A289750.P7526170338346551019

`p?[2*n+1-p?[A352513(n)]]`
-/

namespace A289750.P7526170338346551019
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352513 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) - f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A289750.P7526170338346551019

/-! ## A289750.P16336370306656640610

`A118917(A089981(n+1))+A003627(n+1)`
-/

namespace A289750.P16336370306656640610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118917 (A089981 (n + 1)).toNat + A003627 (n + 1)

end

end A289750.P16336370306656640610

/-! ## A289750.P856337487710200108

`or(A003627(n+1), A374515(A170896(n)))`
-/

namespace A289750.P856337487710200108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A003627 (n + 1)) (A374515 (A170896 n).toNat)

end

end A289750.P856337487710200108

/-!
# A289751: Numbers k such that (4*10^k + 137)/3 is prime.

The programs for A289751, there is no canonical definition to state claims against.
-/

/-! ## A289751.P12940797708153032822

`eq[1, A057740(A055265(n+1))]`
-/

namespace A289751.P12940797708153032822
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057740 (A055265 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A289751.P12940797708153032822

/-! ## A289751.P1688765685358884758

`eq[A072774(n+1), A166013(n+1)]`
-/

namespace A289751.P1688765685358884758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072774 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166013 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A289751.P1688765685358884758

/-! ## A289751.P5405914466454443080

`eq[A085924(n+1), A166013(n+1)]`
-/

namespace A289751.P5405914466454443080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085924 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166013 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A289751.P5405914466454443080

/-! ## A289751.P8846193966662646464

`eq[A166013(n+1), A242414(n+1)]`
-/

namespace A289751.P8846193966662646464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166013 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242414 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A289751.P8846193966662646464

/-! ## A289751.P816752166486895595

`eq[A166013(n+1), A304449(n+1)]`
-/

namespace A289751.P816752166486895595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166013 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304449 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A289751.P816752166486895595

/-!
# A289754: Primes of the form k!10 - 1, where k!10 is the decuple factorial number (A288327).

The programs for A289754, there is no canonical definition to state claims against.
-/

/-! ## A289754.P8162345661997361705

`A288327(A204658(n+1))-1`
-/

namespace A289754.P8162345661997361705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288327 (A204658 (n + 1)).toNat - 1

end

end A289754.P8162345661997361705

/-! ## A289754.P12447766778461808150

`A117141(n+1)%A288327(A204658(n+1))`
-/

namespace A289754.P12447766778461808150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A117141 (n + 1)) (A288327 (A204658 (n + 1)).toNat)

end

end A289754.P12447766778461808150

/-! ## A289754.P4029865607704707770

`p?[A288327(n)-1]`
-/

namespace A289754.P4029865607704707770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288327 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A289754.P4029865607704707770

/-!
# A289755: Primes of the form k!9-1, where k!9 is the nonuple factorial number (A114806).

The programs for A289755, there is no canonical definition to state claims against.
-/

/-! ## A289755.P1810040710220589595

`A114806(A204659(n+1))-1`
-/

namespace A289755.P1810040710220589595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114806 (A204659 (n + 1)).toNat - 1

end

end A289755.P1810040710220589595

/-! ## A289755.P17870076017310966390

`p?[A114806(n)-1]`
-/

namespace A289755.P17870076017310966390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114806 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A289755.P17870076017310966390

/-! ## A289755.P14353474848096119504

`p?[Δ[A114806(A057979(n))]]`
-/

namespace A289755.P14353474848096119504
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114806 (A057979 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A289755.P14353474848096119504

/-! ## A289755.P17821948693903826115

`p?[Δ[A114806(A142150(n))]]`
-/

namespace A289755.P17821948693903826115
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114806 (A142150 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A289755.P17821948693903826115

/-! ## A289755.P7011652590882032962

`p?[A321800(n)+A114806(n)]`
-/

namespace A289755.P7011652590882032962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321800 n + A114806 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A289755.P7011652590882032962

/-!
# A289756: Primes of the form k!8-1, where k!8 is the octuple factorial number (A114800).

The programs for A289756, there is no canonical definition to state claims against.
-/

/-! ## A289756.P7179783192864990711

`A114800(A204662(n+1))-1`
-/

namespace A289756.P7179783192864990711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114800 (A204662 (n + 1)).toNat - 1

end

end A289756.P7179783192864990711

/-! ## A289756.P5645178125745189221

`p?[A114800(n)-1]`
-/

namespace A289756.P5645178125745189221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114800 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A289756.P5645178125745189221

/-! ## A289756.P16743159430654303529

`p?[Δ[A114800(A057979(n))]]`
-/

namespace A289756.P16743159430654303529
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114800 (A057979 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A289756.P16743159430654303529

/-! ## A289756.P2267379866976366921

`p?[Δ[A114800(A142150(n))]]`
-/

namespace A289756.P2267379866976366921
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114800 (A142150 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A289756.P2267379866976366921

/-! ## A289756.P17764758293096032112

`p?[Δ[A114800(A158416(n))]]`
-/

namespace A289756.P17764758293096032112
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114800 (A158416 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A289756.P17764758293096032112

/-!
# A289757: Primes of the form k!7-1, where k!7 is the septuple factorial number (A114799).

The programs for A289757, there is no canonical definition to state claims against.
-/

/-! ## A289757.P10469394223500591662

`A114799(A156167(n+1))-1`
-/

namespace A289757.P10469394223500591662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114799 (A156167 (n + 1)).toNat - 1

end

end A289757.P10469394223500591662

/-! ## A289757.P4212451289212586236

`p?[A114799(n)-1]`
-/

namespace A289757.P4212451289212586236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114799 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A289757.P4212451289212586236

/-! ## A289757.P10169232969352210385

`A360591(A001104(n+1))`
-/

namespace A289757.P10169232969352210385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360591 (A001104 (n + 1)).toNat

end

end A289757.P10169232969352210385

/-!
# A289758: Primes of the form k!5-1, where k!5 is the quintuple factorial number (A085157).

The programs for A289758, there is no canonical definition to state claims against.
-/

/-! ## A289758.P285512934644555054

`A085157(A085149(n+1))-1`
-/

namespace A289758.P285512934644555054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085157 (A085149 (n + 1)).toNat - 1

end

end A289758.P285512934644555054

/-! ## A289758.P9882930984141582523

`p?[A085157(n)-1]`
-/

namespace A289758.P9882930984141582523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085157 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A289758.P9882930984141582523

/-! ## A289758.P2334008379802049169

`p?[Δ[A114805(n)]-1]`
-/

namespace A289758.P2334008379802049169
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114805 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A289758.P2334008379802049169

/-! ## A289758.P7496392194137968869

`p?[Δ[A085157(∑[n+1]%(n+2))]]`
-/

namespace A289758.P7496392194137968869
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085157 ((∑ j ∈ Finset.range (n + 1), f3 j) % (n + 2))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A289758.P7496392194137968869

/-!
# A289759: Primes of the form k!8-2, where k!8 is the octuple factorial number (A114800).

The programs for A289759, there is no canonical definition to state claims against.
-/

/-! ## A289759.P10284908940163708027

`A114800(A204664(n+1))-2`
-/

namespace A289759.P10284908940163708027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114800 (A204664 (n + 1)).toNat - 2

end

end A289759.P10284908940163708027

/-! ## A289759.P12983790925250856360

`p?[A114800(n)-2]`
-/

namespace A289759.P12983790925250856360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114800 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A289759.P12983790925250856360

/-! ## A289759.P11674778852666926516

`p?[A280560(n)+A114800(n)]`
-/

namespace A289759.P11674778852666926516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280560 n + A114800 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A289759.P11674778852666926516

/-! ## A289759.P1288377749728562074

`p?[Δ[A114800(A057979(n)+1)]]`
-/

namespace A289759.P1288377749728562074
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114800 (A057979 n + 1).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A289759.P1288377749728562074

/-!
# A289760: Prime powers P for which the number of modulo P residues among sums of four sixth powers is less than P.

The programs for A289760, there is no canonical definition to state claims against.
-/

/-! ## A289760.P9663936661316730161

`∩[A289740(n+1), A333532(n+1)]`
-/

namespace A289760.P9663936661316730161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289740 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333532 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A289760.P9663936661316730161

/-!
# A289761: Maximum length of a perfect Wichmann ruler with n segments.

The programs for A289761, the canonical program `A289761.P16882941865914037431` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289761 has offset 2).

The definition of A289761 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289761.P16882941865914037431

`n+2+((n+2)²-((n+2)%6-3)²)/3`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289761

/-- `n+2+((n+2)²-((n+2)%6-3)²)/3` -/
def P16882941865914037431.Spec : Prop :=
  ∀ n, P16882941865914037431.a n = (A289761 (n + 2) : ℚ)

end A289761

/-! ## A289761.P13560215434503518905

`ogf((3+4x^5-3x^6)/(1-2x+x^2-x^6+2x^7-x^8))`
-/

namespace A289761.P13560215434503518905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 0, 0, 0, 0, 4, -3] [1, -2, 1, 0, 0, 0, -1, 2, -1] n

end

end A289761.P13560215434503518905

namespace A289761

/-- `ogf((3+4x^5-3x^6)/(1-2x+x^2-x^6+2x^7-x^8))` -/
def P13560215434503518905.Spec : Prop :=
  ∀ n, P13560215434503518905.a n = A289761 (n + 2)

end A289761

/-! ## A289761.P681654511000457054

`2*a(n-1)-a(n-2)+a(n-6)-2*a(n-7)+a(n-8)` with `a(0)=3, a(1)=6, a(2)=9, a(3)=12, a(4)=15, a(5)=22, a(6)=29, a(7)=36`
-/

namespace A289761.P681654511000457054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 6, 9, 12, 15, 22, 29, 36] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 6) - 2 * a (n - 7) + a (n - 8)

end

end A289761.P681654511000457054

namespace A289761

/-- `2*a(n-1)-a(n-2)+a(n-6)-2*a(n-7)+a(n-8)` -/
def P681654511000457054.Spec : Prop :=
  ∀ n, P681654511000457054.a n = A289761 (n + 2)

end A289761

/-! ## A289761.P7600308580093950313

`∑[or(3, ∑[n²%3])]`
-/

namespace A289761.P7600308580093950313
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 % 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A289761.P7600308580093950313

namespace A289761

/-- `∑[or(3, ∑[n²%3])]` -/
def P7600308580093950313.Spec : Prop :=
  ∀ n, (P7600308580093950313.a n : ℤ) = A289761 (n + 2)

end A289761

/-! ## A289761.P2795230536996374477

`∑[or(3, ∑[row(n%3)])]`
-/

namespace A289761.P2795230536996374477
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (n % 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A289761.P2795230536996374477

namespace A289761

/-- `∑[or(3, ∑[row(n%3)])]` -/
def P2795230536996374477.Spec : Prop :=
  ∀ n, (P2795230536996374477.a n : ℤ) = A289761 (n + 2)

end A289761

/-! ## A289761.P11872075093814569691

`∑[or(3, ceil(2/3*n))]`
-/

namespace A289761.P11872075093814569691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 3 ⌈(2 : ℚ) / 3 * (n : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A289761.P11872075093814569691

namespace A289761

/-- `∑[or(3, ceil(2/3*n))]` -/
def P11872075093814569691.Spec : Prop :=
  ∀ n, P11872075093814569691.a n = A289761 (n + 2)

end A289761

/-! ## A289761.P2780233233003343924

`∑[4*floor((n+1)/6)+3]`
-/

namespace A289761.P2780233233003343924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ⌊(n + 1 : ℚ) / 6⌋ + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A289761.P2780233233003343924

namespace A289761

/-- `∑[4*floor((n+1)/6)+3]` -/
def P2780233233003343924.Spec : Prop :=
  ∀ n, P2780233233003343924.a n = A289761 (n + 2)

end A289761

/-! ## A289761.P12819908183380732699

`A289873(n+2)+2+n`
-/

namespace A289761.P12819908183380732699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289873 (n + 2) + 2 + (n : ℤ)

end

end A289761.P12819908183380732699

namespace A289761

/-- `A289873(n+2)+2+n` -/
def P12819908183380732699.Spec : Prop :=
  ∀ n, P12819908183380732699.a n = A289761 (n + 2)

end A289761

/-! ## A289761.P11580520988040003784

`∑[2*A109613(A002264(n+1))]+n+1`
-/

namespace A289761.P11580520988040003784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A109613 (A002264 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1 : ℤ)

end

end A289761.P11580520988040003784

namespace A289761

/-- `∑[2*A109613(A002264(n+1))]+n+1` -/
def P11580520988040003784.Spec : Prop :=
  ∀ n, P11580520988040003784.a n = A289761 (n + 2)

end A289761

/-! ## A289761.P2021933169643972981

`∑[A005843(1-A285872(n)+n)]+n+1`
-/

namespace A289761.P2021933169643972981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (1 - A285872 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1 : ℤ)

end

end A289761.P2021933169643972981

namespace A289761

/-- `∑[A005843(1-A285872(n)+n)]+n+1` -/
def P2021933169643972981.Spec : Prop :=
  ∀ n, P2021933169643972981.a n = A289761 (n + 2)

end A289761

/-! ## A289761.P15856041662730945994

`2*A008813(n+1)+n-1`
-/

namespace A289761.P15856041662730945994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008813 (n + 1) + ((n : ℤ) - 1)

end

end A289761.P15856041662730945994

namespace A289761

/-- `2*A008813(n+1)+n-1` -/
def P15856041662730945994.Spec : Prop :=
  ∀ n, P15856041662730945994.a n = A289761 (n + 2)

end A289761

/-!
# A289762: Triangular array T(m,k) = (m+1-k)^2 + k - 1 with m (row) >= 1 and k (column) >= 1, read by rows.

The programs for A289762, the canonical program `A289762.P6859236038393281802` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289762 has offset 1).

The definition of A289762 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 306 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A289762.P6542890024823887908

`A183299(1+n)-A400150(n)`
-/

namespace A289762.P6542890024823887908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183299 (1 + n) - A400150 n

end

end A289762.P6542890024823887908

namespace A289762

/-- `A183299(1+n)-A400150(n)` -/
def P6542890024823887908.Spec : Prop :=
  ∀ n, P6542890024823887908.a n = A289762 (n + 1)

end A289762

/-! ## A289762.P6859236038393281802

`A004739(n+1)+A124258(n+1)-1`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A289762

/-- `A004739(n+1)+A124258(n+1)-1` -/
def P6859236038393281802.Spec : Prop :=
  ∀ n, P6859236038393281802.a n = A289762 (n + 1)

theorem P6859236038393281802.correct : P6859236038393281802.Spec := by
  intro n
  simp only [A289762, Nat.add_sub_cancel]

end A289762

/-! ## A289762.P1573372474592407540

`A004737(n+1)²+A004739(n+1)-1`
-/

namespace A289762.P1573372474592407540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004737 (n + 1) ^ 2 + (A004739 (n + 1) - 1)

end

end A289762.P1573372474592407540

namespace A289762

/-- `A004737(n+1)²+A004739(n+1)-1` -/
def P1573372474592407540.Spec : Prop :=
  ∀ n, P1573372474592407540.a n = A289762 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1573372474592407540.correct : P1573372474592407540.Spec := by
  intro n
  simp only [A289762, Nat.add_sub_cancel, A289762.P1573372474592407540.a, A289762.P6859236038393281802.a, A004737, A004737.P12416270940268694316.a, A004739, A004739.P10035153700638061604.a, A124258, A124258.P17147279065324572627.a, A028391, A028391.P17198271841435315725.a, A053615, A053615.P2131948520812356575.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A289762

/-! ## A289762.P3353863303185072376

`A259361(n)+A002061(A004737(n+1))`
-/

namespace A289762.P3353863303185072376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 n + A002061 (A004737 (n + 1)).toNat

end

end A289762.P3353863303185072376

namespace A289762

/-- `A259361(n)+A002061(A004737(n+1))` -/
def P3353863303185072376.Spec : Prop :=
  ∀ n, P3353863303185072376.a n = A289762 (n + 1)

end A289762

/-! ## A289762.P6577335961090763988

`A004197(A165775(n))+A004737(n+1)²`
-/

namespace A289762.P6577335961090763988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004197 (A165775 n).toNat + A004737 (n + 1) ^ 2

end

end A289762.P6577335961090763988

namespace A289762

/-- `A004197(A165775(n))+A004737(n+1)²` -/
def P6577335961090763988.Spec : Prop :=
  ∀ n, P6577335961090763988.a n = A289762 (n + 1)

end A289762

/-! ## A289762.P17117825528786496308

`A124258(n+1)+A008554(A004739(n+1))`
-/

namespace A289762.P17117825528786496308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124258 (n + 1) + A008554 (A004739 (n + 1)).toNat

end

end A289762.P17117825528786496308

namespace A289762

/-- `A124258(n+1)+A008554(A004739(n+1))` -/
def P17117825528786496308.Spec : Prop :=
  ∀ n, P17117825528786496308.a n = A289762 (n + 1)

end A289762

/-! ## A289762.P13654837581819871732

`A008554(A004739(n+1))+A004737(n+1)²`
-/

namespace A289762.P13654837581819871732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008554 (A004739 (n + 1)).toNat + A004737 (n + 1) ^ 2

end

end A289762.P13654837581819871732

namespace A289762

/-- `A008554(A004739(n+1))+A004737(n+1)²` -/
def P13654837581819871732.Spec : Prop :=
  ∀ n, P13654837581819871732.a n = A289762 (n + 1)

end A289762

/-! ## A289762.P18176656832468868896

`A000194(n+1)+A002378(n)%A053187(n+1)`
-/

namespace A289762.P18176656832468868896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (n + 1) + Int.tmod (A002378 n) (A053187 (n + 1))

end

end A289762.P18176656832468868896

namespace A289762

/-- `A000194(n+1)+A002378(n)%A053187(n+1)` -/
def P18176656832468868896.Spec : Prop :=
  ∀ n, P18176656832468868896.a n = A289762 (n + 1)

end A289762

/-! ## A289762.P16500501006283719842

`A002378(A004737(n+1)-1)+A000196(A078358(n+1))`
-/

namespace A289762.P16500501006283719842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 (A004737 (n + 1) - 1).toNat + A000196 (A078358 (n + 1)).toNat

end

end A289762.P16500501006283719842

namespace A289762

/-- `A002378(A004737(n+1)-1)+A000196(A078358(n+1))` -/
def P16500501006283719842.Spec : Prop :=
  ∀ n, P16500501006283719842.a n = A289762 (n + 1)

end A289762

/-!
# A289763: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 597", based on the 5-celled von Neumann neighborhood.

The programs for A289763, there is no canonical definition to state claims against.
-/

/-! ## A289763.P6404748447327469460

`A007088(A289765(n))`
-/

namespace A289763.P6404748447327469460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A289765 n).toNat

end

end A289763.P6404748447327469460

/-! ## A289763.P11598383733127434236

`A305989(A289764(n)/A014695(n))`
-/

namespace A289763.P11598383733127434236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305989 (SequenceMachineLib.roundAway ((A289764 n : ℚ) / (A014695 n : ℚ))).toNat

end

end A289763.P11598383733127434236

/-! ## A289763.P12761036035160348303

`A305989(A289764(n))`
-/

namespace A289763.P12761036035160348303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305989 (A289764 n).toNat

end

end A289763.P12761036035160348303

/-! ## A289763.P16361925936506303345

`A256078(A287745(n+1))`
-/

namespace A289763.P16361925936506303345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256078 (A287745 (n + 1)).toNat

end

end A289763.P16361925936506303345

/-!
# A289764: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 597", based on the 5-celled von Neumann neighborhood.

The programs for A289764, the canonical program `A289764.P5647659139669201899` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289764 has offset 0).

The definition of A289764 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A289764.P9566486243508351032

`ogf((1-x+x^2-2x^4)/(1-3x+x^2+3x^3-4x^4+6x^5-4x^6))`
-/

namespace A289764.P9566486243508351032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 1, 0, -2] [1, -3, 1, 3, -4, 6, -4] n

end

end A289764.P9566486243508351032

namespace A289764

/-- `ogf((1-x+x^2-2x^4)/(1-3x+x^2+3x^3-4x^4+6x^5-4x^6))` -/
def P9566486243508351032.Spec : Prop :=
  ∀ n, P9566486243508351032.a n = A289764 n

end A289764

/-! ## A289764.P5647659139669201899

`a(n-2)+or(a(n-2), A127904(n+1))` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A289764

/-- `a(n-2)+or(a(n-2), A127904(n+1))` -/
def P5647659139669201899.Spec : Prop :=
  ∀ n, P5647659139669201899.a n = A289764 n

theorem P5647659139669201899.correct : P5647659139669201899.Spec := by
  intro n
  simp only [A289764]

end A289764

/-! ## A289764.P242706048407859997

`A129362(n)+A000975(n)`
-/

namespace A289764.P242706048407859997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129362 n + A000975 n

end

end A289764.P242706048407859997

namespace A289764

/-- `A129362(n)+A000975(n)` -/
def P242706048407859997.Spec : Prop :=
  ∀ n, P242706048407859997.a n = A289764 n

end A289764

/-! ## A289764.P11607218610815538428

`A000225(n+1)-A000975(∑[n%2])`
-/

namespace A289764.P11607218610815538428
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) - A000975 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A289764.P11607218610815538428

namespace A289764

/-- `A000225(n+1)-A000975(∑[n%2])` -/
def P11607218610815538428.Spec : Prop :=
  ∀ n, P11607218610815538428.a n = A289764 n

end A289764

/-! ## A289764.P7850023217461943785

`A126646(n)-A000975(A110654(n))`
-/

namespace A289764.P7850023217461943785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - A000975 (A110654 n).toNat

end

end A289764.P7850023217461943785

namespace A289764

/-- `A126646(n)-A000975(A110654(n))` -/
def P7850023217461943785.Spec : Prop :=
  ∀ n, P7850023217461943785.a n = A289764 n

end A289764

/-! ## A289764.P1750802087235001976

`A126646(n)-A000975(Δ[A033638(n)])`
-/

namespace A289764.P1750802087235001976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033638 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - A000975 (f1 (n + 1) - f1 n).toNat

end

end A289764.P1750802087235001976

namespace A289764

/-- `A126646(n)-A000975(Δ[A033638(n)])` -/
def P1750802087235001976.Spec : Prop :=
  ∀ n, P1750802087235001976.a n = A289764 n

end A289764

/-! ## A289764.P7958829725828024924

`A000225(n+1)-A000975(A004526(n+1))`
-/

namespace A289764.P7958829725828024924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) - A000975 (A004526 (n + 1)).toNat

end

end A289764.P7958829725828024924

namespace A289764

/-- `A000225(n+1)-A000975(A004526(n+1))` -/
def P7958829725828024924.Spec : Prop :=
  ∀ n, P7958829725828024924.a n = A289764 n

end A289764

/-! ## A289764.P11317840611582482776

`A000225(n+1)-A000975(A032766(n+1)-(n+1))`
-/

namespace A289764.P11317840611582482776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) - A000975 (A032766 (n + 1) - (n + 1 : ℤ)).toNat

end

end A289764.P11317840611582482776

namespace A289764

/-- `A000225(n+1)-A000975(A032766(n+1)-(n+1))` -/
def P11317840611582482776.Spec : Prop :=
  ∀ n, P11317840611582482776.a n = A289764 n

end A289764

/-! ## A289764.P16508879139667626619

`floor((A156232(n+3)+A156232(n+2))/3)`
-/

namespace A289764.P16508879139667626619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A156232 (n + 3) + A156232 (n + 2) : ℚ) / 3⌋

end

end A289764.P16508879139667626619

namespace A289764

/-- `floor((A156232(n+3)+A156232(n+2))/3)` -/
def P16508879139667626619.Spec : Prop :=
  ∀ n, P16508879139667626619.a n = A289764 n

end A289764

/-!
# A289765: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 597", based on the 5-celled von Neumann neighborhood.

The programs for A289765, the canonical program `A289765.P8307938005075288678` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289765 has offset 0).

The definition of A289765 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A289765.P15760379447235119098

`ogf((1-2x+4x^2-8x^4)/(1-3x+4x^2-6x^3-4x^4+24x^5-16x^6))`
-/

namespace A289765.P15760379447235119098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 4, 0, -8] [1, -3, 4, -6, -4, 24, -16] n

end

end A289765.P15760379447235119098

namespace A289765

/-- `ogf((1-2x+4x^2-8x^4)/(1-3x+4x^2-6x^3-4x^4+24x^5-16x^6))` -/
def P15760379447235119098.Spec : Prop :=
  ∀ n, P15760379447235119098.a n = A289765 n

end A289765

/-! ## A289765.P8307938005075288678

`xor(A077980(n)+A000225(n), A001045(n))`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A289765

/-- `xor(A077980(n)+A000225(n), A001045(n))` -/
def P8307938005075288678.Spec : Prop :=
  ∀ n, P8307938005075288678.a n = A289765 n

theorem P8307938005075288678.correct : P8307938005075288678.Spec := by
  intro n
  simp only [A289765]

end A289765

/-! ## A289765.P8890681287994032058

`A126646(n)-xor(A287470(n), A287745(n))`
-/

namespace A289765.P8890681287994032058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - Int.xor (A287470 n) (A287745 n)

end

end A289765.P8890681287994032058

namespace A289765

/-- `A126646(n)-xor(A287470(n), A287745(n))` -/
def P8890681287994032058.Spec : Prop :=
  ∀ n, P8890681287994032058.a n = A289765 n

end A289765

/-! ## A289765.P9350757021073854028

`and(A000027(A289888(n)), A289888(n+4))`
-/

namespace A289765.P9350757021073854028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000027 (A289888 n).toNat) (A289888 (n + 4))

end

end A289765.P9350757021073854028

namespace A289765

/-- `and(A000027(A289888(n)), A289888(n+4))` -/
def P9350757021073854028.Spec : Prop :=
  ∀ n, P9350757021073854028.a n = A289765 n

end A289765

/-! ## A289765.P9322646046157519683

`A325401(A289764(n)/A014695(n))`
-/

namespace A289765.P9322646046157519683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325401 (SequenceMachineLib.roundAway ((A289764 n : ℚ) / (A014695 n : ℚ))).toNat

end

end A289765.P9322646046157519683

namespace A289765

/-- `A325401(A289764(n)/A014695(n))` -/
def P9322646046157519683.Spec : Prop :=
  ∀ n, P9322646046157519683.a n = A289765 n

end A289765

/-!
# A289766: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 598", based on the 5-celled von Neumann neighborhood.

The programs for A289766, there is no canonical definition to state claims against.
-/

/-! ## A289766.P534101661077768839

`A273912(∑[log2(gcd(2, n))]-1)`
-/

namespace A289766.P534101661077768839
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd 2 n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273912 (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j - 1)).toNat

end

end A289766.P534101661077768839

/-! ## A289766.P17593098883784306532

`A007088(A289768(n))`
-/

namespace A289766.P17593098883784306532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A289768 n).toNat

end

end A289766.P17593098883784306532

/-! ## A289766.P15109875705084315719

`A305989(A289769(n))`
-/

namespace A289766.P15109875705084315719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305989 (A289769 n).toNat

end

end A289766.P15109875705084315719

/-!
# A289767: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 598", based on the 5-celled von Neumann neighborhood.

The programs for A289767, there is no canonical definition to state claims against.
-/

/-! ## A289767.P8910058017219329913

`A007088(A289769(n))`
-/

namespace A289767.P8910058017219329913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A289769 n).toNat

end

end A289767.P8910058017219329913

/-! ## A289767.P7293547520706138840

`A185544(2*A289769(n))`
-/

namespace A289767.P7293547520706138840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A289769 n).toNat

end

end A289767.P7293547520706138840

/-!
# A289768: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 598", based on the 5-celled von Neumann neighborhood.

The programs for A289768, the canonical program `A289768.P15688864666847600183` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289768 has offset 0).

The definition of A289768 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 666 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A289768.P15688864666847600183

`A038185(floor(n/2))`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A289768

/-- `A038185(floor(n/2))` -/
def P15688864666847600183.Spec : Prop :=
  ∀ n, P15688864666847600183.a n = A289768 n

theorem P15688864666847600183.correct : P15688864666847600183.Spec := by
  intro n
  simp only [A289768]

end A289768

/-! ## A289768.P13390657221621285355

`A288129(or(1, n)-1)`
-/

namespace A289768.P13390657221621285355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288129 (Nat.lor 1 n - 1)

end

end A289768.P13390657221621285355

namespace A289768

/-- `A288129(or(1, n)-1)` -/
def P13390657221621285355.Spec : Prop :=
  ∀ n, P13390657221621285355.a n = A289768 n

end A289768

/-! ## A289768.P16378597706279326500

`A030101(A289769(n))`
-/

namespace A289768.P16378597706279326500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 (A289769 n).toNat

end

end A289768.P16378597706279326500

namespace A289768

/-- `A030101(A289769(n))` -/
def P16378597706279326500.Spec : Prop :=
  ∀ n, P16378597706279326500.a n = A289768 n

end A289768

/-! ## A289768.P4168522750618709550

`A059905(A038185(n))`
-/

namespace A289768.P4168522750618709550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059905 (A038185 n).toNat

end

end A289768.P4168522750618709550

namespace A289768

/-- `A059905(A038185(n))` -/
def P4168522750618709550.Spec : Prop :=
  ∀ n, P4168522750618709550.a n = A289768 n

end A289768

/-! ## A289768.P15317300991500940549

`A285054(A288983(n))`
-/

namespace A289768.P15317300991500940549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285054 (A288983 n).toNat

end

end A289768.P15317300991500940549

namespace A289768

/-- `A285054(A288983(n))` -/
def P15317300991500940549.Spec : Prop :=
  ∀ n, P15317300991500940549.a n = A289768 n

end A289768

/-!
# A289769: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 598", based on the 5-celled von Neumann neighborhood.

The programs for A289769, the canonical program `A289769.P5085602509351808486` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289769 has offset 0).

The definition of A289769 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A289769.P5989325204742837600

`(n%2+1)*A288130(A052928(n))`
-/

namespace A289769.P5989325204742837600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n % 2 + 1 : ℕ) : ℤ) * A288130 (A052928 n).toNat

end

end A289769.P5989325204742837600

namespace A289769

/-- `(n%2+1)*A288130(A052928(n))` -/
def P5989325204742837600.Spec : Prop :=
  ∀ n, P5989325204742837600.a n = A289769 n

end A289769

/-! ## A289769.P5085602509351808486

`A060546(n)*A273911(A004526(n))`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A289769

/-- `A060546(n)*A273911(A004526(n))` -/
def P5085602509351808486.Spec : Prop :=
  ∀ n, P5085602509351808486.a n = A289769 n

theorem P5085602509351808486.correct : P5085602509351808486.Spec := by
  intro n
  simp only [A289769]

end A289769

/-! ## A289769.P3919830881961060028

`A000034(n)*A288130(A052928(n))`
-/

namespace A289769.P3919830881961060028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A288130 (A052928 n).toNat

end

end A289769.P3919830881961060028

namespace A289769

/-- `A000034(n)*A288130(A052928(n))` -/
def P3919830881961060028.Spec : Prop :=
  ∀ n, P3919830881961060028.a n = A289769 n

end A289769

/-! ## A289769.P15651689985604035979

`lcm(A060546(n), A288130(A052928(n)))`
-/

namespace A289769.P15651689985604035979
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A060546 n) (A288130 (A052928 n).toNat)

end

end A289769.P15651689985604035979

namespace A289769

/-- `lcm(A060546(n), A288130(A052928(n)))` -/
def P15651689985604035979.Spec : Prop :=
  ∀ n, (P15651689985604035979.a n : ℤ) = A289769 n

end A289769

/-! ## A289769.P9606253843810591778

`Δ[A032766(n)]*A288130(A052928(n))`
-/

namespace A289769.P9606253843810591778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A288130 (A052928 n).toNat

end

end A289769.P9606253843810591778

namespace A289769

/-- `Δ[A032766(n)]*A288130(A052928(n))` -/
def P9606253843810591778.Spec : Prop :=
  ∀ n, P9606253843810591778.a n = A289769 n

end A289769

/-! ## A289769.P128569278688551163

`xor(A077896(A042963(n+1)), A288130(n))`
-/

namespace A289769.P128569278688551163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A077896 (A042963 (n + 1)).toNat) (A288130 n)

end

end A289769.P128569278688551163

namespace A289769

/-- `xor(A077896(A042963(n+1)), A288130(n))` -/
def P128569278688551163.Spec : Prop :=
  ∀ n, P128569278688551163.a n = A289769 n

end A289769

/-!
# A289770: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 601", based on the 5-celled von Neumann neighborhood.

The programs for A289770, there is no canonical definition to state claims against.
-/

/-! ## A289770.P6260946508605428927

`A283372(n)+A282305(n)-A288042(n)`
-/

namespace A289770.P6260946508605428927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283372 n + A282305 n - A288042 n

end

end A289770.P6260946508605428927

/-! ## A289770.P2666545535754973903

`A289038(n)+A288050(n)-A288042(n)`
-/

namespace A289770.P2666545535754973903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289038 n + A288050 n - A288042 n

end

end A289770.P2666545535754973903

/-! ## A289770.P15773982869665535355

`A288903(n)+A288503(n)-A288042(n)`
-/

namespace A289770.P15773982869665535355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288903 n + A288503 n - A288042 n

end

end A289770.P15773982869665535355

/-! ## A289770.P6201474909549465240

`A289406(n)+A288012(n)-A288042(n)`
-/

namespace A289770.P6201474909549465240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289406 n + A288012 n - A288042 n

end

end A289770.P6201474909549465240

/-! ## A289770.P11140174196542562487

`A289376(n)+A288436(n)-A288042(n)`
-/

namespace A289770.P11140174196542562487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289376 n + A288436 n - A288042 n

end

end A289770.P11140174196542562487

/-! ## A289770.P10283699257251808907

`A289527(n)+A288300(n)-A288042(n)`
-/

namespace A289770.P10283699257251808907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289527 n + A288300 n - A288042 n

end

end A289770.P10283699257251808907

/-! ## A289770.P12356681690243427835

`A289937(n)+A288121(n)-A288042(n)`
-/

namespace A289770.P12356681690243427835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289937 n + A288121 n - A288042 n

end

end A289770.P12356681690243427835

/-! ## A289770.P10649558692838752128

`A289461(n)+A288764(n)-A288042(n)`
-/

namespace A289770.P10649558692838752128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289461 n + A288764 n - A288042 n

end

end A289770.P10649558692838752128

/-! ## A289770.P17507476872922988437

`A000042(n+1)-A288042(n)%A289937(n)`
-/

namespace A289770.P17507476872922988437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) - Int.tmod (A288042 n) (A289937 n)

end

end A289770.P17507476872922988437

/-!
# A289771: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 601", based on the 5-celled von Neumann neighborhood.

The programs for A289771, there is no canonical definition to state claims against.
-/

/-! ## A289771.P66453929005632857

`A289406(n)+A288012(n)-A288043(n)`
-/

namespace A289771.P66453929005632857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289406 n + A288012 n - A288043 n

end

end A289771.P66453929005632857

/-! ## A289771.P4837523746434116247

`A289407(n)+A288013(n)-A288043(n)`
-/

namespace A289771.P4837523746434116247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289407 n + A288013 n - A288043 n

end

end A289771.P4837523746434116247

/-! ## A289771.P12234614432664556684

`A289407(n)+A007088(A288015(n))-A288043(n)`
-/

namespace A289771.P12234614432664556684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289407 n + A007088 (A288015 n).toNat - A288043 n

end

end A289771.P12234614432664556684

/-! ## A289771.P18322054030787972189

`A289407(n)+A288013(n)-A007088(A288045(n))`
-/

namespace A289771.P18322054030787972189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289407 n + A288013 n - A007088 (A288045 n).toNat

end

end A289771.P18322054030787972189

/-! ## A289771.P12400997051155181722

`A007088(A289775(n))`
-/

namespace A289771.P12400997051155181722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A289775 n).toNat

end

end A289771.P12400997051155181722

/-!
# A289772: a(n) is the numerator of b(n) where b(n) = 1/(3*(1+2*A112765(n) - b(n-1))) and b(0) = 0, where A112765(n) is the 5-adic valuation of n.

The programs for A289772, there is no canonical definition to state claims against.
-/

/-! ## A289772.P3112307012315156643

`A271902(n)%A317765(A000124(n))`
-/

namespace A289772.P3112307012315156643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A271902 n) (A317765 (A000124 n).toNat)

end

end A289772.P3112307012315156643

/-! ## A289772.P16995496012960506474

`A002487(lt[A036035(n), A209867(n+2)])`
-/

namespace A289772.P16995496012960506474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036035 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209867 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A289772.P16995496012960506474

/-! ## A289772.P13349883355655807705

`A307672(A000045(n)^A076259(n+1))`
-/

namespace A289772.P13349883355655807705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307672 (SequenceMachineLib.roundAway ((A000045 n : ℚ) ^ (A076259 (n + 1) : ℤ))).toNat

end

end A289772.P13349883355655807705

/-! ## A289772.P1177683313847525826

`A000045(n)%A359495(A002240(3*n+4))`
-/

namespace A289772.P1177683313847525826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000045 n) (A359495 (A002240 (3 * n + 4)).toNat)

end

end A289772.P1177683313847525826

/-!
# A289773: a(n) is the denominator of b(n) where b(n) = 1/(3*(1+2*A112765(n) - b(n-1))) and b(0) = 0, with A112765(n) being the 5-adic valuation of n.

The programs for A289773, there is no canonical definition to state claims against.
-/

/-! ## A289773.P1477262981583722405

`(1+2*n)%4*A289772(n+1)`
-/

namespace A289773.P1477262981583722405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((1 + 2 * n) % 4 : ℕ) : ℤ) * A289772 (n + 1)

end

end A289773.P1477262981583722405

/-! ## A289773.P3394314241778474279

`A289772(5*n+4)-A289772(n)`
-/

namespace A289773.P3394314241778474279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289772 (5 * n + 4) - A289772 n

end

end A289773.P3394314241778474279

/-!
# A289774: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 601", based on the 5-celled von Neumann neighborhood.

The programs for A289774, there is no canonical definition to state claims against.
-/

/-! ## A289774.P16220988040074287090

`A198633(n)-(A288044(n)+1)`
-/

namespace A289774.P16220988040074287090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198633 n - (A288044 n + 1)

end

end A289774.P16220988040074287090

/-! ## A289774.P3667935926474100314

`1-(A288044(n)-A095121(n))`
-/

namespace A289774.P3667935926474100314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (A288044 n - A095121 n)

end

end A289774.P3667935926474100314

/-! ## A289774.P17878045612134427532

`xor(record[A324713(n+1)], A288044(n))`
-/

namespace A289774.P17878045612134427532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324713 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A288044 n)

end

end A289774.P17878045612134427532

/-! ## A289774.P9793181248408022103

`xor(record[A324715(n+1)], A288044(n))`
-/

namespace A289774.P9793181248408022103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324715 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A288044 n)

end

end A289774.P9793181248408022103

/-! ## A289774.P380337698020773259

`xor(record[A324821(n+1)], A288044(n))`
-/

namespace A289774.P380337698020773259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324821 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A288044 n)

end

end A289774.P380337698020773259

/-! ## A289774.P8707997521618801608

`A198633(or(n, char[1]))-A288044(n)-1`
-/

namespace A289774.P8707997521618801608
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198633 (Nat.lor n (if ∃ j, f1 j = n then 1 else 0)) - A288044 n - 1

end

end A289774.P8707997521618801608

/-! ## A289774.P237213182912513003

`xor(A077896(A004277(n)), A288044(n))`
-/

namespace A289774.P237213182912513003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A077896 (A004277 n).toNat) (A288044 n)

end

end A289774.P237213182912513003

/-! ## A289774.P17138247765390402892

`A052955(A028310(2*n))-A288044(n)`
-/

namespace A289774.P17138247765390402892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (A028310 (2 * n)).toNat - A288044 n

end

end A289774.P17138247765390402892

/-! ## A289774.P4558726996621498721

`A289377(n)+A288437(n)-A288044(n)`
-/

namespace A289774.P4558726996621498721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289377 n + A288437 n - A288044 n

end

end A289774.P4558726996621498721

/-! ## A289774.P3618216932566486706

`A288045(n)+A289775(n)-A288044(n)`
-/

namespace A289774.P3618216932566486706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288045 n + (A289775 n - A288044 n)

end

end A289774.P3618216932566486706

/-!
# A289775: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 601", based on the 5-celled von Neumann neighborhood.

The programs for A289775, there is no canonical definition to state claims against.
-/

/-! ## A289775.P18035871539283982861

`A095121(n)+1-A288045(n)`
-/

namespace A289775.P18035871539283982861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095121 n + (1 - A288045 n)

end

end A289775.P18035871539283982861

/-! ## A289775.P14666026390369568372

`A198633(n)-(A288045(n)+1)`
-/

namespace A289775.P14666026390369568372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198633 n - (A288045 n + 1)

end

end A289775.P14666026390369568372

/-! ## A289775.P11176285093848476461

`xor(record[A324713(n+1)], A288045(n))`
-/

namespace A289775.P11176285093848476461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324713 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A288045 n)

end

end A289775.P11176285093848476461

/-! ## A289775.P14449240713184610770

`A288044(n)+A289774(n)-A288045(n)`
-/

namespace A289775.P14449240713184610770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288044 n + (A289774 n - A288045 n)

end

end A289775.P14449240713184610770

/-! ## A289775.P15507135380692566652

`A000079(n+1)-(A288045(n)+A043545(2*n))`
-/

namespace A289775.P15507135380692566652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) - (A288045 n + A043545 (2 * n))

end

end A289775.P15507135380692566652

/-!
# A289779: p-INVERT of the squares, where p(S) = 1 - S - S^2.

The programs for A289779, the canonical program `A289779.P12828407723007805252` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289779 has offset 0).

The definition of A289779 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289779.P12828407723007805252

`ogf((1-x+2x^2+3x^3-x^4)/(1-7x+16x^2-22x^3+12x^4-5x^5+x^6))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289779

/-- `ogf((1-x+2x^2+3x^3-x^4)/(1-7x+16x^2-22x^3+12x^4-5x^5+x^6))` -/
def P12828407723007805252.Spec : Prop :=
  ∀ n, P12828407723007805252.a n = A289779 n

theorem P12828407723007805252.correct : P12828407723007805252.Spec := by
  intro n
  simp only [A289779]

end A289779

/-! ## A289779.P5990529509014654242

`floor(A312138(or(1, 2*a(n-1)))/2)` with `a(0)=1`
-/

namespace A289779.P5990529509014654242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(A312138 (Int.lor 1 (2 * a (n - 1))).toNat : ℚ) / 2⌋

end

end A289779.P5990529509014654242

namespace A289779

/-- `floor(A312138(or(1, 2*a(n-1)))/2)` -/
def P5990529509014654242.Spec : Prop :=
  ∀ n, P5990529509014654242.a n = A289779 n

end A289779

/-!
# A289780: p-INVERT of the positive integers (A000027), where p(S) = 1 - S - S^2.

The programs for A289780, the canonical program `A289780.P9811368432395274790` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289780 has offset 0).

The definition of A289780 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289780.P359129301872579050

`ogf((1-x+x^2)/(1-5x+7x^2-5x^3+x^4))`
-/

namespace A289780.P359129301872579050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 1] [1, -5, 7, -5, 1] n

end

end A289780.P359129301872579050

namespace A289780

/-- `ogf((1-x+x^2)/(1-5x+7x^2-5x^3+x^4))` -/
def P359129301872579050.Spec : Prop :=
  ∀ n, P359129301872579050.a n = A289780 n

/-- Found by the tactic `generating_function`. -/
theorem P359129301872579050.correct : P359129301872579050.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A289780, Nat.add_sub_cancel, A289780.P359129301872579050.a, A289780.P9811368432395274790.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A289780

/-! ## A289780.P9811368432395274790

`5*a(n-1)-7*a(n-2)+5*a(n-3)-a(n-4)` with `a(0)=1, a(1)=4, a(2)=14, a(3)=47`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289780

/-- `5*a(n-1)-7*a(n-2)+5*a(n-3)-a(n-4)` -/
def P9811368432395274790.Spec : Prop :=
  ∀ n, P9811368432395274790.a n = A289780 n

theorem P9811368432395274790.correct : P9811368432395274790.Spec := by
  intro n
  simp only [A289780]

end A289780

/-! ## A289780.P3052181542086113834

`Δ[A389699(n)]`
-/

namespace A289780.P3052181542086113834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389699 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A289780.P3052181542086113834

namespace A289780

/-- `Δ[A389699(n)]` -/
def P3052181542086113834.Spec : Prop :=
  ∀ n, P3052181542086113834.a n = A289780 n

end A289780

/-! ## A289780.P17267775882623792814

`A389933(n)+A104630(n)`
-/

namespace A289780.P17267775882623792814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389933 n + A104630 n

end

end A289780.P17267775882623792814

namespace A289780

/-- `A389933(n)+A104630(n)` -/
def P17267775882623792814.Spec : Prop :=
  ∀ n, P17267775882623792814.a n = A289780 n

end A289780

/-! ## A289780.P17542727834546736208

`A099448(n)-A104630(n)`
-/

namespace A289780.P17542727834546736208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099448 n - A104630 n

end

end A289780.P17542727834546736208

namespace A289780

/-- `A099448(n)-A104630(n)` -/
def P17542727834546736208.Spec : Prop :=
  ∀ n, P17542727834546736208.a n = A289780 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17542727834546736208.correct : P17542727834546736208.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A289780] [A289780.P17542727834546736208.a, A289780.P9811368432395274790.a] [A099448, A099448.P15182197904241854295.a, A104630, A104630.P4508701568664287247.a]

end A289780

/-! ## A289780.P13176272922016456573

`A389699(n+1)-A389699(n)`
-/

namespace A289780.P13176272922016456573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389699 (n + 1) - A389699 n

end

end A289780.P13176272922016456573

namespace A289780

/-- `A389699(n+1)-A389699(n)` -/
def P13176272922016456573.Spec : Prop :=
  ∀ n, P13176272922016456573.a n = A289780 n

end A289780

/-! ## A289780.P18354926056873879047

`A104630(n+2)%Δ[A099448(n)]`
-/

namespace A289780.P18354926056873879047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099448 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A104630 (n + 2)) (f1 (n + 1) - f1 n)

end

end A289780.P18354926056873879047

namespace A289780

/-- `A104630(n+2)%Δ[A099448(n)]` -/
def P18354926056873879047.Spec : Prop :=
  ∀ n, P18354926056873879047.a n = A289780 n

end A289780

/-! ## A289780.P13978124633256556294

`(A104630(n+2)+A099448(n))%A099448(n+1)`
-/

namespace A289780.P13978124633256556294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A104630 (n + 2) + A099448 n) (A099448 (n + 1))

end

end A289780.P13978124633256556294

namespace A289780

/-- `(A104630(n+2)+A099448(n))%A099448(n+1)` -/
def P13978124633256556294.Spec : Prop :=
  ∀ n, P13978124633256556294.a n = A289780 n

end A289780

/-!
# A289781: p-INVERT of the positive Fibonacci numbers (A000045), where p(S) = 1 - S - S^2.

The programs for A289781, the canonical program `A289781.P9032261839723321961` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289781 has offset 0).

The definition of A289781 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289781.P1766476715260095397

`ogf((1-x^2)/(1-3x-x^2+3x^3+x^4))`
-/

namespace A289781.P1766476715260095397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1] [1, -3, -1, 3, 1] n

end

end A289781.P1766476715260095397

namespace A289781

/-- `ogf((1-x^2)/(1-3x-x^2+3x^3+x^4))` -/
def P1766476715260095397.Spec : Prop :=
  ∀ n, P1766476715260095397.a n = A289781 n

/-- Found by the tactic `generating_function`. -/
theorem P1766476715260095397.correct : P1766476715260095397.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A289781, Nat.add_sub_cancel, A289781.P1766476715260095397.a, A289781.P9032261839723321961.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A289781

/-! ## A289781.P9032261839723321961

`3*a(n-1)+a(n-2)-3*a(n-3)-a(n-4)` with `a(0)=1, a(1)=3, a(2)=9, a(3)=27`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289781

/-- `3*a(n-1)+a(n-2)-3*a(n-3)-a(n-4)` -/
def P9032261839723321961.Spec : Prop :=
  ∀ n, P9032261839723321961.a n = A289781 n

theorem P9032261839723321961.correct : P9032261839723321961.Spec := by
  intro n
  simp only [A289781]

end A289781

/-! ## A289781.P11494267298865134724

`Δ[A270863(1+n)]-A270863(n)`
-/

namespace A289781.P11494267298865134724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270863 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A270863 n

end

end A289781.P11494267298865134724

namespace A289781

/-- `Δ[A270863(1+n)]-A270863(n)` -/
def P11494267298865134724.Spec : Prop :=
  ∀ n, P11494267298865134724.a n = A289781 n

end A289781

/-! ## A289781.P9249320792655931278

`(A291243(n)+A279277(n+1))/4`
-/

namespace A289781.P9249320792655931278
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A291243 n + A279277 (n + 1) : ℚ) / 4

end

end A289781.P9249320792655931278

namespace A289781

/-- `(A291243(n)+A279277(n+1))/4` -/
def P9249320792655931278.Spec : Prop :=
  ∀ n, P9249320792655931278.a n = (A289781 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9249320792655931278.correct : P9249320792655931278.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A289781] [A289781.P9249320792655931278.a, A289781.P9032261839723321961.a] [A279277, A279277.P17274515351100874044.a, A291243, A291243.P15245548336244137780.a]

end A289781

/-! ## A289781.P2670930347488039164

`(A270863(n+1)+A279277(n+1))/2`
-/

namespace A289781.P2670930347488039164
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A270863 (n + 1) + A279277 (n + 1) : ℚ) / 2

end

end A289781.P2670930347488039164

namespace A289781

/-- `(A270863(n+1)+A279277(n+1))/2` -/
def P2670930347488039164.Spec : Prop :=
  ∀ n, P2670930347488039164.a n = (A289781 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2670930347488039164.correct : P2670930347488039164.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A289781] [A289781.P2670930347488039164.a, A289781.P9032261839723321961.a] [A270863, A270863.P15786675601983479138.a, A279277, A279277.P17274515351100874044.a]

end A289781

/-! ## A289781.P8127644111432067853

`A270863(n+2)-(A270863(n+1)+A270863(n))`
-/

namespace A289781.P8127644111432067853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270863 (n + 2) - (A270863 (n + 1) + A270863 n)

end

end A289781.P8127644111432067853

namespace A289781

/-- `A270863(n+2)-(A270863(n+1)+A270863(n))` -/
def P8127644111432067853.Spec : Prop :=
  ∀ n, P8127644111432067853.a n = A289781 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8127644111432067853.correct : P8127644111432067853.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A289781] [A289781.P8127644111432067853.a, A289781.P9032261839723321961.a] [A270863, A270863.P15786675601983479138.a]

end A289781

/-!
# A289782: p-INVERT of the Lucas numbers (A000032), where p(S) = 1 - S - S^2.

The programs for A289782, the canonical program `A289782.P17254353349983207909` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289782 has offset 0).

The definition of A289782 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289782.P18055516240026209225

`ogf((2+x-5x^2+2x^3)/(1-4x-2x^2+7x^3-x^4))`
-/

namespace A289782.P18055516240026209225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1, -5, 2] [1, -4, -2, 7, -1] n

end

end A289782.P18055516240026209225

namespace A289782

/-- `ogf((2+x-5x^2+2x^3)/(1-4x-2x^2+7x^3-x^4))` -/
def P18055516240026209225.Spec : Prop :=
  ∀ n, P18055516240026209225.a n = A289782 n

/-- Found by the tactic `generating_function`. -/
theorem P18055516240026209225.correct : P18055516240026209225.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A289782, Nat.add_sub_cancel, A289782.P18055516240026209225.a, A289782.P17254353349983207909.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A289782

/-! ## A289782.P17254353349983207909

`4*a(n-1)+2*a(n-2)-7*a(n-3)+a(n-4)` with `a(0)=2, a(1)=9, a(2)=35, a(3)=146`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289782

/-- `4*a(n-1)+2*a(n-2)-7*a(n-3)+a(n-4)` -/
def P17254353349983207909.Spec : Prop :=
  ∀ n, P17254353349983207909.a n = A289782 n

theorem P17254353349983207909.correct : P17254353349983207909.Spec := by
  intro n
  simp only [A289782]

end A289782

/-!
# A289783: p-INVERT of the (3^n), where p(S) = 1 - S - S^2.

The programs for A289783, the canonical program `A289783.P477147305017395827` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289783 has offset 0).

The definition of A289783 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289783.P9867869403851410137

`ogf((1-2x)/(1-7x+11x^2))`
-/

namespace A289783.P9867869403851410137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2] [1, -7, 11] n

end

end A289783.P9867869403851410137

namespace A289783

/-- `ogf((1-2x)/(1-7x+11x^2))` -/
def P9867869403851410137.Spec : Prop :=
  ∀ n, P9867869403851410137.a n = A289783 n

/-- Found by the tactic `generating_function`. -/
theorem P9867869403851410137.correct : P9867869403851410137.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A289783, Nat.add_sub_cancel, A289783.P9867869403851410137.a, A289783.P477147305017395827.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A289783

/-! ## A289783.P477147305017395827

`7*a(n-1)-11*a(n-2)` with `a(0)=1, a(1)=5`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289783

/-- `7*a(n-1)-11*a(n-2)` -/
def P477147305017395827.Spec : Prop :=
  ∀ n, P477147305017395827.a n = A289783 n

theorem P477147305017395827.correct : P477147305017395827.Spec := by
  intro n
  simp only [A289783]

end A289783

/-! ## A289783.P11673619484643354384

`∑{#}[n, C(n, #)*A039717(#+1)]`
-/

namespace A289783.P11673619484643354384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A039717 (k + 1)

end

end A289783.P11673619484643354384

namespace A289783

/-- `∑{#}[n, C(n, #)*A039717(#+1)]` -/
def P11673619484643354384.Spec : Prop :=
  ∀ n, P11673619484643354384.a n = A289783 n

end A289783

/-! ## A289783.P5589255714548452455

`2*A081568(n)-A192240(n)`
-/

namespace A289783.P5589255714548452455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A081568 n - A192240 n

end

end A289783.P5589255714548452455

namespace A289783

/-- `2*A081568(n)-A192240(n)` -/
def P5589255714548452455.Spec : Prop :=
  ∀ n, P5589255714548452455.a n = A289783 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5589255714548452455.correct : P5589255714548452455.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A289783] [A289783.P5589255714548452455.a, A289783.P477147305017395827.a] [A081568, A081568.P2914410208513421680.a, A192240, A192240.P3080824631891854294.a]

end A289783

/-! ## A289783.P11618837430724656542

`A081568(n)+A081568(n+1)%A081568(n)`
-/

namespace A289783.P11618837430724656542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081568 n + Int.tmod (A081568 (n + 1)) (A081568 n)

end

end A289783.P11618837430724656542

namespace A289783

/-- `A081568(n)+A081568(n+1)%A081568(n)` -/
def P11618837430724656542.Spec : Prop :=
  ∀ n, P11618837430724656542.a n = A289783 n

end A289783

/-! ## A289783.P10239776747541589138

`∑{#}[n, (-1)^(n-#)*C(n, #)*A289784(#)]`
-/

namespace A289783.P10239776747541589138
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A289784 k : ℚ)

end

end A289783.P10239776747541589138

namespace A289783

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A289784(#)]` -/
def P10239776747541589138.Spec : Prop :=
  ∀ n, P10239776747541589138.a n = (A289783 n : ℚ)

end A289783

/-! ## A289783.P14658573330299050593

`Δ[A163147(n)/2^n]/5`
-/

namespace A289783.P14658573330299050593
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163147 n : ℚ) / (2 ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) / 5

end

end A289783.P14658573330299050593

namespace A289783

/-- `Δ[A163147(n)/2^n]/5` -/
def P14658573330299050593.Spec : Prop :=
  ∀ n, P14658573330299050593.a n = (A289783 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P14658573330299050593.correct : P14658573330299050593.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A289783] [A289783.P14658573330299050593.f1, A289783.P14658573330299050593.a, A289783.P477147305017395827.a] [A163147, A163147.P14456569124751963176.a]

end A289783

/-!
# A289784: p-INVERT of the (4^n), where p(S) = 1 - S - S^2.

The programs for A289784, the canonical program `A289784.P9952941798050073629` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289784 has offset 0).

The definition of A289784 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289784.P3601315937395984605

`ogf((1-3x)/(1-9x+19x^2))`
-/

namespace A289784.P3601315937395984605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3] [1, -9, 19] n

end

end A289784.P3601315937395984605

namespace A289784

/-- `ogf((1-3x)/(1-9x+19x^2))` -/
def P3601315937395984605.Spec : Prop :=
  ∀ n, P3601315937395984605.a n = A289784 n

/-- Found by the tactic `generating_function`. -/
theorem P3601315937395984605.correct : P3601315937395984605.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A289784, Nat.add_sub_cancel, A289784.P3601315937395984605.a, A289784.P9952941798050073629.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A289784

/-! ## A289784.P9952941798050073629

`9*a(n-1)-19*a(n-2)` with `a(0)=1, a(1)=6`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289784

/-- `9*a(n-1)-19*a(n-2)` -/
def P9952941798050073629.Spec : Prop :=
  ∀ n, P9952941798050073629.a n = A289784 n

theorem P9952941798050073629.correct : P9952941798050073629.Spec := by
  intro n
  simp only [A289784]

end A289784

/-! ## A289784.P11367134009229469926

`A081574(n+1)-3*A081574(n)`
-/

namespace A289784.P11367134009229469926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081574 (n + 1) - 3 * A081574 n

end

end A289784.P11367134009229469926

namespace A289784

/-- `A081574(n+1)-3*A081574(n)` -/
def P11367134009229469926.Spec : Prop :=
  ∀ n, P11367134009229469926.a n = A289784 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11367134009229469926.correct : P11367134009229469926.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A289784] [A289784.P11367134009229469926.a, A289784.P9952941798050073629.a] [A081574, A081574.P12493783812217785417.a]

end A289784

/-! ## A289784.P14882265038787677929

`∑{#}[n, C(n, #)*A289783(#)]`
-/

namespace A289784.P14882265038787677929
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A289783 k

end

end A289784.P14882265038787677929

namespace A289784

/-- `∑{#}[n, C(n, #)*A289783(#)]` -/
def P14882265038787677929.Spec : Prop :=
  ∀ n, P14882265038787677929.a n = A289784 n

end A289784

/-! ## A289784.P13592495390303799298

`A081574(n)+A081569(n)`
-/

namespace A289784.P13592495390303799298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081574 n + A081569 n

end

end A289784.P13592495390303799298

namespace A289784

/-- `A081574(n)+A081569(n)` -/
def P13592495390303799298.Spec : Prop :=
  ∀ n, P13592495390303799298.a n = A289784 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13592495390303799298.correct : P13592495390303799298.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A289784] [A289784.P13592495390303799298.a, A289784.P9952941798050073629.a] [A081569, A081569.P5658041598739749958.a, A081574, A081574.P12493783812217785417.a]

end A289784

/-! ## A289784.P17286116228826044262

`A081569(n)+A081569(n+1)%A081569(n)`
-/

namespace A289784.P17286116228826044262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081569 n + Int.tmod (A081569 (n + 1)) (A081569 n)

end

end A289784.P17286116228826044262

namespace A289784

/-- `A081569(n)+A081569(n+1)%A081569(n)` -/
def P17286116228826044262.Spec : Prop :=
  ∀ n, P17286116228826044262.a n = A289784 n

end A289784

/-! ## A289784.P833395664074528971

`∑{#}[n, (-1)^(n-#)*C(n, #)*A289785(#)]`
-/

namespace A289784.P833395664074528971
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A289785 k : ℚ)

end

end A289784.P833395664074528971

namespace A289784

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A289785(#)]` -/
def P833395664074528971.Spec : Prop :=
  ∀ n, P833395664074528971.a n = (A289784 n : ℚ)

end A289784

/-!
# A289785: p-INVERT of the (5^n), where p(S) = 1 - S - S^2.

The programs for A289785, the canonical program `A289785.P15916656007644967104` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289785 has offset 0).

The definition of A289785 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289785.P11301389483414762440

`ogf((1-4x)/(1-11x+29x^2))`
-/

namespace A289785.P11301389483414762440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4] [1, -11, 29] n

end

end A289785.P11301389483414762440

namespace A289785

/-- `ogf((1-4x)/(1-11x+29x^2))` -/
def P11301389483414762440.Spec : Prop :=
  ∀ n, P11301389483414762440.a n = A289785 n

/-- Found by the tactic `generating_function`. -/
theorem P11301389483414762440.correct : P11301389483414762440.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A289785, Nat.add_sub_cancel, A289785.P11301389483414762440.a, A289785.P15916656007644967104.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A289785

/-! ## A289785.P15916656007644967104

`11*a(n-1)-29*a(n-2)` with `a(0)=1, a(1)=7`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289785

/-- `11*a(n-1)-29*a(n-2)` -/
def P15916656007644967104.Spec : Prop :=
  ∀ n, P15916656007644967104.a n = A289785 n

theorem P15916656007644967104.correct : P15916656007644967104.Spec := by
  intro n
  simp only [A289785]

end A289785

/-! ## A289785.P10392770018583133834

`A081575(n+1)-4*A081575(n)`
-/

namespace A289785.P10392770018583133834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081575 (n + 1) - 4 * A081575 n

end

end A289785.P10392770018583133834

namespace A289785

/-- `A081575(n+1)-4*A081575(n)` -/
def P10392770018583133834.Spec : Prop :=
  ∀ n, P10392770018583133834.a n = A289785 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10392770018583133834.correct : P10392770018583133834.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A289785] [A289785.P10392770018583133834.a, A289785.P15916656007644967104.a] [A081575, A081575.P12240724886581447646.a]

end A289785

/-! ## A289785.P819289846550293307

`∑{#}[n, C(n, #)*A289784(#)]`
-/

namespace A289785.P819289846550293307
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A289784 k

end

end A289785.P819289846550293307

namespace A289785

/-- `∑{#}[n, C(n, #)*A289784(#)]` -/
def P819289846550293307.Spec : Prop :=
  ∀ n, P819289846550293307.a n = A289785 n

end A289785

/-! ## A289785.P2128217641874726370

`A081575(n)+A081570(n)`
-/

namespace A289785.P2128217641874726370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081575 n + A081570 n

end

end A289785.P2128217641874726370

namespace A289785

/-- `A081575(n)+A081570(n)` -/
def P2128217641874726370.Spec : Prop :=
  ∀ n, P2128217641874726370.a n = A289785 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2128217641874726370.correct : P2128217641874726370.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A289785] [A289785.P2128217641874726370.a, A289785.P15916656007644967104.a] [A081570, A081570.P9260372378212104995.a, A081575, A081575.P12240724886581447646.a]

end A289785

/-! ## A289785.P10121973938034257979

`A081576(A055999(n+3))+A081570(n)`
-/

namespace A289785.P10121973938034257979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081576 (A055999 (n + 3)).toNat + A081570 n

end

end A289785.P10121973938034257979

namespace A289785

/-- `A081576(A055999(n+3))+A081570(n)` -/
def P10121973938034257979.Spec : Prop :=
  ∀ n, P10121973938034257979.a n = A289785 n

end A289785

/-! ## A289785.P10464273087402501000

`A081575(n)+A081572(A055999(n+3))`
-/

namespace A289785.P10464273087402501000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081575 n + A081572 (A055999 (n + 3)).toNat

end

end A289785.P10464273087402501000

namespace A289785

/-- `A081575(n)+A081572(A055999(n+3))` -/
def P10464273087402501000.Spec : Prop :=
  ∀ n, P10464273087402501000.a n = A289785 n

end A289785

/-!
# A289786: p-INVERT of the odd positive integers (A005408), where p(S) = 1 - S - S^2.

The programs for A289786, the canonical program `A289786.P3641223234537944545` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289786 has offset 0).

The definition of A289786 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289786.P8912441704986068192

`ogf((1+x^2+2x^3)/(1-5x+6x^2-5x^3-x^4))`
-/

namespace A289786.P8912441704986068192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 1, 2] [1, -5, 6, -5, -1] n

end

end A289786.P8912441704986068192

namespace A289786

/-- `ogf((1+x^2+2x^3)/(1-5x+6x^2-5x^3-x^4))` -/
def P8912441704986068192.Spec : Prop :=
  ∀ n, P8912441704986068192.a n = A289786 n

/-- Found by the tactic `generating_function`. -/
theorem P8912441704986068192.correct : P8912441704986068192.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A289786, Nat.add_sub_cancel, A289786.P8912441704986068192.a, A289786.P3641223234537944545.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A289786

/-! ## A289786.P3641223234537944545

`5*a(n-1)-6*a(n-2)+5*a(n-3)+a(n-4)` with `a(0)=1, a(1)=5, a(2)=20, a(3)=77`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289786

/-- `5*a(n-1)-6*a(n-2)+5*a(n-3)+a(n-4)` -/
def P3641223234537944545.Spec : Prop :=
  ∀ n, P3641223234537944545.a n = A289786 n

theorem P3641223234537944545.correct : P3641223234537944545.Spec := by
  intro n
  simp only [A289786]

end A289786

/-!
# A289787: p-INVERT of the even positive integers (A005843), where p(S) = 1 - S - S^2.

The programs for A289787, the canonical program `A289787.P11142779879057307755` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289787 has offset 0).

The definition of A289787 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289787.P5180310741830965738

`ogf((2+2x^2)/(1-6x+6x^2-6x^3+x^4))`
-/

namespace A289787.P5180310741830965738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, 2] [1, -6, 6, -6, 1] n

end

end A289787.P5180310741830965738

namespace A289787

/-- `ogf((2+2x^2)/(1-6x+6x^2-6x^3+x^4))` -/
def P5180310741830965738.Spec : Prop :=
  ∀ n, P5180310741830965738.a n = A289787 n

/-- Found by the tactic `generating_function`. -/
theorem P5180310741830965738.correct : P5180310741830965738.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A289787, Nat.add_sub_cancel, A289787.P5180310741830965738.a, A289787.P11142779879057307755.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A289787

/-! ## A289787.P11142779879057307755

`6*a(n-1)-6*a(n-2)+6*a(n-3)-a(n-4)` with `a(0)=2, a(1)=12, a(2)=62, a(3)=312`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289787

/-- `6*a(n-1)-6*a(n-2)+6*a(n-3)-a(n-4)` -/
def P11142779879057307755.Spec : Prop :=
  ∀ n, P11142779879057307755.a n = A289787 n

theorem P11142779879057307755.correct : P11142779879057307755.Spec := by
  intro n
  simp only [A289787]

end A289787

/-! ## A289787.P10082398718897323233

`2*A289788(n)`
-/

namespace A289787.P10082398718897323233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A289788 n

end

end A289787.P10082398718897323233

namespace A289787

/-- `2*A289788(n)` -/
def P10082398718897323233.Spec : Prop :=
  ∀ n, P10082398718897323233.a n = A289787 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10082398718897323233.correct : P10082398718897323233.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A289787] [A289787.P10082398718897323233.a, A289787.P11142779879057307755.a] [A289788, A289788.P12762482706383305376.a]

end A289787

/-! ## A289787.P16732070443352834047

`A289788(A136602(n+1))+A289788(n)`
-/

namespace A289787.P16732070443352834047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289788 (A136602 (n + 1)).toNat + A289788 n

end

end A289787.P16732070443352834047

namespace A289787

/-- `A289788(A136602(n+1))+A289788(n)` -/
def P16732070443352834047.Spec : Prop :=
  ∀ n, P16732070443352834047.a n = A289787 n

end A289787

/-! ## A289787.P3281426940030433998

`A289788(A005843(n)/2)+A289788(n)`
-/

namespace A289787.P3281426940030433998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289788 (SequenceMachineLib.roundAway ((A005843 n : ℚ) / 2)).toNat + A289788 n

end

end A289787.P3281426940030433998

namespace A289787

/-- `A289788(A005843(n)/2)+A289788(n)` -/
def P3281426940030433998.Spec : Prop :=
  ∀ n, P3281426940030433998.a n = A289787 n

end A289787

/-! ## A289787.P13424898290455328390

`A289788(A005843(n)-n)+A289788(n)`
-/

namespace A289787.P13424898290455328390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289788 (A005843 n - (n : ℤ)).toNat + A289788 n

end

end A289787.P13424898290455328390

namespace A289787

/-- `A289788(A005843(n)-n)+A289788(n)` -/
def P13424898290455328390.Spec : Prop :=
  ∀ n, P13424898290455328390.a n = A289787 n

end A289787

/-! ## A289787.P6307452223514304866

`A289788(n)+A289788(n)%A289790(n)`
-/

namespace A289787.P6307452223514304866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289788 n + Int.tmod (A289788 n) (A289790 n)

end

end A289787.P6307452223514304866

namespace A289787

/-- `A289788(n)+A289788(n)%A289790(n)` -/
def P6307452223514304866.Spec : Prop :=
  ∀ n, P6307452223514304866.a n = A289787 n

end A289787

/-!
# A289788: a(n) = (1/2)*A289787(n).

The programs for A289788, the canonical program `A289788.P12762482706383305376` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289788 has offset 0).

The definition of A289788 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289788.P12512455179117238539

`ogf((1+x^2)/(1-6x+6x^2-6x^3+x^4))`
-/

namespace A289788.P12512455179117238539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 1] [1, -6, 6, -6, 1] n

end

end A289788.P12512455179117238539

namespace A289788

/-- `ogf((1+x^2)/(1-6x+6x^2-6x^3+x^4))` -/
def P12512455179117238539.Spec : Prop :=
  ∀ n, P12512455179117238539.a n = A289788 n

/-- Found by the tactic `generating_function`. -/
theorem P12512455179117238539.correct : P12512455179117238539.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A289788, Nat.add_sub_cancel, A289788.P12512455179117238539.a, A289788.P12762482706383305376.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A289788

/-! ## A289788.P12762482706383305376

`6*a(n-1)-6*a(n-2)+6*a(n-3)-a(n-4)` with `a(0)=1, a(1)=6, a(2)=31, a(3)=156`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289788

/-- `6*a(n-1)-6*a(n-2)+6*a(n-3)-a(n-4)` -/
def P12762482706383305376.Spec : Prop :=
  ∀ n, P12762482706383305376.a n = A289788 n

theorem P12762482706383305376.correct : P12762482706383305376.Spec := by
  intro n
  simp only [A289788]

end A289788

/-! ## A289788.P12716369524847678562

`1/2*A289787(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A289788.P12716369524847678562
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A289787 n : ℚ)

end

end A289788.P12716369524847678562

namespace A289788

/-- `1/2*A289787(n)` -/
def P12716369524847678562.Spec : Prop :=
  ∀ n, P12716369524847678562.a n = (A289788 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12716369524847678562.correct : P12716369524847678562.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A289788] [A289788.P12716369524847678562.a, A289788.P12762482706383305376.a] [A289787, A289787.P11142779879057307755.a]

end A289788

/-! ## A289788.P9985001776793200284

`A289787(n)/2`
-/

namespace A289788.P9985001776793200284
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A289787 n : ℚ) / 2

end

end A289788.P9985001776793200284

namespace A289788

/-- `A289787(n)/2` -/
def P9985001776793200284.Spec : Prop :=
  ∀ n, P9985001776793200284.a n = (A289788 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9985001776793200284.correct : P9985001776793200284.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A289788] [A289788.P9985001776793200284.a, A289788.P12762482706383305376.a] [A289787, A289787.P11142779879057307755.a]

end A289788

/-!
# A289789: p-INVERT of A016777, where p(S) = 1 - S - S^2.

The programs for A289789, the canonical program `A289789.P3197180327606335762` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289789 has offset 0).

The definition of A289789 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289789.P13591413193077779549

`ogf((1+x+x^2+6x^3)/(1-5x+5x^2-5x^3-5x^4))`
-/

namespace A289789.P13591413193077779549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, 6] [1, -5, 5, -5, -5] n

end

end A289789.P13591413193077779549

namespace A289789

/-- `ogf((1+x+x^2+6x^3)/(1-5x+5x^2-5x^3-5x^4))` -/
def P13591413193077779549.Spec : Prop :=
  ∀ n, P13591413193077779549.a n = A289789 n

/-- Found by the tactic `generating_function`. -/
theorem P13591413193077779549.correct : P13591413193077779549.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A289789, Nat.add_sub_cancel, A289789.P13591413193077779549.a, A289789.P3197180327606335762.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A289789

/-! ## A289789.P3197180327606335762

`5*a(n-1)-5*a(n-2)+5*a(n-3)+5*a(n-4)` with `a(0)=1, a(1)=6, a(2)=26, a(3)=111`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289789

/-- `5*a(n-1)-5*a(n-2)+5*a(n-3)+5*a(n-4)` -/
def P3197180327606335762.Spec : Prop :=
  ∀ n, P3197180327606335762.a n = A289789 n

theorem P3197180327606335762.correct : P3197180327606335762.Spec := by
  intro n
  simp only [A289789]

end A289789

/-!
# A289790: p-INVERT of A016789, where p(S) = 1 - S - S^2.

The programs for A289790, the canonical program `A289790.P9830134552150795528` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289790 has offset 0).

The definition of A289790 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289790.P7235781118661933770

`ogf((2+x+4x^2+2x^3)/(1-6x+5x^2-8x^3-x^4))`
-/

namespace A289790.P7235781118661933770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1, 4, 2] [1, -6, 5, -8, -1] n

end

end A289790.P7235781118661933770

namespace A289790

/-- `ogf((2+x+4x^2+2x^3)/(1-6x+5x^2-8x^3-x^4))` -/
def P7235781118661933770.Spec : Prop :=
  ∀ n, P7235781118661933770.a n = A289790 n

/-- Found by the tactic `generating_function`. -/
theorem P7235781118661933770.correct : P7235781118661933770.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A289790, Nat.add_sub_cancel, A289790.P7235781118661933770.a, A289790.P9830134552150795528.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A289790

/-! ## A289790.P9830134552150795528

`6*a(n-1)-5*a(n-2)+8*a(n-3)+a(n-4)` with `a(0)=2, a(1)=13, a(2)=72, a(3)=385`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289790

/-- `6*a(n-1)-5*a(n-2)+8*a(n-3)+a(n-4)` -/
def P9830134552150795528.Spec : Prop :=
  ∀ n, P9830134552150795528.a n = A289790 n

theorem P9830134552150795528.correct : P9830134552150795528.Spec := by
  intro n
  simp only [A289790]

end A289790

/-!
# A289792: Number of 4-cycles in the n-tetrahedral graph.

The programs for A289792, the canonical program `A289792.P14388691021293847507` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289792 has offset 1).

The definition of A289792 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289792.P8854956751879403514

`ogf((90x^4-90x^5+105x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A289792.P8854956751879403514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 90, -90, 105] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A289792.P8854956751879403514

namespace A289792

/-- `ogf((90x^4-90x^5+105x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P8854956751879403514.Spec : Prop :=
  ∀ n, P8854956751879403514.a n = A289792 (n + 1)

end A289792

/-! ## A289792.P14388691021293847507

`C(n, 4)*(210-41*(n+1)+7*(n+1)²)/2`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289792

/-- `C(n, 4)*(210-41*(n+1)+7*(n+1)²)/2` -/
def P14388691021293847507.Spec : Prop :=
  ∀ n, P14388691021293847507.a n = (A289792 (n + 1) : ℚ)

end A289792

/-!
# A289793: Number of 5-cycles in the n-tetrahedral graph.

The programs for A289793, the canonical program `A289793.P13678709257350584349` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289793 has offset 1).

The definition of A289793 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289793.P13678709257350584349

`ogf((312x^4+528x^5-588x^6)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289793

/-- `ogf((312x^4+528x^5-588x^6)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))` -/
def P13678709257350584349.Spec : Prop :=
  ∀ n, P13678709257350584349.a n = A289793 (n + 1)

theorem P13678709257350584349.correct : P13678709257350584349.Spec := by
  intro n
  simp only [A289793, Nat.add_sub_cancel]

end A289793

/-! ## A289793.P8760770212796457823

`(84*(n+1)²)%A326343(n+1)`
-/

namespace A289793.P8760770212796457823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (84 * (n + 1) ^ 2 : ℤ) (A326343 (n + 1))

end

end A289793.P8760770212796457823

namespace A289793

/-- `(84*(n+1)²)%A326343(n+1)` -/
def P8760770212796457823.Spec : Prop :=
  ∀ n, P8760770212796457823.a n = A289793 (n + 1)

end A289793

/-!
# A289794: Number of 6-cycles in the n-tetrahedral graph.

The programs for A289794, the canonical program `A289794.P17343577497240690466` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289794 has offset 1).

The definition of A289794 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289794.P17343577497240690466

`5*C(n+1, 5)*(454-409*(n+1)+66*(n+1)²+(n+1)^3)`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289794

/-- `5*C(n+1, 5)*(454-409*(n+1)+66*(n+1)²+(n+1)^3)` -/
def P17343577497240690466.Spec : Prop :=
  ∀ n, P17343577497240690466.a n = A289794 (n + 1)

theorem P17343577497240690466.correct : P17343577497240690466.Spec := by
  intro n
  simp only [A289794, Nat.add_sub_cancel]

end A289794

/-! ## A289794.P17287203919440821083

`A068790(n+1)*A117174(A000079(n))`
-/

namespace A289794.P17287203919440821083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068790 (n + 1) * A117174 (A000079 n).toNat

end

end A289794.P17287203919440821083

namespace A289794

/-- `A068790(n+1)*A117174(A000079(n))` -/
def P17287203919440821083.Spec : Prop :=
  ∀ n, P17287203919440821083.a n = A289794 (n + 1)

end A289794

/-!
# A289795: p-INVERT of (3n), where p(S) = 1 - S - S^2.

The programs for A289795, the canonical program `A289795.P10747595900005434851` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289795 has offset 0).

The definition of A289795 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289795.P10747595900005434851

`ogf((3+3x+3x^2)/(1-7x+3x^2-7x^3+x^4))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289795

/-- `ogf((3+3x+3x^2)/(1-7x+3x^2-7x^3+x^4))` -/
def P10747595900005434851.Spec : Prop :=
  ∀ n, P10747595900005434851.a n = A289795 n

theorem P10747595900005434851.correct : P10747595900005434851.Spec := by
  intro n
  simp only [A289795]

end A289795

/-! ## A289795.P8991608833031833958

`3*A289796(n)`
-/

namespace A289795.P8991608833031833958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A289796 n

end

end A289795.P8991608833031833958

namespace A289795

/-- `3*A289796(n)` -/
def P8991608833031833958.Spec : Prop :=
  ∀ n, P8991608833031833958.a n = A289795 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8991608833031833958.correct : P8991608833031833958.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A289795, Nat.add_sub_cancel, A289795.P8991608833031833958.a, A289795.P10747595900005434851.a, A289796, A289796.P10351235981111526403.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [3, 3, 3] [1, -7, 3, -7, 1] [1] [1, -7, 3, -7, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A289795

/-!
# A289796: a(n) = (1/3)*A289795(n).

The programs for A289796, the canonical program `A289796.P10351235981111526403` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289796 has offset 0).

The definition of A289796 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289796.P15916410525615747490

`ogf((1+x+x^2)/(1-7x+3x^2-7x^3+x^4))`
-/

namespace A289796.P15916410525615747490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1] [1, -7, 3, -7, 1] n

end

end A289796.P15916410525615747490

namespace A289796

/-- `ogf((1+x+x^2)/(1-7x+3x^2-7x^3+x^4))` -/
def P15916410525615747490.Spec : Prop :=
  ∀ n, P15916410525615747490.a n = A289796 n

/-- Found by the tactic `generating_function`. -/
theorem P15916410525615747490.correct : P15916410525615747490.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A289796, Nat.add_sub_cancel, A289796.P15916410525615747490.a, A289796.P10351235981111526403.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A289796

/-! ## A289796.P10351235981111526403

`7*a(n-1)-3*a(n-2)+7*a(n-3)-a(n-4)` with `a(0)=1, a(1)=8, a(2)=54, a(3)=361`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289796

/-- `7*a(n-1)-3*a(n-2)+7*a(n-3)-a(n-4)` -/
def P10351235981111526403.Spec : Prop :=
  ∀ n, P10351235981111526403.a n = A289796 n

theorem P10351235981111526403.correct : P10351235981111526403.Spec := by
  intro n
  simp only [A289796]

end A289796

/-! ## A289796.P1324609499399012694

`1/3*A289795(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A289796.P1324609499399012694
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 3 * (A289795 n : ℚ)

end

end A289796.P1324609499399012694

namespace A289796

/-- `1/3*A289795(n)` -/
def P1324609499399012694.Spec : Prop :=
  ∀ n, P1324609499399012694.a n = (A289796 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1324609499399012694.correct : P1324609499399012694.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A289796] [A289796.P1324609499399012694.a, A289796.P10351235981111526403.a] [A289795, A289795.P10747595900005434851.a]

end A289796

/-! ## A289796.P9650560271221306761

`A289795(n)/3`
-/

namespace A289796.P9650560271221306761
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A289795 n : ℚ) / 3

end

end A289796.P9650560271221306761

namespace A289796

/-- `A289795(n)/3` -/
def P9650560271221306761.Spec : Prop :=
  ∀ n, P9650560271221306761.a n = (A289796 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9650560271221306761.correct : P9650560271221306761.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A289796] [A289796.P9650560271221306761.a, A289796.P10351235981111526403.a] [A289795, A289795.P10747595900005434851.a]

end A289796

/-!
# A289797: p-INVERT of the triangular numbers (A000217), where p(S) = 1 - S - S^2.

The programs for A289797, the canonical program `A289797.P6419165652276778195` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289797 has offset 0).

The definition of A289797 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289797.P6419165652276778195

`ogf((1-2x+3x^2-x^3)/(1-7x+17x^2-23x^3+16x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289797

/-- `ogf((1-2x+3x^2-x^3)/(1-7x+17x^2-23x^3+16x^4-6x^5+x^6))` -/
def P6419165652276778195.Spec : Prop :=
  ∀ n, P6419165652276778195.a n = A289797 n

theorem P6419165652276778195.correct : P6419165652276778195.Spec := by
  intro n
  simp only [A289797]

end A289797

/-! ## A289797.P9223830176880493841

`Δ[A390825(n)]`
-/

namespace A289797.P9223830176880493841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390825 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A289797.P9223830176880493841

namespace A289797

/-- `Δ[A390825(n)]` -/
def P9223830176880493841.Spec : Prop :=
  ∀ n, P9223830176880493841.a n = A289797 n

end A289797

/-! ## A289797.P4769611352359313332

`A390825(1+n)-A390825(n)`
-/

namespace A289797.P4769611352359313332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390825 (1 + n) - A390825 n

end

end A289797.P4769611352359313332

namespace A289797

/-- `A390825(1+n)-A390825(n)` -/
def P4769611352359313332.Spec : Prop :=
  ∀ n, P4769611352359313332.a n = A289797 n

end A289797

/-!
# A289798: p-INVERT of (-1 + 2^n), where p(S) = 1 - S - S^2.

The programs for A289798, the canonical program `A289798.P17926182188064654832` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289798 has offset 0).

The definition of A289798 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289798.P17671141518886188202

`ogf((1-2x+2x^2)/(1-7x+15x^2-14x^3+4x^4))`
-/

namespace A289798.P17671141518886188202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 2] [1, -7, 15, -14, 4] n

end

end A289798.P17671141518886188202

namespace A289798

/-- `ogf((1-2x+2x^2)/(1-7x+15x^2-14x^3+4x^4))` -/
def P17671141518886188202.Spec : Prop :=
  ∀ n, P17671141518886188202.a n = A289798 n

/-- Found by the tactic `generating_function`. -/
theorem P17671141518886188202.correct : P17671141518886188202.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A289798, Nat.add_sub_cancel, A289798.P17671141518886188202.a, A289798.P17926182188064654832.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A289798

/-! ## A289798.P17926182188064654832

`7*a(n-1)-15*a(n-2)+14*a(n-3)-4*a(n-4)` with `a(0)=1, a(1)=5, a(2)=22, a(3)=93`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289798

/-- `7*a(n-1)-15*a(n-2)+14*a(n-3)-4*a(n-4)` -/
def P17926182188064654832.Spec : Prop :=
  ∀ n, P17926182188064654832.a n = A289798 n

theorem P17926182188064654832.correct : P17926182188064654832.Spec := by
  intro n
  simp only [A289798]

end A289798

/-!
# A289799: p-INVERT of (n^3), where p(S) = 1 - S - S^2.

The programs for A289799, the canonical program `A289799.P16196298057975903334` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A289799 has offset 0).

The definition of A289799 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A289799.P16196298057975903334

`ogf((1+x-x^2+34x^3-x^4+x^5+x^6)/(1-9x+27x^2-55x^3+36x^4-55x^5+27x^6-9x^7+x^8))`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A289799

/-- `ogf((1+x-x^2+34x^3-x^4+x^5+x^6)/(1-9x+27x^2-55x^3+36x^4-55x^5+27x^6-9x^7+x^8))` -/
def P16196298057975903334.Spec : Prop :=
  ∀ n, P16196298057975903334.a n = A289799 n

theorem P16196298057975903334.correct : P16196298057975903334.Spec := by
  intro n
  simp only [A289799]

end A289799

